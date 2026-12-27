// Exact search for the main class of a leftover on an NVIDIA card: the method of perebor2.h, one solver per warp of 32 threads, all its state in shared memory.
// The kernel is by Google Gemini (27 December 2026) and unchanged but for wider fields (up to 159 numbers, for boards up to 2345); the host part below makes it a library for dostroyka.cpp (DFS=2 with CARD=number of warps).
//  - rows and columns split the living pairs without overlap, so the balancing needs no atomic operations; the stack of the search lies in the registers of the warp;
//  - limits: 159 numbers and 4095 pairs in the main class of a leftover; bigger ones are left to the processor.
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include "karta_perebor.h"
using namespace std;

typedef uint32_t u32;
typedef uint64_t u64;

static const int GPU_MAX_N = 160;
static const int GPU_MAX_OP = 4095; // fits in 12 bits
static const int GPU_PROP_CAP = 384;
static const int MAX_QDEPTH = 72;

struct alignas(16) OptGPU {
  uint16_t it0, it1, it2, it3;
  uint8_t b0, b1, b2, b3;
  uint8_t r, c, pad0, pad1;
};

struct InstMeta {
  int n, nhard, items, n_hard_items, n_op;
  int off_op, off_L, off_st, off_bmask, off_bav, off_w, off_p;
};

struct GpuPar {
  int n_warps, wpb, runs_per_warp, clim, use_clim, isel, rand_beta, order_mode, bin_branch, div_mode;
  int sink_mode, sink_prune, sink0, soft_chk, sink_step, sink_sweeps, sink_swmin, sink_adapt, sink_minl;
  float sink_thr, beta, jit;
  int it_pad, n_pad, op_pad, sm_words_per_warp;
  int o_mask, o_av, o_wdeg, o_pq, o_inq, o_pick, o_ptrail, o_sc, o_q;
  int max_hits, n_left;
  u32 base_seed;
};

struct HitRec {
  int lid;
  int nodes;
  uint8_t pick[GPU_MAX_N];
};

// ==================== DEVICE HELPERS ====================
#define FN __device__ __forceinline__

FN OptGPU load_opt(const OptGPU* p) {
  const uint4 v = __ldg((const uint4*)p);
  OptGPU o;
  o.it0 = uint16_t(v.x & 0xffffu); o.it1 = uint16_t(v.x >> 16);
  o.it2 = uint16_t(v.y & 0xffffu); o.it3 = uint16_t(v.y >> 16);
  o.b0 = uint8_t(v.z & 0xffu); o.b1 = uint8_t((v.z >> 8) & 0xffu);
  o.b2 = uint8_t((v.z >> 16) & 0xffu); o.b3 = uint8_t(v.z >> 24);
  o.r = uint8_t(v.w & 0xffu); o.c = uint8_t((v.w >> 8) & 0xffu);
  o.pad0 = 0; o.pad1 = 0;
  return o;
}

FN int opt_it(const OptGPU& o, int k) {
  return (k == 0) ? int(o.it0) : ((k == 1) ? int(o.it1) : ((k == 2) ? int(o.it2) : int(o.it3)));
}

FN uint8_t opt_b(const OptGPU& o, int k) {
  return (k == 0) ? o.b0 : ((k == 1) ? o.b1 : ((k == 2) ? o.b2 : o.b3));
}

FN void smask_clr(u64* s_mask, int it, uint8_t b) {
  atomicAnd(((u32*)&s_mask[it]) + (b >> 5), ~(1u << (b & 31)));
}

FN void smask_set(u64* s_mask, int it, uint8_t b) {
  atomicOr(((u32*)&s_mask[it]) + (b >> 5), 1u << (b & 31));
}

FN u32 xorshift32(u32& x) {
  x ^= x << 13; x ^= x >> 17; x ^= x << 5;
  return x;
}

FN float hash_gumbel(u32 seed, int e) {
  u32 h = (seed ^ (u32(e) * 0x9E3779B9u)) * 0x85EBCA6Bu;
  h ^= h >> 13; h *= 0xC2B2AE35u; h ^= h >> 16;
  const float u = (float(h & 0x3fffffu) + 0.5f) * (1.0f / 4194304.0f);
  return -0.69314718f * __log2f(-0.69314718f * __log2f(u));
}

FN float hash_u01(u32 seed, int it) {
  u32 h = (seed ^ (u32(it) * 0x9E3779B9u)) * 0x85EBCA6Bu;
  h ^= h >> 16;
  return float(h & 0xffffu) * (1.0f / 65536.0f);
}

// Frame packing into 1 u64 (58 bits used):
// bi(9) | kt0(11) | pt0(7) | kt1(11) | pt1(7) | last_e(11) | phase(1) | did_sink(1)
FN u64 pack_frame(int bi, int kt0, int pt0, int kt1, int pt1, int last_e, int phase, int did_sink) {
  return (u64(bi & 0x3ff))
       | (u64(kt0 & 0xfff) << 10)
       | (u64(pt0 & 0xff)  << 22)
       | (u64(kt1 & 0xfff) << 30)
       | (u64(pt1 & 0xff)  << 42)
       | (u64(last_e & 0xfff) << 50)
       | (u64(phase & 1)   << 62)
       | (u64(did_sink & 1) << 63);
}
FN int fr_bi(u64 f)       { return int(f & 0x3ffULL); }
FN int fr_kt0(u64 f)      { return int((f >> 10) & 0xfffULL); }
FN int fr_pt0(u64 f)      { return int((f >> 22) & 0xffULL); }
FN int fr_kt1(u64 f)      { return int((f >> 30) & 0xfffULL); }
FN int fr_pt1(u64 f)      { return int((f >> 42) & 0xffULL); }
FN int fr_last_e(u64 f)   { return int((f >> 50) & 0xfffULL); }
FN int fr_phase(u64 f)    { return int((f >> 62) & 1ULL); }
FN int fr_did_sink(u64 f) { return int((f >> 63) & 1ULL); }

// Non-inlined warp helper for undo (called 3 times in DFS loop — prevents code/reg bloat!)
__device__ __noinline__ void warp_undo(
    u32 L, int kt0, int pt0, int& kt, int& pt, int& left,
    const OptGPU* c_op, u64* s_mask, int8_t* s_av, uint8_t* s_pick,
    const uint16_t* s_ptrail, const uint16_t* g_ktrail)
{
  const int old_pt = pt;
  if (L == 0u) {
    int p = old_pt;
    while (p > pt0) {
      const int e = int(s_ptrail[--p]);
      const OptGPU o = load_opt(&c_op[e]);
      s_pick[o.r] = 255;
      s_av[o.it0]++; s_av[o.it1]++; s_av[o.it2]++; s_av[o.it3]++;
    }
  }
  left += (old_pt - pt0);
  pt = pt0;
  for (int idx = kt0 + int(L); idx < kt; idx += 32) {
    const OptGPU o = load_opt(&c_op[g_ktrail[idx]]);
    smask_set(s_mask, int(o.it0), o.b0);
    smask_set(s_mask, int(o.it1), o.b1);
    smask_set(s_mask, int(o.it2), o.b2);
    smask_set(s_mask, int(o.it3), o.b3);
  }
  kt = kt0;
  __syncwarp();
}

// Non-inlined warp helper for 32-wide Parallel Warm-Start Clamped Sinkhorn (Fused Mag-Apply -> Row Pass)!
template<bool USE_WDEG>
__device__ __noinline__ bool warp_sinkhorn(
    u32 L, int n, int items, int n_hard, int sweeps, int swmin, int adapt, int sink_prune, int soft_chk, float sink_thr,
    const OptGPU* c_op, const uint16_t* c_L, const int* c_st,
    const u64* s_mask, const int8_t* s_av, u32* s_wdeg, float* s_fac, __half* s_q,
    u32& loc_sc, u32& loc_sp)
{
  if (L == 0u) loc_sc++;
  float prev_res = 1e30f;
  const int lim_it = soft_chk ? items : n_hard;
  bool mag_pending = false;
  for (int sw = 0; sw < sweeps; sw++) {
    // 1. Rows (fused with previous sweep's magnitude factor application -> saves 1 full pass + sync per sweep!)
    for (int r = int(L); r < n; r += 32) {
      if (s_av[r] <= 0) continue;
      u64 m = s_mask[r];
      const int st = __ldg(&c_st[r]);
      float sr = 0.f;
      u64 m2 = m;
      if (!mag_pending) {
        while (m2 != 0ULL) {
          const int b = __ffsll((long long)m2) - 1; m2 &= m2 - 1ULL;
          const int e = int(__ldg(&c_L[st + b]));
          float q = __half2float(s_q[e]);
          if (sw == 0 && q < 1e-6f) { q = 1e-6f; s_q[e] = __float2half(q); }
          sr += q;
        }
      } else {
        while (m2 != 0ULL) {
          const int b = __ffsll((long long)m2) - 1; m2 &= m2 - 1ULL;
          const int e = int(__ldg(&c_L[st + b]));
          const OptGPU o = load_opt(&c_op[e]);
          float q = __half2float(s_q[e]) * s_fac[int(o.it2) - 2 * n] * s_fac[int(o.it3) - 2 * n];
          if (q > 0.995f) q = 0.995f;
          s_q[e] = __float2half(q);
          sr += q;
        }
      }
      if (sr > 1e-12f) {
        const float inv = __frcp_rn(sr);
        while (m != 0ULL) {
          const int b = __ffsll((long long)m) - 1; m &= m - 1ULL;
          const int e = int(__ldg(&c_L[st + b]));
          s_q[e] = __float2half(__half2float(s_q[e]) * inv);
        }
      }
    }
    mag_pending = false;
    __syncwarp();
    // 2. Cols (each lane owns distinct cols -> zero conflicts!)
    for (int c = n + int(L); c < 2 * n; c += 32) {
      if (s_av[c] <= 0) continue;
      u64 m = s_mask[c];
      const int st = __ldg(&c_st[c]);
      float sc = 0.f;
      u64 m2 = m;
      while (m2 != 0ULL) {
        const int b = __ffsll((long long)m2) - 1; m2 &= m2 - 1ULL;
        sc += __half2float(s_q[__ldg(&c_L[st + b])]);
      }
      if (sc > 1e-12f) {
        const float inv = __frcp_rn(sc);
        while (m != 0ULL) {
          const int b = __ffsll((long long)m) - 1; m &= m - 1ULL;
          const int e = int(__ldg(&c_L[st + b]));
          s_q[e] = __float2half(__half2float(s_q[e]) * inv);
        }
      }
    }
    __syncwarp();
    // 3. Magnitudes
    for (int it = 2 * n + int(L); it < items; it += 32) {
      const int a = int(s_av[it]);
      if (a <= 0) { s_fac[it - 2 * n] = 1.f; continue; }
      u64 m = s_mask[it];
      const int st = __ldg(&c_st[it]);
      float sm = 0.f;
      while (m != 0ULL) {
        const int b = __ffsll((long long)m) - 1; m &= m - 1ULL;
        sm += __half2float(s_q[__ldg(&c_L[st + b])]);
      }
      float f = 1.f;
      if (it < n_hard) {
        f = (sm > 1e-12f) ? rsqrtf(sm * __frcp_rn(float(a))) : 1.f;
        f = fminf(10.f, fmaxf(0.1f, f));
      } else if (sm > float(a)) {
        f = fmaxf(0.1f, rsqrtf(sm * __frcp_rn(float(a))));
      }
      s_fac[it - 2 * n] = f;
    }
    __syncwarp();

    const bool do_chk = sink_prune && ((sw == sweeps - 1) || (adapt > 0 && (sw + 1) >= swmin && (((sw + 1 - swmin) & 1) == 0)));
    if (sw == sweeps - 1 || do_chk) {
      for (int r = int(L); r < n; r += 32) {
        if (s_av[r] <= 0) continue;
        u64 m = s_mask[r];
        const int st = __ldg(&c_st[r]);
        while (m != 0ULL) {
          const int b = __ffsll((long long)m) - 1; m &= m - 1ULL;
          const int e = int(__ldg(&c_L[st + b]));
          const OptGPU o = load_opt(&c_op[e]);
          float v = __half2float(s_q[e]) * s_fac[int(o.it2) - 2 * n] * s_fac[int(o.it3) - 2 * n];
          if (v > 0.995f) v = 0.995f;
          s_q[e] = __float2half(v);
        }
      }
      __syncwarp();
      mag_pending = false;
    } else {
      mag_pending = true;
    }

    if (do_chk) {
      float max_res = 0.f;
      int worst_it = -1;
      for (int it = int(L); it < lim_it; it += 32) {
        const int a = int(s_av[it]);
        if (a <= 0) continue;
        u64 m = s_mask[it];
        const int st = __ldg(&c_st[it]);
        float sm = 0.f;
        while (m != 0ULL) {
          const int b = __ffsll((long long)m) - 1; m &= m - 1ULL;
          sm += __half2float(s_q[__ldg(&c_L[st + b])]);
        }
        const float err = (it < n_hard) ? fabsf(sm - float(a)) : fmaxf(0.f, sm - float(a));
        if (err > max_res) { max_res = err; worst_it = it; }
      }
      #pragma unroll
      for (int off = 16; off > 0; off >>= 1) {
        const float oe = __shfl_xor_sync(0xffffffffu, max_res, off);
        const int ow = __shfl_xor_sync(0xffffffffu, worst_it, off);
        if (oe > max_res) { max_res = oe; worst_it = ow; }
      }
      if (max_res <= sink_thr) return true;
      if (sw == sweeps - 1 || (adapt == 2 && prev_res < 1e9f && max_res > prev_res * 0.97f && max_res > sink_thr * 1.4f)) {
        if (L == 0u) {
          loc_sp++;
          if (USE_WDEG && worst_it >= 0 && worst_it < n_hard) s_wdeg[worst_it]++;
        }
        __syncwarp();
        return false;
      }
      prev_res = max_res;
    }
  }
  return true;
}

// Non-inlined warp helper for propagate (single call site of put_opt & kill_wave!)
template<bool USE_WDEG>
__device__ __noinline__ bool warp_propagate(
    u32 L, int first_e, int n_hard, int& kt, int& pt, int& left, u32& loc_props,
    const OptGPU* c_op, const uint16_t* c_L, const int* c_st,
    u64* s_mask, int8_t* s_av, u32* s_wdeg, uint16_t* s_pq, u32* s_inq,
    uint8_t* s_pick, uint16_t* s_ptrail, u32* s_sc, uint16_t* g_ktrail)
{
  const u32 lane_lt = (1u << L) - 1u;

  auto push_q_lane0 = [&](int oit) {
    const u32 bit = 1u << (oit & 31);
    if ((s_inq[oit >> 5] & bit) == 0u) {
      s_inq[oit >> 5] |= bit;
      const u32 pos = s_sc[0]++;
      if (pos < u32(GPU_PROP_CAP)) s_pq[pos] = uint16_t(oit);
    }
  };

  auto put_one = [&](int e) -> bool {
    const OptGPU o = load_opt(&c_op[e]);
    if (((s_mask[o.it0] >> o.b0) & 1ULL) == 0ULL) return false;
    int ok0 = 1;
    if (L == 0u) {
      s_ptrail[pt] = uint16_t(e);
      g_ktrail[kt] = uint16_t(e);
      s_pick[o.r] = uint8_t(o.c);
      s_mask[o.it0] &= ~(1ULL << o.b0); s_av[o.it0]--;
      s_mask[o.it1] &= ~(1ULL << o.b1); s_av[o.it1]--;
      s_mask[o.it2] &= ~(1ULL << o.b2); s_av[o.it2]--;
      s_mask[o.it3] &= ~(1ULL << o.b3); s_av[o.it3]--;
      const int m2 = int(o.it2), m3 = int(o.it3);
      if (m2 < n_hard && s_av[m2] > 0) {
        const int c = __popcll(s_mask[m2]);
        if (c < int(s_av[m2])) { ok0 = 0; if (USE_WDEG) s_wdeg[m2]++; }
        else if (c == int(s_av[m2])) push_q_lane0(m2);
      }
      if (m3 < n_hard && s_av[m3] > 0) {
        const int c = __popcll(s_mask[m3]);
        if (c < int(s_av[m3])) { ok0 = 0; if (USE_WDEG) s_wdeg[m3]++; }
        else if (c == int(s_av[m3])) push_q_lane0(m3);
      }
    }
    pt++; kt++; left--;
    ok0 = __shfl_sync(0xffffffffu, ok0, 0);
    __syncwarp();
    if (!ok0) return false;

    #pragma unroll 1
    for (int k = 0; k < 4; k++) {
      const int sat_it = opt_it(o, k);
      if (s_av[sat_it] != 0) continue;
      #pragma unroll 1
      for (int wave_off = 0; wave_off <= 32; wave_off += 32) {
        u32 word = 0u;
        if (L == 0u) {
          const u64 m = s_mask[sat_it];
          word = (wave_off == 0) ? u32(m) : u32(m >> 32);
          if (word != 0u) {
            if (wave_off == 0) s_mask[sat_it] = m & 0xffffffff00000000ULL;
            else               s_mask[sat_it] = m & 0x00000000ffffffffULL;
          }
        }
        word = __shfl_sync(0xffffffffu, word, 0);
        if (word == 0u) continue;
        __syncwarp();
        const bool has = ((word >> L) & 1u) != 0u;
        const u32 ballot = __ballot_sync(0xffffffffu, has);
        const int cnt = __popc(ballot);
        OptGPU fo;
        if (has) {
          const int f = int(__ldg(&c_L[__ldg(&c_st[sat_it]) + wave_off + int(L)]));
          g_ktrail[kt + __popc(ballot & lane_lt)] = uint16_t(f);
          fo = load_opt(&c_op[f]);
          if (int(fo.it0) != sat_it) smask_clr(s_mask, int(fo.it0), fo.b0);
          if (int(fo.it1) != sat_it) smask_clr(s_mask, int(fo.it1), fo.b1);
          if (int(fo.it2) != sat_it) smask_clr(s_mask, int(fo.it2), fo.b2);
          if (int(fo.it3) != sat_it) smask_clr(s_mask, int(fo.it3), fo.b3);
        }
        kt += cnt;
        __syncwarp();
        bool bad = false;
        if (has) {
          #pragma unroll 1
          for (int q = 0; q < 4; q++) {
            const int oit = opt_it(fo, q);
            if (oit != sat_it && oit < n_hard && s_av[oit] > 0) {
              const int c = __popcll(s_mask[oit]);
              if (c < int(s_av[oit])) {
                bad = true;
                if (USE_WDEG) atomicAdd(&s_wdeg[oit], 1u);
              } else if (c == int(s_av[oit])) {
                const u32 bit = 1u << (oit & 31);
                if ((atomicOr(&s_inq[oit >> 5], bit) & bit) == 0u) {
                  const u32 pos = atomicAdd(&s_sc[0], 1u);
                  if (pos < u32(GPU_PROP_CAP)) s_pq[pos] = uint16_t(oit);
                }
              }
            }
          }
        }
        __syncwarp();
        if (__any_sync(0xffffffffu, bad)) return false;
      }
    }
    return true;
  };

  int qh = 0;
  int next_e = first_e;
  u64 cur_m = 0ULL;
  int cur_st = 0;
  for (;;) {
    if (next_e >= 0) {
      if (!put_one(next_e)) return false;
      next_e = -1;
    }
    if (cur_m != 0ULL) {
      const int bit = __ffsll((long long)cur_m) - 1;
      cur_m &= cur_m - 1ULL;
      next_e = int(__ldg(&c_L[cur_st + bit]));
      loc_props++;
      continue;
    }
    if (qh >= int(*(volatile u32*)&s_sc[0])) return true;
    const int item = int(s_pq[qh++]);
    if (L == 0u) s_inq[item >> 5] &= ~(1u << (item & 31));
    __syncwarp();
    if (s_av[item] == 0) continue;
    const u64 m = s_mask[item];
    const int c = __popcll(m);
    if (c < int(s_av[item])) {
      if (USE_WDEG && L == 0u) s_wdeg[item]++;
      return false;
    }
    if (c > int(s_av[item])) continue;
    cur_m = m;
    cur_st = __ldg(&c_st[item]);
  }
}

// ==================== WARP-COOPERATIVE KERNEL V2.1 ====================
template<bool USE_WDEG, bool USE_SINK>
__global__ void dfs_warp_v2_kernel(
    GpuPar P,
    const InstMeta* __restrict__ metas,
    const OptGPU* __restrict__ all_op,
    const uint16_t* __restrict__ all_L,
    const int* __restrict__ all_st,
    const u64* __restrict__ all_bmask,
    const int8_t* __restrict__ all_bav,
    const float* __restrict__ all_w,
    const float* __restrict__ all_p,
    const int* __restrict__ warp_lid,
    uint16_t* __restrict__ g_ktrail_pool,
    __half* __restrict__ g_qsave_pool,
    HitRec* __restrict__ g_hits,
    u32* __restrict__ g_stats)
{
  extern __shared__ u32 fast[];
  const u32 warp_id = threadIdx.x >> 5;
  const u32 L = threadIdx.x & 31u;
  const int gw = int(blockIdx.x) * P.wpb + int(warp_id);
  if (gw >= P.n_warps) return;

  const int lid = warp_lid[gw];
  const InstMeta M = metas[lid];
  const int n = M.n, items = M.items, n_hard = M.n_hard_items, n_op = M.n_op;

  const OptGPU*   c_op    = all_op + M.off_op;
  const uint16_t* c_L     = all_L + M.off_L;
  const int*      c_st    = all_st + M.off_st;
  const u64*      c_bmask = all_bmask + M.off_bmask;
  const int8_t*   c_bav   = all_bav + M.off_bav;
  const float*    c_w     = all_w + M.off_w;
  const float*    c_p     = all_p + M.off_p;

  u32* sm = fast + warp_id * P.sm_words_per_warp;
  u64*      s_mask   = (u64*)(sm + P.o_mask);
  int8_t*   s_av     = (int8_t*)(sm + P.o_av);
  u32*      s_wdeg   = USE_WDEG ? (sm + P.o_wdeg) : nullptr;
  uint16_t* s_pq     = (uint16_t*)(sm + P.o_pq);
  u32*      s_inq    = sm + P.o_inq;
  uint8_t*  s_pick   = (uint8_t*)(sm + P.o_pick);
  uint16_t* s_ptrail = (uint16_t*)(sm + P.o_ptrail);
  u32*      s_sc     = sm + P.o_sc;
  __half*   s_q      = USE_SINK ? (__half*)(sm + P.o_q) : nullptr;

  uint16_t* g_ktrail = g_ktrail_pool + (size_t)gw * P.op_pad;
  __half*   g_qsave  = USE_SINK ? (g_qsave_pool + (size_t)gw * MAX_QDEPTH * P.op_pad) : nullptr;

  u32 rng = (P.base_seed ^ (u32(gw + 1) * 0x9E3779B9u)) * 0x85EBCA6Bu | 1u;
  xorshift32(rng);

  u32 loc_runs = 0, loc_nodes = 0, loc_props = 0, loc_sc = 0, loc_sp = 0;

  // Register-striped DFS stack (4 * 32 = 128 frames across the warp!)
  u64 stk0 = 0, stk1 = 0, stk2 = 0, stk3 = 0;
  u32 sl0 = 0, sl1 = 0, sl2 = 0, sl3 = 0;

  auto get_frame = [&](int idx) -> u64 {
    const int seg = idx >> 5, src = idx & 31;
    u64 reg = (seg == 0) ? stk0 : ((seg == 1) ? stk1 : ((seg == 2) ? stk2 : stk3));
    return __shfl_sync(0xffffffffu, reg, src);
  };
  auto set_frame = [&](int idx, u64 val) {
    if (int(L) == (idx & 31)) {
      const int seg = idx >> 5;
      if (seg == 0) stk0 = val;
      else if (seg == 1) stk1 = val;
      else if (seg == 2) stk2 = val;
      else stk3 = val;
    }
  };
  auto get_sl = [&](int idx) -> int {
    const int seg = idx >> 5, src = idx & 31;
    u32 reg = (seg == 0) ? sl0 : ((seg == 1) ? sl1 : ((seg == 2) ? sl2 : sl3));
    return int(__shfl_sync(0xffffffffu, reg, src));
  };
  auto set_sl = [&](int idx, int val) {
    if (int(L) == (idx & 31)) {
      const int seg = idx >> 5;
      if (seg == 0) sl0 = u32(val);
      else if (seg == 1) sl1 = u32(val);
      else if (seg == 2) sl2 = u32(val);
      else sl3 = u32(val);
    }
  };

  for (int run_i = 0; run_i < P.runs_per_warp; run_i++) {
    for (int it = int(L); it < items; it += 32) {
      s_mask[it] = __ldg(&c_bmask[it]);
      s_av[it]   = __ldg(&c_bav[it]);
    }
    if (USE_WDEG) {
      for (int it = int(L); it < n_hard; it += 32) s_wdeg[it] = 1u;
    }
    for (int r = int(L); r < n; r += 32) s_pick[r] = 255;
    if (USE_SINK) {
      for (int e = int(L); e < n_op; e += 32) s_q[e] = __float2half(__ldg(&c_p[e]));
    }
    if (L < 20u) s_inq[L] = 0u;

    const u32 run_seed = xorshift32(rng);
    const u32 jit_seed = xorshift32(rng);
    float cur_beta = P.beta;
    if (P.rand_beta) {
      const float u = float(xorshift32(rng) & 0xffffu) * (1.0f / 65536.0f);
      cur_beta = P.beta * __expf(-0.9162907f + u * 1.5040774f);
    }
    int cur_sstep = P.sink_step;
    int cur_sweeps = P.sink_sweeps;
    if (P.div_mode) {
      const u32 r1 = xorshift32(rng);
      const u32 r2 = xorshift32(rng);
      // Diverse general schedule: sstep in {2,2,3,4} (or {1,2,3,4} if div_mode==2), sweeps in {8,8,10,12}
      const int ss_tbl[4] = { P.div_mode == 2 ? 1 : 2, 2, 3, 4 };
      const int sw_tbl[4] = { 8, 8, 10, 12 };
      cur_sstep = ss_tbl[r1 & 3u];
      cur_sweeps = sw_tbl[r2 & 3u];
    }
    const int n_q_u4 = P.op_pad >> 3;
    auto save_q = [&](int slot) {
      uint4* d4 = (uint4*)(g_qsave + (size_t)slot * P.op_pad);
      const uint4* s4 = (const uint4*)s_q;
      for (int i = int(L); i < n_q_u4; i += 32) d4[i] = s4[i];
    };
    auto restore_q = [&](int slot) {
      const uint4* s4 = (const uint4*)(g_qsave + (size_t)slot * P.op_pad);
      uint4* d4 = (uint4*)s_q;
      for (int i = int(L); i < n_q_u4; i += 32) d4[i] = s4[i];
    };
    __syncwarp();

    int kt = 0, pt = 0, left = n, sp = 0;
    int nodes = 0, conflicts = 0;
    int last_sink_left = n, qdepth = 0;

    auto over_limit = [&]() -> bool {
      return P.use_clim ? (conflicts >= P.clim) : (nodes >= P.clim);
    };

    auto clear_q = [&]() {
      if (L < 20u) s_inq[L] = 0u;
      if (L == 0u) s_sc[0] = 0u;
      __syncwarp();
    };

    auto kill_single = [&](int e) -> bool {
      const OptGPU o = load_opt(&c_op[e]);
      if (((s_mask[o.it0] >> o.b0) & 1ULL) == 0ULL) return true;
      int ok0 = 1;
      if (L == 0u) {
        g_ktrail[kt] = uint16_t(e);
        #pragma unroll 1
        for (int k = 0; k < 4; k++) {
          const int it = opt_it(o, k);
          const uint8_t b = opt_b(o, k);
          const u64 nm = s_mask[it] & ~(1ULL << b);
          s_mask[it] = nm;
          if (it < n_hard && s_av[it] > 0) {
            const int c = __popcll(nm);
            if (c < int(s_av[it])) { ok0 = 0; if (USE_WDEG) s_wdeg[it]++; }
            else if (c == int(s_av[it])) {
              const u32 bit = 1u << (it & 31);
              if ((s_inq[it >> 5] & bit) == 0u) {
                s_inq[it >> 5] |= bit;
                const u32 pos = s_sc[0]++;
                if (pos < u32(GPU_PROP_CAP)) s_pq[pos] = uint16_t(it);
              }
            }
          }
        }
      }
      kt++;
      ok0 = __shfl_sync(0xffffffffu, ok0, 0);
      __syncwarp();
      return ok0 != 0;
    };

    // Initial unit propagation check
    clear_q();
    bool init_bad = false;
    for (int it = int(L); it < n_hard; it += 32) {
      const int c = __popcll(s_mask[it]);
      if (c < int(s_av[it])) init_bad = true;
      else if (c == int(s_av[it])) {
        const u32 bit = 1u << (it & 31);
        if ((atomicOr(&s_inq[it >> 5], bit) & bit) == 0u) {
          const u32 pos = atomicAdd(&s_sc[0], 1u);
          if (pos < u32(GPU_PROP_CAP)) s_pq[pos] = uint16_t(it);
        }
      }
    }
    __syncwarp();
    bool alive_run = !__any_sync(0xffffffffu, init_bad) &&
        warp_propagate<USE_WDEG>(L, -1, n_hard, kt, pt, left, loc_props, c_op, c_L, c_st,
                                 s_mask, s_av, s_wdeg, s_pq, s_inq, s_pick, s_ptrail, s_sc, g_ktrail);
    if (USE_SINK && alive_run && P.sink0) {
      warp_sinkhorn<USE_WDEG>(L, n, items, n_hard, P.sink_sweeps, P.sink_swmin, 0, 0, 0, P.sink_thr,
                              c_op, c_L, c_st, s_mask, s_av, s_wdeg, (float*)s_pq, s_q, loc_sc, loc_sp);
    }
    last_sink_left = left;

    // Iterative 5-state DFS: 0=ENTER, 1=TRY_NEXT, 2=BACKTRACK, 3=AFTER_FAIL, 4=FAIL_FRAME
    int state = 0;
    bool solved = false;
    while (alive_run) {
      if (state == 0) { // ENTER
        if (left == 0) {
          bool bad_h = false;
          for (int it = 2 * n + int(L); it < n_hard; it += 32) if (s_av[it] != 0) bad_h = true;
          if (!__any_sync(0xffffffffu, bad_h)) { solved = true; break; }
          state = 2; continue;
        }
        nodes++;
        if (over_limit() || sp >= 126) break;                                 // the stack holds 128 frames

        int did_sink = 0;
        const int old_sink_left = last_sink_left;
        if (USE_SINK && (last_sink_left - left >= cur_sstep) && left >= P.sink_minl && qdepth < MAX_QDEPTH) {
          save_q(qdepth);
          __syncwarp();
          if (!warp_sinkhorn<USE_WDEG>(L, n, items, n_hard, cur_sweeps, P.sink_swmin, P.sink_adapt, P.sink_prune, P.soft_chk, P.sink_thr,
                                       c_op, c_L, c_st, s_mask, s_av, s_wdeg, (float*)s_pq, s_q, loc_sc, loc_sp)) {
            restore_q(qdepth);
            __syncwarp();
            conflicts++;
            state = 2; continue;
          }
          qdepth++;
          did_sink = 1;
          last_sink_left = left;
        }

        float bsc = 1e30f;
        int bi = -1;
        bool wipeout = false;
        for (int it = int(L); it < n_hard; it += 32) {
          const int a = int(s_av[it]);
          if (a <= 0) continue;
          const u64 m = s_mask[it];
          const int c = __popcll(m);
          const int dom = c - a + 1;
          if (dom <= 0) {
            wipeout = true;
            if (USE_WDEG) atomicAdd(&s_wdeg[it], 1u);
          } else {
            float sc = float(dom);
            if (P.isel == 6 || P.isel == 8) sc += 0.45f * hash_u01(jit_seed, it);
            if (USE_SINK && (P.isel == 7 || P.isel >= 10)) {
              float sumq = 0.f, maxq = 0.f;
              const int st = __ldg(&c_st[it]);
              u64 mm = m;
              while (mm != 0ULL) {
                const int b = __ffsll((long long)mm) - 1; mm &= mm - 1ULL;
                const float q = __half2float(s_q[__ldg(&c_L[st + b])]);
                sumq += q;
                if (q > maxq) maxq = q;
              }
              const float raw_conf = (sumq > 1e-12f) ? (maxq / sumq) : (1.0f / float(c));
              const float pmax = fminf(1.0f, raw_conf * float(a));
              if (P.isel == 7)       sc = float(dom) + 0.5f * (1.0f - raw_conf);
              else if (P.isel == 10) sc = float(dom) * (1.0f - pmax) + 0.01f * float(dom);
              else if (P.isel == 11) sc = (1.0f - pmax) + 0.01f * float(dom);
              else if (P.isel == 12) sc = float(dom) + 0.5f * (1.0f - pmax);
              else if (P.isel == 13) sc = float(dom) + 0.4f * (1.0f - pmax) + 0.15f * hash_u01(jit_seed, it);
              else if (P.isel == 14) sc = float(dom) * (1.0f - pmax) + 0.01f * float(dom) + 0.15f * hash_u01(jit_seed, it);
              else if (P.isel == 15) sc = float(dom) + 0.5f * (1.0f - pmax);
              else if (P.isel == 16) sc = float(dom) * (1.0f - pmax) + 0.05f * float(dom);
              else if (P.isel == 18) sc = (1.0f - pmax) + 0.01f * float(dom) + P.jit * hash_u01(jit_seed, it);
              else if (P.isel == 19) sc = (1.0f - pmax) + 0.01f * float(dom) + 0.12f * hash_u01(jit_seed, it);
            }
            if (USE_WDEG) sc /= float(s_wdeg[it]);
            if (sc < bsc || (sc == bsc && it < bi)) { bsc = sc; bi = it; }
          }
        }
        if (__any_sync(0xffffffffu, wipeout)) {
          if (USE_SINK && did_sink) {
            qdepth--;
            restore_q(qdepth);
            last_sink_left = old_sink_left;
            __syncwarp();
          }
          conflicts++;
          state = 2; continue;
        }
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) {
          const float osc = __shfl_xor_sync(0xffffffffu, bsc, off);
          const int obi = __shfl_xor_sync(0xffffffffu, bi, off);
          if (osc < bsc || (osc == bsc && obi >= 0 && (bi < 0 || obi < bi))) { bsc = osc; bi = obi; }
        }
        if (bi < 0) {
          if (USE_SINK && did_sink) {
            qdepth--;
            restore_q(qdepth);
            last_sink_left = old_sink_left;
            __syncwarp();
          }
          state = 2; continue;
        }
        set_frame(sp, pack_frame(bi, kt, pt, 0, 0, 0, 0, did_sink));
        if (USE_SINK) set_sl(sp, old_sink_left);
        sp++;
        state = 1; // TRY_NEXT
      } else if (state == 1) { // TRY_NEXT
        const u64 f = get_frame(sp - 1);
        const int bi = fr_bi(f);
        const u64 m = s_mask[bi];
        if (m == 0ULL) { state = 4; continue; }
        const int st_base = __ldg(&c_st[bi]);
        float bp = -1e30f;
        int be = -1;
        auto eval_opt = [&](int e) -> float {
          float w;
          if (USE_SINK) {
            const float q = fminf(0.995f, fmaxf(1e-6f, __half2float(s_q[e])));
            w = (P.order_mode == 1) ? __logf(q / (1.0f - q)) : __logf(q);
          } else {
            w = __ldg(&c_w[e]);
          }
          return cur_beta * w + hash_gumbel(run_seed, e);
        };
        if (((m >> L) & 1ULL) != 0ULL) {
          const int e = int(__ldg(&c_L[st_base + int(L)]));
          bp = eval_opt(e); be = e;
        }
        if ((m >> 32) != 0ULL && (((m >> (L + 32u)) & 1ULL) != 0ULL)) {
          const int e = int(__ldg(&c_L[st_base + int(L) + 32]));
          const float p = eval_opt(e);
          if (p > bp || (p == bp && e < be)) { bp = p; be = e; }
        }
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) {
          const float op = __shfl_xor_sync(0xffffffffu, bp, off);
          const int oe = __shfl_xor_sync(0xffffffffu, be, off);
          if (op > bp || (op == bp && oe >= 0 && (be < 0 || oe < be))) { bp = op; be = oe; }
        }
        if (be < 0) { state = 4; continue; }
        const int kt1 = kt, pt1 = pt;
        set_frame(sp - 1, pack_frame(bi, fr_kt0(f), fr_pt0(f), kt1, pt1, be, fr_phase(f), fr_did_sink(f)));
        clear_q();
        if (warp_propagate<USE_WDEG>(L, be, n_hard, kt, pt, left, loc_props, c_op, c_L, c_st,
                                     s_mask, s_av, s_wdeg, s_pq, s_inq, s_pick, s_ptrail, s_sc, g_ktrail)) {
          state = 0; // ENTER child
        } else {
          conflicts++;
          warp_undo(L, kt1, pt1, kt, pt, left, c_op, s_mask, s_av, s_pick, s_ptrail, g_ktrail);
          state = 3; // AFTER_FAIL
        }
      } else if (state == 2) { // BACKTRACK
        if (sp == 0) break;
        const u64 f = get_frame(sp - 1);
        if (fr_phase(f) == 1) { state = 4; continue; }
        warp_undo(L, fr_kt1(f), fr_pt1(f), kt, pt, left, c_op, s_mask, s_av, s_pick, s_ptrail, g_ktrail);
        state = 3; // AFTER_FAIL
      } else if (state == 3) { // AFTER_FAIL
        if (over_limit()) break;
        const u64 f = get_frame(sp - 1);
        const int le = fr_last_e(f), bi = fr_bi(f);
        clear_q();
        if (!kill_single(le) ||
            !warp_propagate<USE_WDEG>(L, -1, n_hard, kt, pt, left, loc_props, c_op, c_L, c_st,
                                      s_mask, s_av, s_wdeg, s_pq, s_inq, s_pick, s_ptrail, s_sc, g_ktrail)) {
          conflicts++;
          state = 4; // FAIL_FRAME
        } else if (s_av[bi] == 0 || (P.bin_branch && sp < 124)) {
          set_frame(sp - 1, f | (1ULL << 62)); // phase = 1
          state = 0; // ENTER forced or binary-branch right child
        } else {
          state = 1; // TRY_NEXT
        }
      } else { // state == 4: FAIL_FRAME
        sp--;
        const u64 f = get_frame(sp);
        warp_undo(L, fr_kt0(f), fr_pt0(f), kt, pt, left, c_op, s_mask, s_av, s_pick, s_ptrail, g_ktrail);
        if (USE_SINK && fr_did_sink(f)) {
          qdepth--;
          restore_q(qdepth);
          last_sink_left = get_sl(sp);
          __syncwarp();
        }
        if (sp == 0 || over_limit()) break;
        state = 2; // BACKTRACK
      }
    }

    loc_runs++;
    loc_nodes += u32(nodes);
    if (solved) {
      u32 hidx = 0u;
      if (L == 0u) hidx = atomicAdd(&g_stats[0], 1u);
      hidx = __shfl_sync(0xffffffffu, hidx, 0);
      if (int(hidx) < P.max_hits) {
        if (L == 0u) {
          g_hits[hidx].lid = lid;
          g_hits[hidx].nodes = nodes;
        }
        for (int r = int(L); r < n; r += 32) g_hits[hidx].pick[r] = s_pick[r];
      }
      __syncwarp();
    }
  }

  if (L == 0u) {
    atomicAdd(&g_stats[1], loc_runs);
    atomicAdd((unsigned long long*)&g_stats[2], (unsigned long long)loc_nodes);
    atomicAdd((unsigned long long*)&g_stats[4], (unsigned long long)loc_props);
    if (USE_SINK) {
      atomicAdd(&g_stats[6], loc_sc);
      atomicAdd(&g_stats[7], loc_sp);
    }
  }
}
// ==================== HOST SIDE ====================
#define TRY(x) do{ cudaError_t e_=(x); if(e_!=cudaSuccess){ snprintf(err,sizeof err,"CUDA: %s at line %d",cudaGetErrorString(e_),__LINE__); return err; } }while(0)
static char err[256]; enum{ OPS=4096, ITEMS=640 };
static struct{ int warps=0,cap=0,tasks=0; InstMeta*meta; OptGPU*op; uint16_t*L; int*st; u64*mask; int8_t*av; float*w,*p; int*lid; uint16_t*trail; __half*save; HitRec*hits,*hh; u32*stats,*hs; GpuPar P; size_t sh=0; } G;
static const auto KERNEL=&dfs_warp_v2_kernel<false,true>;
const char*gp_open(int warps,int tasks){ G.warps=warps; G.cap=tasks; const size_t T=tasks; TRY(cudaMalloc(&G.meta,T*sizeof(InstMeta))); TRY(cudaMalloc(&G.op,T*OPS*sizeof(OptGPU))); TRY(cudaMalloc(&G.L,T*OPS*4*2)); TRY(cudaMalloc(&G.st,T*(ITEMS+1)*4)); TRY(cudaMalloc(&G.mask,T*ITEMS*8)); TRY(cudaMalloc(&G.av,T*ITEMS)); TRY(cudaMalloc(&G.w,T*OPS*4)); TRY(cudaMalloc(&G.p,T*OPS*4)); TRY(cudaMalloc(&G.lid,(size_t)warps*4));
  TRY(cudaMalloc(&G.trail,(size_t)warps*OPS*2)); TRY(cudaMalloc(&G.save,(size_t)warps*MAX_QDEPTH*OPS*2)); const size_t mh=max(16384,warps*4); TRY(cudaMalloc(&G.hits,mh*sizeof(HitRec))); TRY(cudaMalloc(&G.stats,32)); TRY(cudaMallocHost(&G.hh,mh*sizeof(HitRec))); TRY(cudaMallocHost(&G.hs,32)); return nullptr; }
bool gp_fits(const GpTask&t){ return t.n<GPU_MAX_N&&(int)t.op.size()<=GPU_MAX_OP&&t.items<=ITEMS; }
const char*gp_load(const vector<GpTask>&T){ const int nt=min((int)T.size(),G.cap); if(!nt)return "no tasks"; G.tasks=nt; vector<InstMeta> me(nt); vector<OptGPU> op; vector<uint16_t> L; vector<int> st; vector<u64> mask; vector<int8_t> av; vector<float> w,p; int mi=0,mn=0,mo=0,mm=0;
  for(int j=0;j<nt;j++){ const GpTask&t=T[j]; InstMeta M{}; M.n=t.n;M.items=t.items;M.n_hard_items=t.hard;M.nhard=t.hard-2*t.n;M.n_op=t.op.size(); M.off_op=op.size();M.off_L=L.size();M.off_st=st.size();M.off_bmask=mask.size();M.off_bav=av.size();M.off_w=w.size();M.off_p=p.size(); me[j]=M; mi=max(mi,t.items);mn=max(mn,t.n);mo=max(mo,M.n_op);mm=max(mm,t.items-2*t.n);
    vector<vector<uint16_t>> by(t.items); for(size_t e=0;e<t.op.size();e++){ const GpOp&o=t.op[e]; OptGPU g{}; g.it0=o.it[0];g.it1=o.it[1];g.it2=o.it[2];g.it3=o.it[3];g.b0=o.bit[0];g.b1=o.bit[1];g.b2=o.bit[2];g.b3=o.bit[3];g.r=o.r;g.c=o.c; op.push_back(g); p.push_back(o.p); w.push_back(logf(o.p/(1-o.p))); for(int z=0;z<4;z++)by[o.it[z]].push_back(e); }
    int at=0; for(int i=0;i<t.items;i++){ st.push_back(at); L.insert(L.end(),by[i].begin(),by[i].end()); at+=by[i].size(); mask.push_back(by[i].size()>=64?~0ull:(1ull<<by[i].size())-1); av.push_back(t.av[i]); } st.push_back(at); }
  #define UP(d,v) TRY(cudaMemcpy(G.d,v.data(),v.size()*sizeof(v[0]),cudaMemcpyHostToDevice))
  UP(meta,me);UP(op,op);UP(L,L);UP(st,st);UP(mask,mask);UP(av,av);UP(w,w);UP(p,p); vector<int> lid(G.warps); for(int i=0;i<G.warps;i++)lid[i]=(long)i*nt/G.warps; UP(lid,lid);
  GpuPar&P=G.P; P=GpuPar{}; P.n_warps=G.warps;P.wpb=1;P.isel=18;P.order_mode=1;P.bin_branch=1;P.use_clim=1;P.sink_mode=1;P.sink_step=2;P.sink_sweeps=8;P.sink_swmin=4;P.sink_minl=8;P.sink_thr=.2f; P.it_pad=(mi+7)&~7;P.n_pad=(mn+7)&~7;P.op_pad=(mo+7)&~7;P.max_hits=max(16384,G.warps*4);P.n_left=nt;
  int off=0; P.o_mask=off;off+=P.it_pad*2; P.o_av=off;off+=(P.it_pad+3)/4; P.o_wdeg=off; P.o_pq=off;off+=max((GPU_PROP_CAP*2+3)/4,(mm+7)&~7); P.o_inq=off;off+=20; P.o_pick=off;off+=(P.n_pad+3)/4; P.o_ptrail=off;off+=(P.n_pad*2+3)/4; P.o_sc=off;off+=4; off=(off+3)&~3; P.o_q=off;off+=(P.op_pad*2+3)/4; off=(off+3)&~3; P.sm_words_per_warp=off; G.sh=(size_t)off*4;
  TRY(cudaFuncSetAttribute(KERNEL,cudaFuncAttributePreferredSharedMemoryCarveout,100)); return nullptr; }
const char*gp_batch(uint32_t seed,int runs,int lim,float beta,float jit,vector<GpHit>&out,long&starts,long&nodes){ out.clear(); GpuPar&P=G.P; P.runs_per_warp=runs;P.clim=lim;P.beta=beta;P.jit=jit;P.base_seed=seed*2654435761u+1u; TRY(cudaMemset(G.stats,0,32));
  dfs_warp_v2_kernel<false,true><<<G.warps,32,G.sh>>>(P,G.meta,G.op,G.L,G.st,G.mask,G.av,G.w,G.p,G.lid,G.trail,G.save,G.hits,G.stats); TRY(cudaGetLastError()); TRY(cudaDeviceSynchronize()); TRY(cudaMemcpy(G.hs,G.stats,32,cudaMemcpyDeviceToHost)); unsigned long long n; memcpy(&n,&G.hs[2],8); nodes+=n; starts+=G.hs[1]; const int nh=min((int)G.hs[0],P.max_hits); if(!nh)return nullptr;
  TRY(cudaMemcpy(G.hh,G.hits,(size_t)nh*sizeof(HitRec),cudaMemcpyDeviceToHost)); for(int i=0;i<nh;i++){ GpHit h; h.task=G.hh[i].lid; if(h.task<0||h.task>=G.tasks)continue; h.pick.assign(G.hh[i].pick,G.hh[i].pick+GPU_MAX_N); out.push_back(h); } return nullptr; }
