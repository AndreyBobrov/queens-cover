// A tiny stand-in for CUDA on the processor, only to test karta_cuda.cu without an NVIDIA card (g++ -DEMU). Every thread of a block is a fiber, __syncthreads() goes on to the next one.
// It stops if the threads of a block do not meet at the same number of barriers, and if anything is written past the shared memory asked for; the shared memory starts with rubbish.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <atomic>
#include <thread>
#include <vector>
#define __global__
#define __device__
#define __forceinline__ inline __attribute__((always_inline))
struct uint3_{unsigned x,y,z;}; struct dim3{unsigned x,y,z; dim3(unsigned a=1,unsigned b=1,unsigned c=1):x(a),y(b),z(c){}};
struct Emu{ uint3_ tid,bid,bdim; uint32_t*fast; void*main_sp; std::vector<void*> sp; std::vector<char> state; int cur; const void*fn; void**args; }; // state: 0 runs, 1 at a barrier, 2 finished
inline thread_local Emu emu;
#define threadIdx emu.tid
#define blockIdx emu.bid
#define blockDim emu.bdim
#define FAST(name) uint32_t*const name=emu.fast
#define LOG2(x) log2f(x)
inline float __uint_as_float(uint32_t x){float f;memcpy(&f,&x,4);return f;} inline uint32_t __float_as_uint(float f){uint32_t x;memcpy(&x,&f,4);return x;}
inline uint32_t atomicAdd(uint32_t*p,uint32_t v){return __atomic_fetch_add(p,v,__ATOMIC_RELAXED);}
inline uint32_t atomicMin(uint32_t*p,uint32_t v){uint32_t o=__atomic_load_n(p,__ATOMIC_RELAXED);while(o>v&&!__atomic_compare_exchange_n(p,&o,v,true,__ATOMIC_RELAXED,__ATOMIC_RELAXED));return o;}
extern "C" void emu_switch(void**from,void*to);
asm(".text\n.globl emu_switch\n.type emu_switch,@function\nemu_switch:\n push %rbp\n push %rbx\n push %r12\n push %r13\n push %r14\n push %r15\n mov %rsp,(%rdi)\n mov %rsi,%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbx\n pop %rbp\n ret\n");
inline void __attribute__((noinline)) __syncthreads(){ Emu&e=emu; e.state[e.cur]=1; emu_switch(&e.sp[e.cur],e.main_sp); }
void emu_invoke(const void*fn,void**args);          // calls the kernel with its true type; defined next to it
inline void __attribute__((noinline)) emu_entry(){ emu_invoke(emu.fn,emu.args); Emu&e=emu; e.state[e.cur]=2; emu_switch(&e.sp[e.cur],e.main_sp); abort(); }
typedef int cudaError_t; typedef int cudaStream_t; enum{cudaSuccess=0,cudaDevAttrMaxSharedMemoryPerBlockOptin,cudaFuncAttributeMaxDynamicSharedMemorySize,cudaMemcpyHostToDevice,cudaMemcpyDeviceToHost,cudaStreamNonBlocking};
inline const char*cudaGetErrorString(int){return "emulator";} inline int cudaGetDeviceCount(int*n){*n=1;return 0;} inline int cudaSetDevice(int){return 0;} inline int cudaDeviceGetAttribute(int*v,int,int){const char*e=getenv("EMU_FAST");*v=e?atoi(e):65536;return 0;}
inline int cudaFuncSetAttribute(const void*,int,int){return 0;} inline int cudaStreamCreateWithFlags(int*q,int){*q=0;return 0;} inline int cudaMallocHost(void**p,size_t n){*p=malloc(n);return 0;} inline int cudaFreeHost(void*p){free(p);return 0;} inline int cudaMemcpyAsync(void*a,const void*b,size_t n,int,int){memcpy(a,b,n);return 0;} inline int cudaMemsetAsync(void*p,int v,size_t n,int){memset(p,v,n);return 0;} inline int cudaStreamDestroy(int){return 0;} inline int cudaStreamSynchronize(int){return 0;}
inline int cudaMalloc(void**p,size_t n){*p=malloc(n);memset(*p,0xAB,n);return 0;} inline int cudaFree(void*p){free(p);return 0;} inline int cudaMemset(void*p,int v,size_t n){memset(p,v,n);return 0;} inline int cudaMemcpy(void*a,const void*b,size_t n,int){memcpy(a,b,n);return 0;}
inline int cudaLaunchKernel(const void*fn,dim3 grid,dim3 block,void**args,size_t bytes,int){
  std::atomic<unsigned> next{0}; const char*t=getenv("EMU_THREADS"); const int T=t?atoi(t):4; std::vector<std::thread> th; const size_t W=bytes/4,ST=256<<10;
  for(int w=0;w<T;w++)th.emplace_back([&]{ const unsigned n=block.x; std::vector<char> stacks((size_t)n*ST+64); std::vector<uint32_t> fast(W+64); Emu&e=emu; e.sp.assign(n,nullptr); e.state.assign(n,0); e.fn=fn; e.args=args; e.bdim={n,1,1}; e.fast=fast.data();
    for(unsigned b;(b=next++)<grid.x;){ e.bid={b,0,0}; for(auto&x:fast)x=0xDEADBEEF; for(unsigned i=0;i<n;i++){ char*top=stacks.data()+(size_t)(i+1)*ST; void**s=(void**)((uintptr_t)top&~(uintptr_t)15); *--s=nullptr; *--s=(void*)emu_entry; for(int q=0;q<6;q++)*--s=nullptr; e.sp[i]=s; e.state[i]=0; }
      for(;;){ unsigned fin=0; for(unsigned i=0;i<n;i++){ e.cur=i; e.tid={i,0,0}; e.state[i]=0; emu_switch(&e.main_sp,e.sp[i]); fin+=e.state[i]==2; } if(fin==n)break; if(fin){ fprintf(stderr,"EMU: %u of %u threads finished while others wait at a barrier\n",fin,n); abort(); } }
      for(size_t i=W;i<W+64;i++)if(fast[i]!=0xDEADBEEF){ fprintf(stderr,"EMU: shared memory overrun at word %zu of %zu\n",i,W); abort(); } } });
  for(auto&x:th)x.join(); return 0; }
