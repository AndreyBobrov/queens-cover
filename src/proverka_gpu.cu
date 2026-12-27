// Is a rented NVIDIA card healthy?  nvcc -O3 -std=c++17 src/proverka_gpu.cu -o build/proverka_gpu ; build/proverka_gpu [seconds of load=60]
// 1. all free memory is written and read back with changing patterns; 2. every multiprocessor does the same long calculation in its shared memory and must get the same number as the processor;
// 3. data go to the card and back. Any difference is a fault. Watch the temperature and the clocks meanwhile (nvidia-smi).
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <chrono>
#include <vector>
using namespace std; typedef uint32_t u32;
#define OK(x) do{ cudaError_t e_=(x); if(e_!=cudaSuccess){ printf("CUDA ERROR: %s (line %d)\n",cudaGetErrorString(e_),__LINE__); exit(3); } }while(0)
__host__ __device__ inline u32 mix(u32 x){ x^=x>>16;x*=0x7feb352dU;x^=x>>15;x*=0x846ca68bU;x^=x>>16;return x; }
__host__ __device__ inline u32 pat(u32 i,u32 chunk,int p){ switch(p&7){ case 0:return 0; case 1:return 0xffffffffu; case 2:return 0xaaaaaaaau; case 3:return 0x55555555u; case 4:return 1u<<((i+p)&31); case 5:return ~(1u<<((i+p)&31)); case 6:return mix(i+chunk*2654435761u+p); default:return ~mix(i+chunk*2654435761u+p); } }
__global__ void fill(u32*a,u32 n,u32 chunk,int p){ for(u32 i=blockIdx.x*blockDim.x+threadIdx.x;i<n;i+=gridDim.x*blockDim.x)a[i]=pat(i,chunk,p); }
__global__ void check(const u32*a,u32 n,u32 chunk,int p,u32*bad){ u32 b=0,first=0; for(u32 i=blockIdx.x*blockDim.x+threadIdx.x;i<n;i+=gridDim.x*blockDim.x)if(a[i]!=pat(i,chunk,p)){if(!b)first=i;b++;} if(b){atomicAdd(bad,b);atomicMin(bad+1,first);} }
const int TH=256,WORDS=12288;                                                          // 48 KB of shared memory in every block
__global__ void work(u32*out,u32 seed,int rounds){ __shared__ u32 t[WORDS]; const u32 L=threadIdx.x; for(u32 i=L;i<WORDS;i+=TH)t[i]=mix(i^seed); __syncthreads(); u32 x=mix(L+seed); float f=1.f+(L&15)*.0625f;
  for(int r=0;r<rounds;r++){ for(u32 i=(L+r)%TH;i<WORDS;i+=TH){ const u32 j=(i*7+r)%WORDS; u32 y=t[i]; x=x*1664525u+y; f=fmaf(f,1.0009765625f,(float)(y&1023)*.0009765625f); if(f>1024.f)f*=.0009765625f; y=(y^x)+(u32)(f*16.f)+j; t[i]=y; } __syncthreads(); }
  u32 s=0; for(u32 i=L;i<WORDS;i+=TH)s=s*31u+t[i]; atomicAdd(&out[blockIdx.x],mix(s^x)); }
static u32 host(u32 seed,int rounds){ vector<u32> t(WORDS); for(u32 i=0;i<WORDS;i++)t[i]=mix(i^seed); vector<u32> x(TH); vector<float> f(TH); for(int L=0;L<TH;L++){x[L]=mix(L+seed);f[L]=1.f+(L&15)*.0625f;}
  for(int r=0;r<rounds;r++)for(int L=0;L<TH;L++)for(u32 i=(L+r)%TH;i<WORDS;i+=TH){ const u32 j=(i*7+r)%WORDS; u32 y=t[i]; x[L]=x[L]*1664525u+y; f[L]=fmaf(f[L],1.0009765625f,(float)(y&1023)*.0009765625f);   /* one rounding, as on the card */ if(f[L]>1024.f)f[L]*=.0009765625f; y=(y^x[L])+(u32)(f[L]*16.f)+j; t[i]=y; }
  u32 o=0; for(int L=0;L<TH;L++){ u32 s=0; for(u32 i=L;i<WORDS;i+=TH)s=s*31u+t[i]; o+=mix(s^x[L]); } return o; }
int main(int ac,char**av){ const double sec=ac>1?atof(av[1]):60; auto T0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();}; cudaDeviceProp p; OK(cudaGetDeviceProperties(&p,0)); int opt=0; OK(cudaDeviceGetAttribute(&opt,cudaDevAttrMaxSharedMemoryPerBlockOptin,0));
  printf("%s: %d multiprocessors, %.1f GB, shared memory per block up to %d KB, compute capability %d.%d\n",p.name,p.multiProcessorCount,p.totalGlobalMem/1073741824.,opt/1024,p.major,p.minor); long faults=0;
  { size_t n=256u<<20; vector<u32> a(n/4),b(n/4); for(size_t i=0;i<n/4;i++)a[i]=mix(i); u32*d; OK(cudaMalloc((void**)&d,n)); double t=el(); for(int r=0;r<4;r++){ OK(cudaMemcpy(d,a.data(),n,cudaMemcpyHostToDevice)); OK(cudaMemcpy(b.data(),d,n,cudaMemcpyDeviceToHost)); if(memcmp(a.data(),b.data(),n))faults++; } printf("to the card and back: %ld faults, %.1f GB/s\n",faults,8*n/(el()-t)/1e9); cudaFree(d); }
  u32*bad; OK(cudaMalloc((void**)&bad,8)); vector<u32*> A; const u32 N=64u<<20; for(;;){ u32*d; if(cudaMalloc((void**)&d,(size_t)N*4)!=cudaSuccess)break; A.push_back(d); } if(A.size()>1){cudaFree(A.back());A.pop_back();}
  long mem=0; double t; auto memory=[&](const char*when,int patterns){ t=el(); long m0=mem; for(int q=0;q<patterns;q++){ for(size_t c=0;c<A.size();c++)fill<<<2048,256>>>(A[c],N,c,q); for(size_t c=0;c<A.size();c++){ u32 z[2]={0,0xffffffffu}; OK(cudaMemcpy(bad,z,8,cudaMemcpyHostToDevice)); check<<<2048,256>>>(A[c],N,c,q,bad); OK(cudaMemcpy(z,bad,8,cudaMemcpyDeviceToHost)); if(z[0]){ mem+=z[0]; printf("MEMORY FAULT: pattern %d, chunk %zu, %u words, first %u\n",q,c,z[0],z[1]); } } }
    printf("memory, %s: %.2f GB, %d patterns, %ld wrong words, %.1f s, %.0f GB/s\n",when,A.size()*(N*4.)/1073741824.,patterns,mem-m0,el()-t,2.*patterns*A.size()*N*4./(el()-t)/1e9); };
  memory("cold",64);
  const int B=p.multiProcessorCount*8,R=20000; u32*o; OK(cudaMalloc((void**)&o,B*4)); vector<u32> h(B); const u32 ref=host(12345,R); long wrong=0,differ=0; int rounds=0; t=el(); double first=0,last=0; while(el()-t<sec){ OK(cudaMemset(o,0,B*4)); const double a=el(); work<<<B,TH>>>(o,12345,R); OK(cudaDeviceSynchronize()); const double b=el()-a; if(!first)first=b; last=b; OK(cudaMemcpy(h.data(),o,B*4,cudaMemcpyDeviceToHost)); rounds++; for(int i=0;i<B;i++)differ+=h[i]!=h[0]; for(int i=0;i<B;i++)if(h[i]!=ref){ if(wrong<10)printf("WRONG RESULT: round %d, block %d\n",rounds,i); wrong++; } }
  printf("calculation: %d rounds of %d blocks, %ld differ from the processor, %ld from each other, first round %.3f s, last %.3f s\n",rounds,B,wrong,differ,first,last);
  memory("hot",512); puts(faults+mem+wrong+differ?"THE CARD IS FAULTY":"no faults found"); return faults+mem+wrong?1:0; }
