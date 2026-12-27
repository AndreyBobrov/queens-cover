// The same states given to the OpenGL and to the CUDA version of the card program must lead to the same pairs (until a rounded logarithm differs). Build twice, with and without -DCUDA, and compare the output.
// usage: proba_karty file stage moves      the file: H k n skip pen1, eta gclamp, then n states and n tables (written by karta4 with PROBA=file)
#ifdef CUDA
#include "karta_cuda.h"
#else
#include "karta_shader.h"
#endif
#include <chrono>
int main(int ac,char**av){ FILE*f=fopen(av[1],"rb"); int h[5]; float e[2]; if(!f||fread(h,4,5,f)!=5||fread(e,4,2,f)!=2) return 2; const int stage=atoi(av[2]),mv=atoi(av[3]); if(const char*w=card_open()){ puts(w); return 3; }
  Part A(h[0],h[1],h[2],mv,h[2]*(mv/h[3]+2)); if(!A.build(stage,h[1],h[3],e[0],h[4],e[1])) return 3;
  for(int c=0;c<h[2];c++){ vector<uint32_t> s(A.SZ),C(A.CS); if(fread(s.data(),4,A.SZ,f)!=(size_t)A.SZ||fread(C.data(),4,A.CS,f)!=(size_t)A.CS) return 2; A.put(c,s,&C); }
  auto t=chrono::steady_clock::now(); const int rounds=ac>4?atoi(av[4]):1; long hits=0,moves=0; for(int r=0;r<rounds;r++){ A.begin(); const int n=A.end(); hits+=n; moves+=A.O[1]; if(rounds==1) for(int i=0;i<n;i++){ auto q=A.hit(i); unsigned x=0; for(int v:q.second) x=x*31+v; printf("hit chain %d pairs %08x\n",q.first,x); } }
  const double s=chrono::duration<double>(chrono::steady_clock::now()-t).count(); fprintf(stderr,"moves %ld hits %ld, %.3e moves per s\n",moves,hits,moves/s);
  for(int c=0;c<h[2]&&rounds==1;c++){ auto s=A.get(c); unsigned x=0; for(int i=0;i<A.OW;i++) x=x*31+s[i]; float g=0; for(int m=0;m<=h[1];m++){ float y; memcpy(&y,&s[A.OW+A.CW+4+m],4); g+=y; } printf("chain %d pairs %08x bad %d multipliers %.1f\n",c,x,(int)s[A.OW+A.CW+1],g); } }
