// The same search on NVIDIA cards: Part has the interface of karta_shader.h, so karta4.cpp and dostroyka.cpp are compiled unchanged with -DCUDA. The program for the card is in karta_cuda.cu.
#pragma once
#include <cstdint>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>
using namespace std;
const char* card_open();                       // nullptr, or what went wrong
size_t card_memory();                          // bytes of fast (shared) memory one chain may use
int card_max_H(int k);                         // largest H supported for a board with magnitude bound k
int card_opt_mult(int H,int k);                // optimal blocks-per-SM multiplier for Stage 1 (1..4)
struct Part{
  int H,OW,CW,MW,SZ,CS,n,steps,cap; vector<uint32_t> O; struct Dev; Dev*d=nullptr;
  Part(int h,int k,int n_,int st,int hits); ~Part();
  bool build(int stage,int k,int skip,float eta,int pen1,float gclamp);
  void put(int c,const vector<uint32_t>&st,const vector<uint32_t>*C);
  void begin(int n_active=-1,const vector<uint32_t>*active=nullptr);       // starts and returns at once
  int end();                                                               // waits; the number of hits
  pair<int,vector<int>> hit(int i);
  vector<uint32_t> get(int c);                                             // the state of a chain, for tests
};
