// Жёсткая проверка отсева: берём настоящее накрытие (узор линий или расстановку), случайно скрываем часть линий, запускаем prop и требуем:
// (1) не отброшено; (2) всё, что prop вывел (линия занята / свободна), верно в исходном накрытии.
// сборка: g++ -O3 -march=native -std=c++17 src/perebor/skrytie.cpp -o skrytie -lpthread   запуск: skrytie n файл повторов зерно
// файл: вывод bez_chetnosti_b; узоры линий (строки L) получаются при NP=1 NM=1, и проверять их надо с NP=1 NM=1; расстановки (строки N, O) проверяются со всеми отсевами.
#define main glavnaya
#ifndef ISX
#define ISX "bez_chetnosti_b.cpp"
#define NOV
#endif
#include ISX
#undef main
template<class S> int rab(S&sol,int n,const char*file,int R,unsigned zerno){
  using St=typename S::St; using Case=typename S::Case; sol.init_board(n,0); int k=sol.k,m=sol.m; mt19937 g(zerno);
  typedef decltype(sol.AL[0]&sol.AL[0]) M; auto rnd=[&](int a){return (int)(g()%a);}; auto b1=[](int i){return (M)1<<i;};
  auto key=[](const Case&c){return c.nn[0][0]*1000000+c.nn[0][1]*10000+c.nn[1][0]*100+c.nn[1][1];}; map<int,int> est; for(int i=0;i<(int)sol.cs.size();i++)est[key(sol.cs[i])]=i;
  ll uz=0,ne=0,par=0,netsl=0,prob=0,otb=0,neverno=0,vyvod=0,polnyh=0; ifstream in(file); string line;
  while(getline(in,line)){ if(line.empty())continue; M o[4]={0,0,0,0}; vector<Case> C; istringstream is(line); string t; is>>t;
    bool rast=t!="L"; int q[2][2]={{0,0},{0,0}};
    if(!rast){ for(int f=0;f<4;f++){ is>>t; if((int)t.size()!=sol.NL[f]){ fprintf(stderr,"длина\n"); return 2; } int z=0; for(char c:t)z+=c=='#'; int mode=rnd(3); for(int i=0;i<sol.NL[f];i++){ if(t[i]=='#')o[f]|=b1(i); else if(t[i]=='?'&&mode&&z<m&&rnd(mode==1?6:2)==0){o[f]|=b1(i);z++;} } } }
    else { auto p=line.find('|'); istringstream i2(line.substr(p+1)); int cnt=0; while(i2>>t){ auto z=t.find(','); int x=stoi(t.substr(0,z))+2*k,y=stoi(t.substr(z+1))+2*k; o[0]|=b1(x);o[1]|=b1(y);o[2]|=b1(x-y+n-1);o[3]|=b1(x+y);q[x&1][y&1]++;cnt++; } if(cnt!=m){fprintf(stderr,"число ферзей\n");return 2;} }
    for(int y=0;y<n;y++)for(int x=0;x<n;x++)if(!((o[0]>>x&1)||(o[1]>>y&1)||(o[2]>>(x-y+n-1)&1)||(o[3]>>(x+y)&1))){ ne++; goto dal; }
    for(int tr=0;tr<2;tr++){ // и транспонированный, чтобы B>=C
      M w[4]={o[0],o[1],o[2],o[3]}; if(tr){ w[0]=o[1];w[1]=o[0];w[2]=0; for(int i=0;i<sol.NL[2];i++)if(o[2]>>i&1)w[2]|=b1(sol.NL[2]-1-i); }
      int oc[4][2]; for(int f=0;f<4;f++)for(int p=0;p<2;p++)oc[f][p]=pc_m((typename std::remove_reference<decltype(sol.AL[0])>::type)(w[f]&sol.ALP[f][p]));
      uz++; vector<int> sp;
      for(int A=0;A<=m;A++)for(int B=0;A+B<=m;B++)for(int c1=0;A+B+c1<=m;c1++){ int D=m-A-B-c1; if(B<c1)continue; if(rast&&!(tr?(A==q[0][0]&&B==q[1][0]&&c1==q[0][1]&&D==q[1][1]):(A==q[0][0]&&B==q[0][1]&&c1==q[1][0]&&D==q[1][1])))continue;
        int cc[4][2]={{A+B,c1+D},{A+c1,B+D},{A+D,B+c1},{A+D,B+c1}}; bool ok=true; for(int f=0;f<4;f++)for(int p=0;p<2;p++)ok&=oc[f][p]<=cc[f][p]; if(!ok)continue;
        // узор только линий: занятая чётность требует, чтобы в ней вообще были ферзи; при 0 занятых и cc>0 повторы не на что положить
        for(int f=0;f<4;f++)for(int p=0;p<2;p++)if(cc[f][p]>0&&oc[f][p]==0)ok=false; if(!ok)continue;
        auto it=est.find(A*1000000+B*10000+c1*100+D); if(it==est.end()){ netsl++; if(netsl<=3)fprintf(stderr,"НЕТ СЛУЧАЯ %d %d %d %d: %s\n",A,B,c1,D,line.c_str()); continue; } sp.push_back(it->second); }
      for(int ci:sp){ par++; const Case&c=sol.cs[ci]; for(int r=-1;r<R;r++){ St s; memset(&s,0,sizeof s);
          for(int f=0;f<4;f++)for(int p=0;p<2;p++){ int skr=r<0?0:(int[]){2,5,8,10}[rnd(4)]; int gl=r<0?0:(rnd(10)<8?rnd(3)+1:0); // gl: столько свободных с каждого края известны, и всё снаружи от них
              int N=sol.NL[f]; vector<int> li; for(int i=p;i<N;i+=2)li.push_back(i); set<int> zn; if(f<2&&gl){ int z=0; for(int i:li){ zn.insert(i); if(!(w[f]>>i&1)&&++z==gl)break; } z=0; for(int j=li.size()-1;j>=0;j--){ int i=li[j]; zn.insert(i); if(!(w[f]>>i&1)&&++z==gl)break; } }
              for(int i:li)if(zn.count(i)||rnd(10)>=skr){ if(w[f]>>i&1)s.o[f]|=b1(i); else s.f[f]|=b1(i); } }
          St t=s; prob++; if(r<0)polnyh++; bool res=sol.prop(t,c); bool bad=false; if(!res){ otb++; bad=true; } else for(int f=0;f<4;f++){ M wf=w[f],fr=sol.AL[f]&~wf; if((t.o[f]&~wf)||(t.f[f]&~fr)){ bad=true; } if((t.o[f]^s.o[f])||(t.f[f]^s.f[f]))vyvod++; } if(res&&bad)neverno++;
          if(bad&&otb+neverno<=3)fprintf(stderr,"ЛОЖНО (%s, r=%d, случай %d %d %d %d, tr=%d): %s\n",res?"вывод":"отброшено",r,c.nn[0][0],c.nn[0][1],c.nn[1][0],c.nn[1][1],tr,line.c_str()); } } }
    dal:; }
  printf("n=%d накрытий(с транспон.)=%lld ненакрывающих=%lld пар(накрытие,случай)=%lld нет_случая=%lld проб=%lld выводов=%lld ЛОЖНО отброшено=%lld ЛОЖНЫЙ вывод=%lld\n",n,uz,ne,par,netsl,prob,vyvod,otb,neverno); return otb+neverno+netsl>0; }
int main(int a,char**v){ int n=atoi(v[1]);
#define G(X) F_##X=env_int(#X,F_##X);
  G(INT0)G(ZSL)G(PEEL)G(IPEEL)G(QPROP)G(INT12)G(PAR2)G(SYM)G(SYM2)G(ORD)G(EX)G(KR)G(NP)G(NM)
#ifdef NOV
  G(HYBRID)G(FAST_PROP)G(SPAN)G(SPAN2)G(MOD4)G(QPROP2)G(INT_EXT)G(ORD2)G(PEEL_EX)
  if(2*n-1<=63){ static Solver<u64,u64> s; return rab(s,n,v[2],atoi(v[3]),atoi(v[4])); } else if(F_HYBRID){ static Solver<u64,u128> s; return rab(s,n,v[2],atoi(v[3]),atoi(v[4])); } else { static Solver<u128,u128> s; return rab(s,n,v[2],atoi(v[3]),atoi(v[4])); }
#else
  static Solver<u64> s; return rab(s,n,v[2],atoi(v[3]),atoi(v[4]));
#endif
}
