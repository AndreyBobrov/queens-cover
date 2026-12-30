// Противник: ищет последовательность отступов строк R = {0 = r_0 < r_1 < ...}, для которой наименьшая из оценок m_A (тройки 0<b<c, лемма 20 от баз p, запрет леммы G) как можно больше.
// Теорема требует: наименьшее <= B_L при k = 500000. Сертификат не читает. запуск: ./prot зерно L секунд
#include <bits/stdc++.h>
using namespace std; typedef double D; const D k=500000,n0=4*k+1,lim=.002*n0; int PMAX=40;
D psi(D d,D p){ return d*d<k-1? 11.79*d+5.9*p+19 : 20.39*d+5.9*p+19; }
D II(int q,D d){ return 2.*(4+q)*(2*k/d+1); }
D Z(D R,int p,int q,D d){ D v=II(q,d); if(d<=lim) v=min(v,R*(2*k/d+1)+2*psi(d,p)+d); return v; }
struct Itog{D v; string kak;};
bool zapret(const vector<int>&r){ int N=r.size(); for(int p=0;p<=PMAX&&p<N-20;p++){ int dp=p?17+4*p:16; for(int m=p+dp+2;m<N;m++){ D G=r[m]-r[p],pr=r[m-1]-r[p]; if(G<=2*pr) continue; for(int t=dp+1;t<m-p;t++){ D d=r[p+t]-r[p]; if(d>lim) break; D h=max(pr,2*d),q=d*psi(d,p)/(t-dp); if(G>2*h+d&&h+d+q+2<=k&&G<k-h-d-q-1) return true; } } } return false; }
Itog oc(const vector<int>&r,int L,D stop){ int N=r.size(); Itog o{1e18,""}; 
 for(int p=0;p<=PMAX&&p<N;p++){ D R=p?8+2*p:L; if(R*3>1.2*k) break; static vector<char> est; est.assign(4002,0); vector<int> d; for(int i=p+1;i<N&&r[i]-r[p]<=1500;i++){ d.push_back(r[i]-r[p]); est[r[i]-r[p]]=1; }
  for(size_t i=0;i<d.size();i++){ if(2*d[i]<=1500&&est[2*d[i]]){ D v=R*(2*k/d[i]+1)+2*psi(d[i],p)+2*psi(2*d[i],p)+2*d[i]; if(v<o.v) o={v,"AP p="+to_string(p)+" d="+to_string(d[i])}; }
   if(R*2*k/d[i]>o.v) continue; for(size_t j=i+1;j<d.size()&&d[i]+d[j]<=1500;j++) if(est[d[i]+d[j]]){ D c=d[i]+d[j],v=R*(2*k/d[i]+4*k/d[j]+2*k/c+4)+2*(psi(d[i],p)+psi(d[j],p)+psi(c,p))+2*c; if(v<o.v) o={v,"сумма p="+to_string(p)+" "+to_string(d[i])+"+"+to_string(d[j])}; } if(o.v<stop) return o; } }
 vector<D> z0(N); for(int i=1;i<N;i++) z0[i]=Z(L,0,i,r[i]);
 for(int b=1;b<N;b++){ if(L+z0[b]>=o.v) continue; for(int c=b+1;c<N;c++){ D v=L+z0[b]+z0[c]; if(v>=o.v) continue; v+=Z(8+2*b,b,c,r[c]-r[b]); if(v<o.v) o={v,"тройка b="+to_string(b)+" c="+to_string(c)}; } if(o.v<stop) return o; }
 return o; }
struct Blok{int gap,cnt,step,vid;}; mt19937 rn;
vector<int> stroj(const vector<Blok>&B){ vector<int> r{0}; for(auto&b:B){ int s=r.back()+b.gap; for(int i=0;i<b.cnt;i++){ int x=s+i*b.step; if(b.vid==1) x=s+i/2*(2*b.step+1)+(i&1)*b.step; if(b.vid==2) x=s+(int)(i*b.step*1.0+ (i*7919%5)*(b.step>2)); if(x>r.back()) r.push_back(x); if(r.size()>1700) return r; } } while(r.size()<1700&&r.back()<2000000) r.push_back(r.back()+1); return r; }
int main(int c,char**a){ rn.seed(atoi(a[1])); int L=atoi(a[2]); D sek=atof(a[3]); D BL[5]={175285.8,217368.5,249405.4,276843.6,308717.9}; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
 auto lg=[&](D x,D y){ return (int)floor(exp(log(x)+(log(y)-log(x))*(rn()%10000)/1e4)); }; auto sl=[&]{ Blok b; b.gap=lg(1,rn()%3?300:20000); b.cnt=lg(1,rn()%3?80:900); b.step=rn()%2?1:lg(1,60); b.vid=rn()%3; return b; };
 D best=0; vector<Blok> bb; string bk; long ev=0,zp=0; while(el()<sek){ vector<Blok> cur; int m=1+rn()%4; for(int i=0;i<m;i++) cur.push_back(sl()); D cv=-1; int st=0;
  while(st<400&&el()<sek){ auto x=cur; if(cv>=0){ int w=rn()%7; int i=rn()%x.size(); if(w==0) x[i]=sl(); else if(w==1&&x.size()<7) x.insert(x.begin()+i,sl()); else if(w==2&&x.size()>1) x.erase(x.begin()+i); else if(w==3) x[i].gap=max(1,(int)(x[i].gap*(.7+.6*(rn()%1000)/1e3))); else if(w==4) x[i].cnt=max(1,(int)(x[i].cnt*(.7+.6*(rn()%1000)/1e3))+(int)(rn()%3)-1); else if(w==5) x[i].step=max(1,x[i].step+(int)(rn()%5)-2); else {x[i].gap=max(1,x[i].gap+(int)(rn()%9)-4);} }
   auto r=stroj(x); ev++; if(zapret(r)){zp++; st++; continue;} Itog o=oc(r,L,cv); if(o.v>cv){ cv=o.v; cur=x; st=0; if(cv>best){best=cv;bb=x;bk=o.kak;} } else st++; } }
 printf("L=%d зерно %s: проб %ld, запрещено леммой G %ld, худшее %.4f k при обещанных %.4f k %s | %s | блоки:",L,a[1],ev,zp,best/k,BL[L]/k,best>BL[L]+1?"НАРУШЕНИЕ":"ok",bk.c_str()); for(auto&b:bb) printf(" (промежуток %d, строк %d, шаг %d, вид %d)",b.gap,b.cnt,b.step,b.vid); puts(""); }
