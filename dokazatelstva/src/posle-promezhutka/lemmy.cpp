// К posle-promezhutka.md: леммы 10-14 и счёт теоремы 12а на наборах линий и на испорченных из них накрытиях (написал второй рецензент).
// Запуск: ./lemmy зерно секунды vy файлы; vy = 0: сами наборы, все 8 поворотов; vy > 0: убирать до vy случайных линий. POR=1 ./lemmy ... уменьшает каждую границу на 1, тогда нарушения обязаны найтись.
#include <bits/stdc++.h>
using namespace std; mt19937 g; typedef vector<char> VC;
struct N4{int n;VC E,F,U,V;}; // U[x+y], V[y-x+n-1]
map<string,array<long long,3>> st; // случаев, равенств, нарушений
int POR=0;
void chk(const char*s,double l,double r){ auto&z=st[s]; z[0]++; if(l>r-POR+1e-9){ if(!z[2])printf("NARUSHENIE %s %g > %g\n",s,l,r); z[2]++;} else if(l>r-1+1e-9)z[1]++; }
int cnt(const VC&a){int s=0;for(char c:a)s+=c;return s;}
void test(const N4&q,int k,bool celyj){ int n=q.n; int nE=cnt(q.E),nF=cnt(q.F),nU=cnt(q.U),nV=cnt(q.V); if(nE<4||nF<4)return; int a=0,b=n-1,c=0,t=n-1; while(!q.E[a])a++;while(!q.E[b])b--;while(!q.F[c])c++;while(!q.F[t])t--; int W=b-a,H=t-c,G=nU+nV+2-nE-nF;
  auto E=[&](int x){x+=a;return x>=0&&x<n?(int)q.E[x]:0;}; auto F=[&](int y){y+=c;return y>=0&&y<n?(int)q.F[y]:0;}; auto P=[&](int s){s+=a+c;return s>=0&&s<2*n-1?(int)q.U[s]:0;}; auto Q=[&](int w){w+=c-a+n-1;return w>=0&&w<2*n-1?(int)q.V[w]:0;};
  auto LR=[&](int y){int s=0;for(int x=0;x<=W;x++)s+=P(x+y)+Q(y-x)-E(x);return s;}; auto LC=[&](int y0){int s=0;for(int y=y0;y<=H;y++)s+=P(y)+Q(y)-F(y);return s;};
  int R0=LR(0),C0=LC(0); int i=-1,D=0; for(int y=0;y<=H;y++){ if(!F(y))continue; i++; if(i>7)break; int mu=0;for(int s=-a-c;s<y;s++)mu+=P(s); int Hf=H-y,Ff=nF-i; double is=i-mu; int ly=LR(y);
    chk("12a poteri",ly+LC(y),2*(G+is)); double B=(W<=Hf)?(nU-mu+G+is+1)/2.0:(nU-mu+nE-Ff)/2.0+G+is; int mest=0;for(int x=0;x<=W;x++)mest+=Q(y-x); chk("12a raznosti",nE-B,mest);
    int pol=0;for(int w=1;w<=y;w++)pol+=Q(w); chk("polozh mesta i*+2g",pol,max(0.0,is)+2*G); chk("polozh mesta i+2g",pol,i+2*G);
    int z=0;for(int s=y;s<=y+W;s++)z+=P(s)&&!E(s-y); chk("lemma 13",z,2*G+2*D); chk("i*<=D",is,D); // D строк ниже y под разностями
    for(int d=1;y+2*d<=H&&d<9;d++){ if(!F(y+d)||!F(y+2*d))continue; int m0=0;for(int u=1;u<d;u++)m0+=F(y+u); int mu2=mu;for(int s=y;s<y+d;s++)mu2+=P(s); int l2=ly+LR(y+d); chk("12a l*",l2,2*(G+is)+2*(G+i+1+m0-mu2)); }
    for(int zz=-1;zz<=W;zz++){ } D+=Q(y); }
  for(int z=-1;z<=W;z++)if(!Q(-z)){int s=0;for(int y=1;y<=min(H,W-z);y++)s+=F(y)&&Q(-z-y)&&!P(z+2*y);chk("lemma 11",s,R0); int N=0;while(z+N+1<=W&&Q(-z-N-1))N++; s=0;for(int y=1;2*y<=N;y++)s+=F(y); chk("11 ryad",s,R0);}
  int mn=min(W,H),gr=0; vector<char> ch(mn+1); for(int s=0;s<=mn;s++)if(P(s)){ch[s]=E(s)&&F(s)&&!Q(s)&&!Q(-s);gr+=!ch[s];} chk("12 gryaznye",gr,2*G);
  for(int p=1;p<=mn;p++)if(ch[p])for(int r=0;r<p;r++)if(ch[r]){ bool A=P(p+r),B2=Q(p-r)&&Q(r-p); chk("12 para",1-(A||B2),0); if(A&&p+r<=mn&&ch[p+r]&&r>0)chk("12 cep 1",1-P(p+2*r),0); int u=p-r; if((E(u)||F(u)))chk("12 cep 2",1-P(p+u),0); }
  auto ls=[&](int y,int x){return P(x+y)+Q(y-x)-E(x);}; { vector<int> fr; for(int y=0;y<=H&&fr.size()<9;y++)if(F(y))fr.push_back(y); for(size_t i1=0;i1<fr.size();i1++)for(size_t i2=i1+1;i2<fr.size();i2++){ int y=fr[i1],z=fr[i2],u=z-y; bool D2=Q(y)&&!P(z), S2=!Q(y)&&P(z); if(!D2&&!S2)continue; int n0=0; for(int x=u;x<=W;x+=u){ if(ls(D2?z:y,x)>0)break; n0++; chk(D2?"lemma 14 raznosti":"lemma 14 summy",1-E(x),0); chk("lemma 14 vid",D2?1-(Q(y-x)&&!P(x+z)):1-(!Q(y-x)&&P(x+z)),0); } } }
  for(int y=1;y<=min(H,8);y++)if(F(y)){int f0=0;for(int x=-y;x<0;x++)f0+=Q(-x);for(int x=0;x<y;x++)f0-=P(x); int lc=0,ly=0; for(int v=0;v<=W;v++){ int f=0;for(int x=v-y;x<v;x++)f+=Q(-x);for(int x=v;x<v+y;x++)f-=P(x); chk("lemma 10",abs(f-f0-lc+ly),0); lc+=P(v)+Q(-v)-E(v);ly+=P(v+y)+Q(y-v)-E(v);} } }
N4 pov(const N4&q,int w){ N4 r=q;int n=q.n; if(w&1){reverse(r.F.begin(),r.F.end()); // y->n-1-y: сумма n-1-(y-x)... 
     for(int s=0;s<2*n-1;s++){ r.U[s]=q.V[2*n-2-s]; r.V[s]=q.U[2*n-2-s]; } } N4 z=r; if(w&2){ reverse(z.E.begin(),z.E.end()); for(int s=0;s<2*n-1;s++){ z.U[s]=r.V[s]; z.V[s]=r.U[s]; } } r=z; if(w&4){ swap(z.E,z.F); reverse(z.V.begin(),z.V.end()); } return z;}
bool nakr(const N4&q){for(int x=0;x<q.n;x++)if(q.E[x])for(int y=0;y<q.n;y++)if(q.F[y]&&!q.U[x+y]&&!q.V[y-x+q.n-1])return false;return true;}
int main(int c,char**v){ g.seed(atoi(v[1]));double sek=atof(v[2]);int vy=atoi(v[3]); if(getenv("POR"))POR=atoi(getenv("POR")); vector<N4> sp; for(int i=4;i<c;i++){ ifstream f(v[i]);string l,a[6];while(getline(f,l)){stringstream s(l);for(auto&z:a)z="";for(auto&z:a)s>>z;int n=a[1].size();N4 q;q.n=n; q.E.resize(n);q.F.resize(n);q.U.resize(2*n-1);q.V.resize(2*n-1);for(int j=0;j<n;j++){q.E[j]=a[1][j]=='.';q.F[j]=a[2][j]=='.';}for(int j=0;j<2*n-1;j++){q.V[j]=a[3][j]=='#';q.U[j]=a[4][j]=='#';} if(nakr(q))sp.push_back(q);}}
 printf("nakrytij %zu\n",sp.size()); auto t0=clock();long it=0; for(auto&q:sp)for(int w=0;w<8;w++){ if(vy)break; N4 z=pov(q,w); if(!it&&!nakr(z))puts("plokhoj povorot"); int n=z.n,k=(n-1)/4; bool ce=cnt(z.E)>=2*k&&cnt(z.F)>=2*k&&cnt(z.U)<=2*k+1&&cnt(z.V)<=2*k+1; test(z,k,ce);it++; if((clock()-t0)/double(CLOCKS_PER_SEC)>sek)break;}
 while(vy&&(clock()-t0)/double(CLOCKS_PER_SEC)<sek){ N4 z=pov(sp[g()%sp.size()],g()%8); if(it<50&&!nakr(z))puts("plokhoj povorot"); int m=g()%vy+1; for(int j=0;j<m;j++){ (g()%2?z.E:z.F)[g()%z.n]=0;} if(g()%3==0){int s=g()%5;int p=g()%3;for(int x=0;x<z.n;x++)if(x%5==s&&p)z.E[x]=0;} // убрать лишние диагонали
   if(g()%2){ VC nu(z.U.size(),0),nv(z.V.size(),0); for(int x=0;x<z.n;x++)if(z.E[x])for(int y=0;y<z.n;y++)if(z.F[y]){if(z.U[x+y]&&!z.V[y-x+z.n-1])nu[x+y]=1;if(!z.U[x+y]&&z.V[y-x+z.n-1])nv[y-x+z.n-1]=1;} for(size_t s=0;s<nu.size();s++){ if(!nu[s]&&z.U[s]){ VC o=z.U; z.U[s]=0; if(!nakr(z))z.U[s]=1; } } for(size_t s=0;s<nv.size();s++) if(!nv[s]&&z.V[s]){z.V[s]=0;if(!nakr(z))z.V[s]=1;} }
   test(z,(z.n-1)/4,false);it++; }
 printf("naborov %ld\n",it); for(auto&r:st)printf("%-14s sluchaev %lld ravenstv %lld narushenij %lld\n",r.first.c_str(),r.second[0],r.second[1],r.second[2]); }
