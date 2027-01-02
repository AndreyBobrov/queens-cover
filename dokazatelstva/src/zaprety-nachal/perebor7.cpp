// Полный перебор крайних строк по определению, без автомата: q(z) при -b <= z <= W, r(z) при 0 <= z <= W+b, e(x) при 0..W.
// Годная строка: e(0)=e(W)=1; q(x-y)+r(x+y) >= e(x) при y = 0,a,b; потери по определению l <= lm, l+бока <= sm.
// Каждая годная строка ведётся через автомат: все узлы должны быть живыми, накопленные потери те же.
// q(z) при z<0 и r(z) при z>W входят только в боковые потери и накрытие. W >= b+1.
#include "avt7.h"
int a,b,lm,sm,W; Avt A; vector<int> q,r,e; long long vs=0,bed=0,bedp=0; long long lim;
int Lq(int z){return q[z+b];}
void proverka(){
  // всё заново по определению
  int l=0,s=0; for(int x=0;x<=W;x++){ for(int y:{0,a,b}) if(Lq(x-y)+r[x+y]<e[x])return; l+=Lq(x)+r[x]-e[x]; }
  for(int y=1;y<=b;y++){int f=(y==a||y==b); int v1=Lq(-y)+r[y]-f,v2=Lq(W-y)+r[W+y]-f; if(v1<0||v2<0)return; s+=v1+v2;}
  if(l>lm||l+s>sm)return; vs++;
  // путь
  u32 Q=0;for(int y=1;y<=b;y++)Q|=Lq(-y)<<(y-1); u64 k=(u64)Q|((u64)(Lq(-a)|Lq(-b)<<1)<<(2*b));
  auto it=A.idst.find({0,k}); if(it==A.idst.end()){bed++;return;} int u=it->second; int ll=0,ss=0; for(int y=1;y<b;y++)if(y!=a)ss+=Lq(-y);
  for(int x=0;x<W;x++){ if(!(A.fw[u]>>A.kod[ll][ss]&1)){bedp++;return;} bool ok=false; for(auto&d:A.g[u])if(d.q==Lq(x)&&d.r==r[x]&&d.e==e[x]){ll+=d.cl;ss+=d.cs;u=d.to;ok=true;break;} if(!ok){bed++;return;} if(ll>lm||ll+ss>sm){bedp++;return;}}
  bool ok=false; for(auto&d:A.kon[u])if(d.q==Lq(W)&&d.r==r[W]){ok=true;ll+=d.cl;ss+=d.cs;} if(!ok){bed++;return;} if(ll!=l||ss>s||ll+ss>sm)bedp++; // ss < s, когда r(W+y) занято без нужды
}
// порядок выбора: сначала q(-b..-1), потом по столбцам q,r,e, потом r(W+1..W+b); отсечение только по уже сложившимся потерям
void hvost(int z,int p){ if(vs>=lim)return; if(z>W+b){proverka();return;} int y=z-W; for(int v=0;v<2;v++){r[z]=v;int f=(y==a||y==b);int t=Lq(W-y)+v-f;if(t<0||p+t>sm)continue;hvost(z+1,p+t);} r[z]=0;}
void kol(int x,int l,int p){ if(vs>=lim)return; if(x>W){hvost(W+1,p);return;}
  for(int i=0;i<8;i++){int Q=i&1,R=i>>1&1,E=i>>2; if((x==0||x==W)&&!E)continue; int t=Q+R-E; if(t<0||l+t>lm)continue; int s=0; if(x>=1&&x<=b){int f=(x==a||x==b);s=Lq(-x)+R-f;if(s<0)continue;} if(p+t+s>sm)continue;
    // накрытие столбцов левее, чья сумма приходится на x
    bool ok=true; for(int y:{a,b})if(x-y>=0&&e[x-y]&&!Lq(x-2*y)&&!R)ok=false; if(!ok)continue;
    q[x+b]=Q;r[x]=R;e[x]=E;kol(x+1,l+t,p+t+s);}}
int main(int c,char**v){ lm=atoi(v[1]);sm=atoi(v[2]);sscanf(v[3],"%d,%d",&a,&b);W=atoi(v[4]);lim=c>5?atoll(v[5]):1e18; if(c>6)A.porcha=atoi(v[6]);
  A.postroit(a,b,lm,sm); q.assign(W+2*b+5,0);r.assign(W+2*b+5,0);e.assign(W+b+5,0);
  for(int Q=0;Q<(1<<b)&&vs<lim;Q++){ for(int y=1;y<=b;y++)q[b-y]=Q>>(y-1)&1; kol(0,0,0);} 
  printf("{0,%d,%d} (%d,%d) W=%d: годных строк %lld%s, пропало в автомате %lld, не сошлись потери %lld\n",a,b,lm,sm,W,vs,vs>=lim?" (остановлено)":"",bed,bedp);}
