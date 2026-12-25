// Complete list of line sets of orthodox placements of m=(n+1)/2 queens on an odd board (see plan.md, stage 5, for the lemma).
// args: n [max number of free labels, default 6].  output: "kind:a:b:index" and the four line lists, as ocenka4 reads them.
// Up to symmetry only: kinds 00 and 11 with a>=|b|, kind 10 with b>=0. stderr: statistics; "SKIPPED" if some cover had too many free labels.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
using namespace std; typedef vector<int> V; struct Cov{V D,S;};
static int h,m; static bool sq(long v,long&r){if(v<0)return false;r=lround(sqrt((double)v));return r*r==v;}
static void fillup(int c,long sum,long q,int lo,V&cur,vector<V>&out){ // nondecreasing c-tuples, |x|<=2h, given sum and sum of squares
  int T=2*h; if(c==0){if(!sum&&!q)out.push_back(cur);return;} if(q<0||sum*sum>c*q)return; if(c==1){if(sum*sum==q&&sum>=lo&&labs(sum)<=T){cur.push_back(sum);out.push_back(cur);cur.pop_back();}return;}
  if(c==2){long r;if(!sq(2*q-sum*sum,r)||((sum+r)&1))return;long x=(sum-r)/2,y=(sum+r)/2;if(x<lo||labs(x)>T||labs(y)>T)return;cur.push_back(x);cur.push_back(y);out.push_back(cur);cur.pop_back();cur.pop_back();return;}
  for(int x=lo;x<=T;x++){if((long)x*c>sum)break;if((long)x*x>q)continue;cur.push_back(x);fillup(c-1,sum-x,q-(long)x*x,x,cur,out);cur.pop_back();}}
// all covers of one half: DL, SL labels, square present iff |d|+|s|<=L; ea/eb: is column a / row b a real help
static vector<Cov> covers(const V&DL,const V&SL,int L,bool ea,int a,bool eb,int b){vector<Cov>R;set<int>ts;for(int d:DL)ts.insert(abs(d));ts.insert(1<<20);
  auto make=[&](int td,int ts_,const V&hd,const V&hs){Cov c;for(int d:DL)if(abs(d)<td&&find(hd.begin(),hd.end(),d)==hd.end())c.D.push_back(d);for(int s:SL)if(abs(s)<ts_&&find(hs.begin(),hs.end(),s)==hs.end())c.S.push_back(s);R.push_back(c);};
  for(int t:ts){int td=t;if(t==(1<<20))td=L+1;make(td,max(0,L-t+1),{}, {});}
  auto ex=[&](int d,int s){return (ea&&s-d==2*a)||(eb&&s+d==2*b);};
  if(ea||eb)for(int d0:DL){V cs;for(int s:SL)if(abs(s)+abs(d0)<=L&&ex(d0,s))cs.push_back(s);for(int bits=1;bits<(1<<cs.size());bits++){V hs;int sg=1<<20;for(size_t i=0;i<cs.size();i++)if(bits>>i&1){hs.push_back(cs[i]);sg=min(sg,abs(cs[i]));}
      V hd={d0};for(int d:DL)if(d!=d0&&abs(d)>=abs(d0)&&abs(d)<=L-sg){bool ok=true;for(int s:hs)if(abs(s)+abs(d)<=L&&!ex(d,s))ok=false;if(ok)hd.push_back(d);}
      // several extra holes d may be possible only together with d0; pairs among differences do not interact, so all are kept
      make(L-sg+1,L-abs(d0)+1,hd,hs);}}
  sort(R.begin(),R.end(),[](const Cov&x,const Cov&y){return x.D.size()!=y.D.size()?x.D.size()<y.D.size():x.S.size()!=y.S.size()?x.S.size()<y.S.size():make_pair(x.D,x.S)<make_pair(y.D,y.S);});R.erase(unique(R.begin(),R.end(),[](const Cov&x,const Cov&y){return x.D==y.D&&x.S==y.S;}),R.end());return R;}
int main(int c,char**v){int n=atoi(v[1]),mxf=c>2?atoi(v[2]):6;h=(n-1)/2;m=(n+1)/2;long total=0,skipped=0;map<int,long>byfree;
  auto par=[](int x){return x&1;};
  for(int kind=0;kind<3;kind++){int px=kind==0?0:1,py=kind==1?1:0;V X,Y;for(int x=-h;x<=h;x++){if(par(x)==px)X.push_back(x);if(par(x)==py)Y.push_back(x);} int xa=m-X.size(),xb=m-Y.size();if(xa<0||xb<0||xa>1||xb>1)continue;
    V DL[2],SL[2];int L;if(px==py){int u=par(h)!=px?h:h-1;L=2*u;for(int z=-u;z<=u;z++){DL[par(z)].push_back(2*z);SL[par(z)^(1-px)].push_back(2*z);}}
    else{L=2*h;for(int z=-L;z<=L;z++)if(par(z)){int q=((z%4)+4)%4==1?0:1;DL[q].push_back(z);SL[q].push_back(z);}}
    long sx=0,sy=0,qq=0;for(int x:X){sx+=x;qq+=2L*x*x;}for(int y:Y){sy+=y;qq+=2L*y*y;}
    for(int a=xa?-h:0;a<=(xa?h:0);a++)for(int b=xb?-h:0;b<=(xb?h:0);b++){ if(px==py&&xa&&(a<0||abs(b)>a))continue; if(px!=py&&(xb&&b<0))continue; if(px!=py&&xa&&a<0)continue;
      bool ea=xa&&par(a)!=px,eb=xb&&par(b)!=py; auto C0=covers(DL[0],SL[0],L,ea,a,eb,b),C1=covers(DL[1],SL[1],L,ea,a,eb,b); long Q=qq+(xa?2L*a*a:0)+(xb?2L*b*b:0),SX=sx+(xa?a:0),SY=sy+(xb?b:0); set<pair<V,V>>seen;
      for(auto&p:C0)for(auto&q:C1){int fd=m-(int)p.D.size()-(int)q.D.size(),fs=m-(int)p.S.size()-(int)q.S.size();if(fd<0||fs<0)continue; long ld=SY-SX,ls=SY+SX,R=Q;for(auto*w:{&p.D,&q.D})for(int z:*w){ld-=z;R-=(long)z*z;}for(auto*w:{&p.S,&q.S})for(int z:*w){ls-=z;R-=(long)z*z;}
        if(R<0)continue; byfree[fd+fs]++; if(fd+fs>mxf){skipped++;continue;}
        bool df=fd<=fs;int c1=df?fd:fs,c2=df?fs:fd;long l1=df?ld:ls,l2=df?ls:ld; vector<V>A; // every tuple of the smaller family, then solve the larger one
        if(c1==0){if(!l1)A.push_back({});}else if(c1==1){if(labs(l1)<=2*h)A.push_back({(int)l1});}else{V cur;auto rec=[&](auto&&self,int k,long s,int lo)->void{if(k==1){if(s>=lo&&s<=2*h){cur.push_back(s);A.push_back(cur);cur.pop_back();}return;}for(int x=lo;x<=2*h&&(long)x*k<=s;x++){cur.push_back(x);self(self,k-1,s-x,x);cur.pop_back();}};rec(rec,c1,l1,-2*h);}
        for(auto&t:A){long r=R;for(int z:t)r-=(long)z*z;if(r<0)continue;vector<V>B;V cur;fillup(c2,l2,r,-2*h,cur,B);for(auto&w:B){V D=p.D,S=p.S;D.insert(D.end(),q.D.begin(),q.D.end());S.insert(S.end(),q.S.begin(),q.S.end());auto&e1=df?t:w;auto&e2=df?w:t;D.insert(D.end(),e1.begin(),e1.end());S.insert(S.end(),e2.begin(),e2.end());sort(D.begin(),D.end());sort(S.begin(),S.end());seen.insert({D,S});}}}
      int i=0;for(auto&z:seen){total++;printf("%d%d:%d:%d:%d",px,py,xa?a:9999,xb?b:9999,i++);auto put=[](V w){sort(w.begin(),w.end());map<int,int>M;for(int x:w)M[x]++;printf(" %zu",M.size());for(auto&p:M)printf(" %d %d",p.first,p.second);};V x=X,y=Y;if(xa)x.push_back(a);if(xb)y.push_back(b);put(x);put(y);put(z.first);put(z.second);puts("");}}}
  fprintf(stderr,"n=%d sets %ld; covers by free labels:",n,total);for(auto&p:byfree)fprintf(stderr," %d:%ld",p.first,p.second);if(skipped)fprintf(stderr," SKIPPED %ld",skipped);fprintf(stderr,"\n");}
