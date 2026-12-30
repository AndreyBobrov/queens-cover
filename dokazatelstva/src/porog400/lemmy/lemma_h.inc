void test1(const Cf&c){ int k=c.k; auto&A=c.A;auto&B=c.B; int a1=A[0],a2=A.back(),nB=B.size(),b2=B.back();
 auto S=[&](int s)->int{return s+O>=0&&s+O<(int)c.S.size()?c.S[s+O]:0;}; auto D=[&](int s)->int{return s+O>=0&&s+O<(int)c.D.size()?c.D[s+O]:0;}; auto iA=[&](int s)->int{return s+O>=0&&s+O<(int)c.a.size()?c.a[s+O]:0;}; auto iB=[&](int s)->int{return s+O>=0&&s+O<(int)c.b.size()?c.b[s+O]:0;};
 int g=cnt(c.S)+cnt(c.D)+2-(int)A.size()-nB; int top=0; for(int x=a1;x<=a2;x++)top+=S(x+b2)+D(b2-x)-iA(x);
 for(int p=0;p<min(8,nB-3);p++){ int fp=B[p]; int lam=0; for(int x=a1;x<=a2;x++)lam+=S(x+fp)+D(fp-x)-iA(x);
  for(int q=p+1;q<min(p+14,nB-1);q++){ int fq=B[q],d=fq-fp; if(d>k/2)continue; double N0=2.0*k/d; auto G=[&](int x){return S(x+fq)-D(fp-x);};
   int LR=0; for(int y=fp+1;y<fq;y++)LR+=S(a1+y)+D(y-a1)+S(a2+y)+D(y-a2)-2*iB(y);
   int E=0,mxA=0; double totc=0; int z1=0,z2=0;
   for(int i=0;i<d;i++){ vector<int>X; for(int x=a1+i;x<=a2;x+=d)X.push_back(x); if(X.empty())continue; int m=X.size(),nA=0,la=0; vector<int>v(m+1); v[0]=G(X[0]-d); for(int j=0;j<m;j++){v[j+1]=G(X[j]);nA+=iA(X[j]);la+=S(X[j]+fp)+D(fp-X[j])-iA(X[j]);} mxA=max(mxA,nA); E+=(v[0]!=0)+(v[m]!=0);
    auto mid=[&](int x){return x>a1+k&&x<a2-k;}; int c1=0,c2=0; for(int j=0;j<m;j++)if(mid(X[j])){c1+=v[j+1]!=0;c2+=v[j]!=0;} z1+=c1;z2+=c2;
    int ends=(v[0]!=0)+(v[m]!=0), inter=0,endr=0; for(int j=0;j<=m;){int e=j;while(e<m&&v[e+1]==v[j])e++; if(v[j]){ if(j==0||e==m){ endr++; int cc=0,cc2=0; for(int t=j;t<=e;t++){ if(t>0&&mid(X[t-1]))cc++; if(t<m&&mid(X[t]))cc2++; } chk("край: кусок у края класса",max(cc,cc2),max(0.0,nA+la+1-(N0/2-1)),c); chk("X край: без +1 и без потерь",max(cc,cc2),max(0.0,nA-(N0/2-1)),c); chk("X край: без потерь",max(cc,cc2),max(0.0,nA+1-(N0/2-1)),c); } else inter++; } j=e+1;}
    chk("внутренних кусков <= потерь класса",inter,la,c); double w=N0/2+(nA-N0)+2; if(w<0)w=0; double w2=min(w,N0+1);
    chk("класс: итог",max(c1,c2),ends*w+la*(N0+1),c); chk("X класс: потеря стоит половину",max(c1,c2),ends*w+la*(N0/2+1),c); chk("X класс: без потерь",max(c1,c2),ends*w,c); }
   chk("концы <= 2(q-p)+потери боков",E,2*(q-p)+LR,c); chk("X концы <= 2(q-p)+потери боков-1",E,2*(q-p)+LR-1,c);
   chk("бока+низ+верх <= 2(g+p)",LR+lam+(p==0?top:top),2*(g+p),c);
   double wA=N0/2+max(0.0,mxA-N0)+2; chk("II_H: Z",max(z1,z2),max(0,2*(g+q)-lam-top)*wA+lam*(N0+1),c); chk("X II_H без потерь строки",max(z1,z2),max(0,2*(q-p)+LR)*wA,c);
   chk("II старая",max(z1,z2),2*(g+q)*(N0+1),c); if(lam==0&&max(z1,z2)>0) chk("II_H при нуле потерь на строке p",max(z1,z2),max(0,2*(g+q)-lam-top)*wA,c);
  } } }
