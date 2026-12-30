// свои проверки для лемм 14', 5(+1/2), 16', 17', G, 20. PORCHA: нарочно испорченные утверждения (имена на "X")
static int fdiv(int a,int b){return a>=0?a/b:-((-a+b-1)/b);}
void test1(const Cf&c){
 int k=c.k; auto&A=c.A;auto&B=c.B; int a1=A[0],a2=A.back(),b1=B[0],b2=B.back(),W=a2-a1,H=b2-b1,nB=B.size(); int nS=cnt(c.S),nD=cnt(c.D),g=nS+nD+2-(int)A.size()-nB;
 auto S=[&](int s)->int{return s+O>=0&&s+O<(int)c.S.size()?c.S[s+O]:0;}; auto D=[&](int s)->int{return s+O>=0&&s+O<(int)c.D.size()?c.D[s+O]:0;}; auto iA=[&](int s)->int{return s+O>=0&&s+O<(int)c.a.size()?c.a[s+O]:0;}; auto iB=[&](int s)->int{return s+O>=0&&s+O<(int)c.b.size()?c.b[s+O]:0;};
 int mA=0;for(int x=a1+k+1;x<a2-k;x++)mA+=iA(x);
 int Lb=0;for(int x=a1;x<=a2;x++)Lb+=S(x+b1)+D(b1-x)-iA(x);
 // лемма 14' с окном t: t/2 > 3h+2L
 {int T=-1;while(T<120&&T+1<W&&T+1<H&&D(b1-a1-(T+1))&&D(b1-a1+(T+1))&&S(a2+b1+T+1)&&S(a2+b1-(T+1)))T++;
  if(T>=2) for(int t=2;t<=T;t++){int h=0;for(int i=0;i<=t;i++)h+=!iB(b1+i); chk("13: L+2h<=2g",Lb+2*h,2*g,c); if(t/2>3*h+2*Lb)for(size_t j=0;j+1<A.size();j++)if(A[j+1]-A[j]-1>=t){int v=A[j]-a1,e=0;for(int p=0;p<v;p++)e+=!D(b1-a1-p); chk("14': исключений<=h+L",e,h+Lb,c); if(h+Lb>0)chk("X14': исключений<=h+L-1",e,h+Lb-1,c); chk("14': v<=k+5+h+L",v,k+5+h+Lb,c); if(j>0&&v>t)chk("14': (v>окна) исключений<=h+L",e,h+Lb,c);} } }
 int P=min(6,nB-3);
 for(int p=0;p<P;p++){ int fp=B[p]; int nF=nB-p,gp=g+p; int V=0;for(int d=-4*k;d<=fp-a1;d++)V+=D(d); double bs=(nD+max(0,(int)A.size()-nF))/2.0+gp; chk("5: +1/2",V,bs+.5,c); chk("X5: +0",V,bs,c);
  vector<char> r(W+1,0); int Lbot=0; for(int u=0;u<=W;u++){int z=S(a1+u+fp)+D(fp-a1-u)-iA(a1+u); r[u]=z; Lbot+=z;} 
  auto ap=[&](int u){return S(a1+fp+u);}; auto bp=[&](int u){return D(fp-a1-u);};
  // --- перелив по каждому delta
  vector<int>R;for(int j=p;j<nB;j++)R.push_back(B[j]-fp); int nR=R.size(); vector<char>inR(4*k+5,0);for(int x:R)inR[x]=1; vector<int> cl_nb(4*k+5,-1),cl_m(4*k+5,-1),cl_p(4*k+5,-1); vector<vector<char>> badv(4*k+5);
  auto ov=[&](int d){ if(cl_nb[d]>=0)return; vector<char>bad(d,0);for(int u=0;u<=W;u++)if(r[u])bad[u%d]=1; int nb=0;for(char z:bad)nb+=z; int om=0,op=0;for(int u=0;u<=W;u++)if(!bad[u%d]){ if(u>k&&S(a1+u+fp+d)-D(fp-a1-u)==-1)om++; if(u<W-k&&S(a1+u+fp)-D(fp-a1-u+d)==1)op++; } cl_nb[d]=nb;cl_m[d]=om;cl_p[d]=op;badv[d]=bad; };
  for(int q=1;q<min(nR-1,7);q++){int de=R[q]; if(de>=k)continue; ov(de); double N0=2.0*k/de; 
   // лемма 16'
   auto md=[&](int x){return ((x%de)+de)%de;};
   vector<int>cA(de,0),cB(de,0),cBp(de,0),cS(de,0),cD(de,0),mnA(de,1e9),mnB(de,1e9); for(int x:A){cA[md(x)]++;mnA[md(x)]=min(mnA[md(x)],x);} for(int y:B){cB[md(y)]++;if(y>=fp){cBp[md(y)]++;mnB[md(y)]=min(mnB[md(y)],y);}} for(int s=-4*k;s<=4*k;s++){if(S(s))cS[md(s)]++;if(D(s))cD[md(s)]++;}
   int eA=0,eB=0;for(int i=0;i<de;i++){eA+=!cA[i];eB+=!cB[i];} int mg=1e9; long G=0,GPQ=0; for(int i=0;i<de;i++)for(int j=0;j<de;j++){int z=cS[md(i+j)]+cD[md(j-i)]+2-cA[i]-cB[j]; mg=min(mg,z);G+=z;if(cA[i]&&cB[j])GPQ+=z;}
   if(p==0){ chk("16': сумма g = 2d^2+d(2-T)",fabs((double)G-(2.0*de*de+de*(nS+nD-(int)A.size()-nB))),0,c); if(mg>=0){chk("16': G(PxQ)<=2d^2+2d при всех g>=0",GPQ,2.0*de*de+2*de,c); chk("16': e_A при g>=0",max(eA,eB),(de*de+de)/(k-1.0+de),c);} else st["16': g<0 где-нибудь (малые доски)"][0]++; }
   // пары классов: лемма 5 (+1/2) для усечённого B', с разностями ниже прямоугольника
   for(int i=0;i<de;i++)if(cA[i]>=2)for(int j=0;j<de;j++)if(cBp[j]>=2){int l=md(j-i),v=0;for(int d=-4*k;d<=mnB[j]-mnA[i];d++)if(D(d)&&md(d)==l)v++; int gg=cS[md(i+j)]+cD[l]+2-cA[i]-cBp[j]; double b=(cD[l]+max(0,cA[i]-cBp[j]))/2.0+gg; chk("5 по классам, усеч. B': +1/2",v,b+.5,c); chk("X5 по классам: +0",v,b,c); chk("запас усеч. пары>=0",-gg,0,c);}
   // лемма 17': участки, три ветви с настоящими числами
   vector<int>ell(de,0);vector<char>far(de,0); int over=0; for(int x=a1;x<=a2;x++)if(!badv[de][(x-a1)%de]&&S(x+fp+de)-D(fp-x)==-1){ell[md(x)]++; if(x>a1+k){far[md(x)]=1;over++;}} vector<int>I;for(int i=0;i<de;i++)if(far[i])I.push_back(i); int qq=I.size(); int j0=md(fp);
   if(qq){ double sumR=0; int kol=0; bool all=true; double q0=0,a1A=-1e9,a1B=-1e9,a2_=-1e9; for(int j=0;j<de;j++){q0+=cBp[j]<=1; a1B=max(a1B,cB[j]-N0);a1A=max(a1A,cA[j]-N0);a2_=max({a2_,N0-cD[j],N0-cS[j]});} a1A=max(a1A,0.);a1B=max(a1B,0.);a2_=max(a2_,0.);
     for(int i:I){int l=md(j0-i); double s=0;int m=0; for(int i2:I){int j2=md(i2+l); if(cBp[j2]<2)continue; int gg=cS[md(i2+j2)]+cD[l]+2-cA[i2]-cBp[j2]; double b=(cD[l]+max(0,cA[i2]-cBp[j2]))/2.0+gg+1.5; chk("17': участок по паре (+1,5)",ell[i],b,c); chk("X17': участок по паре (+0,5)",ell[i],b-1,c); s+=b-(N0/2-1);m++;} if(m){sumR+=s/m;}else all=false; }
     if(qq>q0){ double ka=qq/(qq-q0), be=qq/(double)de; double b2=4.5*qq+(1.5+ka)*(de*a2_+1)+ka*(de*a1A+1.5*(de*a1B+p)); double b3=(2.5+.5*a1A)*qq+ka*(GPQ)/(double)qq+.5*(de*a2_+1)+.5*ka*(de*a1B+p)+ka*p; chk("17': перелив<=среднее по парам",over,sumR,c); chk("17': среднее<=ветвь 2 (числа доски)",sumR,b2,c); chk("17': среднее<=ветвь 3 (числа доски)",sumR,b3,c);} 
     chk("17': перелив<=ветвь 1",over,qq*(N0/2+a1A+1),c); }
   if(N0>=250&&eA==0&&eB==0){chk("17': итог 11,79d+5,90p+19",max(cl_m[de],cl_p[de]),11.79*de+5.90*p+19,c); }
  }
  // --- лемма G: любое целое h>=2d0
  for(int m=2;m<nR;m++){ int Gam=R[m],rp_=R[m-1]; if(Gam-rp_<4)continue; for(int t=1;t<m;t++){int d0=R[t]; if(5*d0>=Gam)break; if(d0>=k)break; int hlo=max(rp_,2*d0),hhi=(Gam-d0-1)/2; if(hlo>hhi)continue; ov(d0); int psi=cl_p[d0]; 
     for(int zz=0;zz<3;zz++){ int h=zz==0?hlo:zz==1?hhi:hlo+(int)(rn()%(hhi-hlo+1)); int LL=0;for(int y=h+1;y<Gam;y++)LL+=ap(y)+bp(-y);
      chk("G: Lbot+Lleft<=2(g+p)",LL+Lbot,2*(g+p),c);
      int v=-1;for(int u=h+1;u<Gam-h&&u<=W;u++)if(iA(a1+u)){v=u;break;}
      if(v>=0){ if(t>LL+Lbot)chk("G сл.1: v<=h+d0 при t>L",v,h+d0,c); if(v<=h+d0){ int s=t-2*(LL+Lbot); if(s>0){chk("G сл.1: W-k-h-d0-q<=Gamma",W-k-h-d0-(double)d0*psi/s,Gam,c); chk("XG сл.1 без q",W-k-h-d0,Gam,c); chk("XG сл.1 без d0",W-k-h-(double)d0*psi/s,Gam,c);
          st["G сл.1 дыр h не из R'"][0]+=!inR[h];} } }
      else if(h<2*k-1){ int gm=-1;for(int u=h+1;u<=W;u++)if(iA(a1+u)){gm=u;break;} if(gm>=0){ chk("G сл.2: gamma<=W-2k+h+2",gm,W-2*k+h+2,c); {int s0=t-2*Lbot; if(s0>0){chk("XG сл.2 с t-2L вместо t-1-2L",k,h+d0+(double)d0*psi/s0+1,c); if(s0==1)chk("XG сл.2, только t=2L+1",k,h+d0+(double)d0*psi+1,c);}} int s=t-1-2*Lbot; if(s>0){chk("G сл.2: k<=h+d0+q+1",k,h+d0+(double)d0*psi/s+1,c); chk("XG сл.2 без q",k,h+d0+1,c); chk("XG сл.2: k<=h+q+1",k,h+(double)d0*psi/s+1,c);} } } } } }
  // --- лемма 20 с настоящими переливами и классами
  { int tr=0; for(int i=1;i<nR-1&&tr<14;i++)for(int j=i;j<nR-1&&tr<14;j++){ int d1=R[i],d2=R[j],d3=d1+d2; if(d3>=k)break; if(d3>=R[nR-1]||!inR[d3])continue; if(rn()%3==0&&i>3)continue; tr++; ov(d1);ov(d2);ov(d3);
     auto bad=[&](int d,int u){return (int)badv[d][((u%d)+d)%d];};
     int plo=0; for(int u=k+1;u<W-k;u++)if(iA(a1+u)){ if(bad(d1,u)||(d1!=d2&&(bad(d3,u)||bad(d2,u-d3)||bad(d2,u+d3))))plo++; }
     double per=0; double nb1=cl_nb[d1],nb2=cl_nb[d2],nb3=cl_nb[d3]; int ps=cl_m[d1]+cl_p[d1]+cl_m[d3]+cl_p[d3]; 
     if(d1==d2){ chk("20 п.1: точные плохие+переливы+2d",mA,plo+ps+2*d1,c); chk("X20 п.1 без 2d",mA,plo+ps,c); chk("20 п.1: как в тексте",mA,nb1*(2.0*k/d1+1)+ps+2*d1,c); }
     else { ps+=cl_m[d2]+cl_p[d2]; chk("20 п.2: точные плохие+переливы+2d3",mA,plo+ps+2*d3,c); chk("X20 п.2 без 2d3",mA,plo+ps,c); chk("20 п.2: как в тексте",mA,nb1*(2.0*k/d1+1)+2*nb2*(2.0*k/d2+1)+nb3*(2.0*k/d3+1)+ps+2*d3,c);}
     // поклеточно: у каждого x из A середины с хорошими классами есть исключение
     auto Gf=[&](int d,int u){return S(a1+u+fp+d)-D(fp-a1-u);};
     int net=0,edS=0,edD=0; for(int u=k+1;u<W-k;u++)if(iA(a1+u)){ if(bad(d1,u)||bad(d3,u)||bad(d2,u-d3)||bad(d2,u+d3))continue; bool cs=ap(u); bool e1=cs?(Gf(d1,u-d1)==1||Gf(d3,u-d3)==1||Gf(d2,u-d3)==-1):(Gf(d1,u)==-1||Gf(d3,u)==-1||Gf(d2,u+d1)==1); if(!e1)net++; if(cs&&Gf(d2,u-d3)==-1)edS++; if(!cs&&Gf(d2,u+d1)==1)edD++; }
     chk("20: столбцов без исключения",net,0,c); if(d1==d2){chk("20 п.1: третий вид S<=d",edS,d1,c);chk("20 п.1: третий вид D<=d",edD,d1,c);} else {chk("20 п.2: третий вид S<=Psi+d3",edS,cl_m[d2]+d3,c);chk("20 п.2: третий вид D<=Psi+d3",edD,cl_p[d2]+d3,c);} (void)per; } }
 }
}
