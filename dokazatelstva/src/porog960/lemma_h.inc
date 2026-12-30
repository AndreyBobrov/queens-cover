// Проверка леммы H (половина класса) и лемм 20' по настоящим величинам: потери, классы, переливы, запасы
void test1(const Cf&c){ int k=c.k; auto&A=c.A;auto&B=c.B; int a1=A[0],a2=A.back(),nB=B.size();
 auto S=[&](int s)->int{return s+O>=0&&s+O<(int)c.S.size()?c.S[s+O]:0;}; auto D=[&](int s)->int{return s+O>=0&&s+O<(int)c.D.size()?c.D[s+O]:0;}; auto iA=[&](int s)->int{return s+O>=0&&s+O<(int)c.a.size()?c.a[s+O]:0;}; auto iB=[&](int s)->int{return s+O>=0&&s+O<(int)c.b.size()?c.b[s+O]:0;};
 for(int p=0;p<min(7,nB-3);p++){ int fp=B[p]; auto a=[&](int x){return S(x+fp);}; auto b=[&](int x){return D(fp-x);}; auto r=[&](int x){return a(x)+b(x)-iA(x);}; auto mid=[&](int x){return x>a1+k&&x<a2-k;};
  auto razb=[&](int d,vector<double>&e,double&osn,double&izb,int&n2,vector<int>&la){ // overflow по чистым крайним участкам, U по опорам: возвращает оценку леммы H без сдвига
   auto md=[&](int x){return ((x%d)+d)%d;}; auto G=[&](int x){return S(x+fp+d)-D(fp-x);}; double N0=2.0*k/d; la.assign(d,0); vector<int> nA(d,0),nBp(d,0),nS(d,0),nD(d,0),mn(d,1<<29),mx(d,-(1<<29)); for(int x:A){nA[md(x)]++;mn[md(x)]=min(mn[md(x)],x);mx[md(x)]=max(mx[md(x)],x);} for(int y:B)if(y>=fp)nBp[md(y)]++; for(int s=-6*k;s<=6*k;s++){nS[md(s)]+=S(s);nD[md(s)]+=D(s);}
   for(int x=a1;x<=a2;x++) la[md(x)]+=r(x); osn=0;izb=0;n2=0; vector<pair<int,int>> al,be; double ov=0; vector<double> lim(d,0);
   for(int i=0;i<d;i++){ if(la[i]>=2){lim[i]=N0+1;osn+=lim[i];n2++;continue;} vector<int> X; for(int x=a1;x<=a2;x++)if(md(x)==i)X.push_back(x); if(X.empty())continue; int m=X.size(),z=-1; for(int j=0;j<m;j++)if(r(X[j]))z=j;
     int P=0; while(P<m&&G(X[P])==-1)P++; int Q=0; while(Q<m&&G(X[m-1-Q]-d)==1)Q++; int cl=0,cr=0; for(int x:X){cl+=x<=a1+k;cr+=x>=a2-k;} double em=max(0,P-cl),ep=max(0,Q-cr);
     int mu=0,pi=0; for(int x:X)if(mid(x)){mu+=G(x)==-1;pi+=G(x-d)==1;}
     if(la[i]==0){ chk("H: без потерь, минусы и плюсы только у краёв",mu+pi,em+ep,c); lim[i]=em+ep; ov+=em+ep; continue; }
     bool chm=z>=P, chp=z<m-Q; chk("H: одна потеря, один из участков чист",!(chm||chp),0,c);
     int U1=0,U2=0; for(int x:X){U1+=G(x)==-1;U2+=G(x-d)==1;} // альфа: минусы это чистый участок, плюсы где угодно
     bool alfa=chm&&mu<=em; if(alfa){ al.push_back({mx[i],i}); lim[i]=em+U2; ov+=em; } else { chk("H: иначе плюсы это чистый участок",pi,ep,c); be.push_back({mn[i],i}); lim[i]=ep+U1; ov+=ep; }
     chk("H: класс с одной потерей",mu+pi,lim[i],c);
     // опоры: для бета любая rho с min A_rho <= min A_i ; для альфа max A_rho >= max A_i
     if(!alfa){ int l=md(fp-i); for(int q=0;q<d;q++) if(nA[q]&&nA[i]&&mn[q]<=mn[i]){ int j=md(q+l); if(!nBp[j])continue; double g=nS[md(q+j)]+nD[l]+2-nA[q]-nBp[j]; chk("H: U- по опоре (+1)",U1,(nD[l]+max(0,nA[q]-nBp[j]))/2.0+g+1.5,c); chk("X H: U- по опоре (без +1)",U1,(nD[l]+max(0,nA[q]-nBp[j]))/2.0+g+.5,c); double x=nA[q]-N0,y=nBp[j]-N0; chk("H: раскрытие F",(nD[l]+max(0,nA[q]-nBp[j]))/2.0+g+.5-N0/2,1.5*(nD[l]-N0)+(nS[md(q+j)]-N0)+2.5+max(0.,-x)+1.5*max(0.,-y),c); } }
     else { int s=md(fp+i); for(int q=0;q<d;q++) if(nA[q]&&nA[i]&&mx[q]>=mx[i]){ int j=md(s-q); if(!nBp[j])continue; double g=nS[s]+nD[md(j-q)]+2-nA[q]-nBp[j]; chk("H: U+ по опоре (+1)",U2,(nS[s]+max(0,nA[q]-nBp[j]))/2.0+g+1.5,c); } } }
   osn=0; for(double v:lim)osn+=v; e=lim; };
  for(int q=p+1;q<min(p+8,nB-1);q++){ int d=B[q]-fp; if(d>12||2*k/d<6)continue; vector<double> e; double os,iz; int n2; vector<int> la; razb(d,e,os,iz,n2,la); auto G=[&](int x){return S(x+fp+d)-D(fp-x);}; int z1=0,z2=0; for(int x=a1+k+1;x<a2-k;x++){z1+=G(x)!=0;z2+=G(x-d)!=0;} chk("H: итог, сумма по классам + d",max(z1,z2),os+d,c); chk("X H: итог без + d",max(z1,z2),os,c); }
  int mA=0; for(int x=a1+k+1;x<a2-k;x++)mA+=iA(x); int R=0; for(int x=a1;x<=a2;x++)R+=r(x);
  for(int d1=1;d1<=10;d1++)for(int d2=d1;d1+d2<=20;d2++){ int d3=d1+d2; if(!iB(fp+d1)||!iB(fp+d2)||!iB(fp+d3)||fp+d3>=B[nB-1]||2*k/d3<4)continue; vector<double> e; double o1,o2,o3,iz; int n2; vector<int> la; razb(d1,e,o1,iz,n2,la); razb(d3,e,o3,iz,n2,la); if(d1==d2){ // 3-АП: классы mod d с >=2 потерями целиком, иначе d-уровень + 2d-уровень
     double sum=0; vector<double> e1,e2; vector<int> l1,l2; razb(d1,e1,o1,iz,n2,l1); razb(d3,e2,o3,iz,n2,l2); for(int i=0;i<d1;i++){ if(l1[i]>=2)sum+=2.0*k/d1+1; else sum+=e1[i]+e2[i]+e2[i+d1]+2+5*l1[i]; } chk("20': 3-АП",mA,sum,c); }
    else { razb(d2,e,o2,iz,n2,la); double dob=0; for(int i=0;i<d2;i++) if(la[i]) dob+=la[i]>=2?2.0*d3/d2+1:3; chk("20': общая тройка",mA,o1+o2+o3+2*d3+3*R+dob,c); chk("X 20': общая без o2",mA,o1+o3+3*R,c); } } } }
