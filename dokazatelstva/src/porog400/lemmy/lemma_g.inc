void test1(const Cf&c){
 auto&A=c.A;auto&B=c.B; int a1=A[0],a2=A.back(),b1=B[0],b2=B.back(),W=a2-a1; int nB=B.size();
 auto S=[&](int s){return (s+O<0||s+O>2*O)?0:(int)c.S[s+O];};auto D=[&](int d){return (d+O<0||d+O>2*O)?0:(int)c.D[d+O];}; auto iA=[&](int u){return (u<0||u>W)?0:(int)c.a[a1+u+O];};
 int nS=cnt(c.S),nD=cnt(c.D),g=nS+nD+2-(int)A.size()-nB; if(g>4||nB<4)return;
 auto los=[&](int y,int u){return S(a1+u+y)+D(y-a1-u)-iA(u);}; // строка y из B
 int L0=0,LT=0; for(int u=0;u<=W;u++){L0+=los(b1,u);LT+=los(b2,u);} int L=min(L0,LT);
 int LeftAll=0; for(int y=b1+1;y<b2;y++)LeftAll+=S(a1+y)+D(y-a1)-(int)c.b[y+O];
 chk("0 низ+верх+лево<=2g",L0+LT+LeftAll,2*g,c);
 for(int p=0;p+3<nB;p++){ int f=B[p]; auto a=[&](int u){return S(a1+f+u);}; auto b=[&](int u){return D(f-a1-u);};
  vector<int>R; for(int j=p;j<nB;j++)R.push_back(B[j]-f); int Lb=0; for(int u=0;u<=W;u++)Lb+=los(f,u);
  chk("1 низ_p+лево<=2g+2p-верх",Lb+0,2*g+2*p-LT,c);
  auto chain=[&](int y,int d){ for(;y-d<=W;y+=d){ if(!a(y)||b(y-d))return false;} return true;};
  int tm=min<int>(R.size()-1,14);
  // C2: промежуток столбцов
  for(int i=0;i+1<(int)A.size();i++){int al=A[i]-a1,ga=A[i+1]-a1; if(ga-al<2)continue; for(int t=2;t<=tm&&R[t]<ga-al;t++){int d=R[t],bad=0; for(int j=1;j<t;j++)bad+=!chain(ga+R[j],d); chk("2 случай2: плохих<=2Lниз",bad,2*Lb,c); chk("X2 плохих<=Lниз",bad,Lb,c);} }
  // случай 1
  for(int m=1;m<(int)R.size();m++){int G=R[m]; if(G-R[m-1]<2)continue; int ls=0,ld=0; vector<int>ps(G+2,0),pd(G+2,0); for(int y=1;y<=G;y++){ps[y]=ps[y-1];pd[y]=pd[y-1]; if(y>R[m-1]&&y<G){ps[y]+=a(y);pd[y]+=b(-y);}}
   for(int t=1;t<=tm&&t<m;t++){int d=R[t]; for(int h=max(R[m-1],2*d-1);h<G-1;h++){ int v=h+1; while(v<=W&&!iA(v))v++; if(v>W)break; if(v+d>=G||G-v<=h)continue; ls=ps[G]-ps[h];ld=pd[G]-pd[h]; int bad=0; for(int j=0;j<t;j++)bad+=!chain(G+v-R[j],d);
     chk("3 случай1: плохих<=низ+разн+2*сумм",bad,Lb+ld+2*ls,c); chk("X3 плохих<=низ+разн+сумм",bad,Lb+ld+ls,c); chk("X3b плохих<=разн+2*сумм",bad,ld+2*ls,c); chk("X3c плохих<=низ+2*сумм",bad,Lb+2*ls,c);
     chk("4 плохих<=16+2p-3L (по g)",bad,(2*g+2*p-LT)+(2*g-L0-LT),c);
     {bool ok=!a(v+d)&&iA(v-d); if(ok){chk("5 a(v+d)=0, v-d из A: плохих<=низ+лево",bad,Lb+ld+ls,c); if(Lb+ld+ls>0)chk("X5 плохих<=низ+лево-1",bad,Lb+ld+ls-1,c);} 
      int bs=1e9; for(int q=0;q<=t-1&&q<=Lb+ls;q++){int e=R[t-q],bb=0; for(int j=0;j<t-q;j++)bb+=!chain(G+v-R[j],e); bs=min(bs,bb+q); if(!a(v+e)&&iA(v-e))break;} chk("6 лучший модуль: потеряно<=низ+лево+min(сумм,низ)",min(bs,t),Lb+ld+ls+min(ls,Lb),c);
      if(!ok&&ls+Lb>0)chk("X6 a(v+d)=1 или v-d не из A: плохих<=низ+лево",bad,Lb+ld+ls,c); }
     h=max(h,v-1); } } }
 }
}
