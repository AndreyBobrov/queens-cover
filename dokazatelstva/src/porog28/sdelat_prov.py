#!/usr/bin/env python3
"""Делает razbor_m_prov.cpp: тот же razbor_m.cpp (обход не меняется), но если точное замыкание не повторило закрытие из выборки, оно пробует ещё раз с источниками на всех начальных частях набора и с большим числом попыток, а неудачи печатает в stderr."""
def z(s,a,b,n=1):
    assert a in s,a[:90]; return s.replace(a,b,n)
r=open('razbor_m.cpp').read()
r=z(r,"bool provTochno(){ prT++;","long prU=0; bool provTochno(bool usil=false){ prT+=!usil; prU+=usil;")
r=z(r,"auto tsep=[&](array<int,2> a,array<int,2> b,int B,int sd,int pop,Sg&g){ Y.sdvig=sd;Y.tj=t;","int nn=n_; auto tsep=[&](array<int,2> a,array<int,2> b,int B,int sd,int pop,Sg&g){ Y.sdvig=sd;Y.tj=T_[nn-1];")
r=z(r,"if(Y.est(T_,n_,R_,f,2,B,-1,pop)<0||!provCep({a,b},T_,n_,R_,Y.kletki,Y.cN)","if(Y.est(T_,nn,R_,f,2,B,-1,pop)<0||!provCep({a,b},T_,nn,R_,Y.kletki,Y.cN)")
r=z(r,"for(int kr=0;kr<4&&!zak;kr++){ vector<Sg> sh=per;","""if(usil){ for(nn=2;nn<=n_;nn++){ const int tt=T_[nn-1]; for(int q=1;q<nn;q++)for(int p=0;p<q;p++)for(int pop:{1,2,3,5,12,40})for(int B:{2*tt+20,tt+10})if(tsep({1,-T_[p]},{3,T_[q]},B,T_[p],pop,g))put(T_[p]+T_[q],g.e,g.l,g.q); if(tt<=80)for(int d=1;d<=72;d++)for(int z:{1,-1})for(int pop:{1,3,12})if(tsep({1,0},{0,z*d},3*min(tt,60)+4*d+10,0,pop,g)){ g.d=z*d; per.push_back(g); } } nn=n_; }
 for(int kr=0;kr<(usil?12:4)&&!zak;kr++){ vector<Sg> sh=per;""")
r=z(r,"sch++<60000&&!zak","sch++<(usil?2000000:60000)&&!zak")
r=z(r,"if(!provTochno())prTn++; n_--;","if(!provTochno()){ fprintf(stderr,\"не повторено:\"); for(int i=0;i<n_;i++)fprintf(stderr,\" %d/%d\",T_[i],Nm[i]); const bool u2=provTochno(true); fprintf(stderr,\" ; усиленное: %s\\n\",u2?\"закрыто\":\"НЕТ\"); if(!u2)prTn++; } n_--;")
r=z(r,"bool u=provTochno(); n_--;","u=provTochno(); n_--;") if "bool u=provTochno(); n_--;" in r else r
open('razbor_m_prov.cpp','w').write(r)
