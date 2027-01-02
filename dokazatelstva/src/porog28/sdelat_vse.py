#!/usr/bin/env python3
"""razbor_m_vse.cpp из razbor_m.cpp: обход тот же, но при PROV=1 пересчитывается КАЖДОЕ закрытие (в обычной версии цены каждое третье, память каждое второе), а каждое несогласие печатается в stderr (SPOR ...)."""
def z(s,a,b):
    assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
r=open('razbor_m.cpp').read()
r=z(r,'void provMesto(int lv,int y,int q,bool deshevo){','void spor(const char*vid,int y,int q,int zk){ fprintf(stderr,"SPOR %s %d %d %d :",vid,(int)k,L,SG); for(int i=0;i<n_;i++)fprintf(stderr," %d/%d",T_[i],Nm[i]); fprintf(stderr," %d/%d zak %d\\n",y,q,zk); }\n void provMesto(int lv,int y,int q,bool deshevo){')
r=z(r,'if(++prC%3==0&&svezh(st[lv],y,q)>CK+0.02)prX++; }','if(++prC&&svezh(st[lv],y,q)>CK+0.02){ prX++; spor("deshevo",y,q,-1); } }')
r=z(r,'else if(q>zakN[lv][y])prX++; else if(++prP%2==0){','else if(q>zakN[lv][y]){ prX++; spor("pamyat",y,q,zakN[lv][y]); } else if(++prP){')
r=z(r,'TROP=tr; if(!ok)prX++; }','TROP=tr; if(!ok){ prX++; spor("mesto",y,q,zakN[lv][y]); } }')
r=z(r,'if(w>CK+0.02)prX++; }','if(w>CK+0.02){ prX++; spor("luch",-1,nq,-1); } }')
r=z(r,'prC/3,prP/2,prF','prC,prP,prF')
open('razbor_m_vse.cpp','w').write(r)
