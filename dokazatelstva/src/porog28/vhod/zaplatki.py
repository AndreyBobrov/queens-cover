#!/usr/bin/env python3
"""Рецензент 9. Закрытия, которых нынешний пересчёт не видит: python3 zaplatki.py ПАПКА_porog23 КУДА
КУДА/vhod.cpp      из razbor_m.cpp: закрытия правилом Ц при входе в вершину (ubit(...,false)) пересчитываются ценой из proverka_m.h, а если не вышло, точным замыканием; несогласия в stderr строкой «VHOD C: t/n ...»,
                   их надо отдать test_spor2. Запуск как у razbor_m: STAR=100 POP=40 [SNIZ=...] ./vhod осн 587 2 4 586 3000 НОМЕР 100 1 45 -1 2 115 -1 3 160 -1 4 210 -1 5 290 -1 ; в конце строки «ВХОД: ... не повторено N».
КУДА/razbor_v9.cpp из razbor_v.cpp: закрытия по только что выведенному периоду (в obogatit) пересчитываются теми же krajNez, lem6Nez, krajNez2, ryadNez, что и остальные; печатает «закрытий в obogatit пересчитано»."""
import sys,re
A,B=sys.argv[1:3]
def z(s,a,b):
    assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
r=open(A+'/razbor_m.cpp').read()
r=z(r,'int ODNO[2]={0,0};','''long vhT=0,vhC=0,vhO=0,vhNe=0; bool vhod(int lv){ const auto t0=zT,c0=zC; const bool u=ubit(st[lv+1],false); if(!u)return u; if(zT==t0&&zC==c0){vhO++;return u;} const bool T=zT>t0; (T?vhT:vhC)++; const int y=T_[n_-1],q=Nm[n_-1]; n_--; double w=svezh(st[lv],y,q); n_++; if(w>CK+0.02&&!(T?false:provTochno())){ vhNe++; fprintf(stderr,"VHOD %s:",T?"T":"C"); for(int i=0;i<n_;i++)fprintf(stderr," %d/%d",T_[i],Nm[i]); fprintf(stderr," n0=%d\\n",n0);} return u; }
int ODNO[2]={0,0};''')
r=z(r,'if(!ubit(st[lv+1],false)&&!ver_(lv+1,bud,proba))vse=false;','if(!vhod(lv)&&!ver_(lv+1,bud,proba))vse=false;')
r=z(r,'bool u=ubit(st[lv+1],false)||ver_(lv+1,b,pr);','bool u=vhod(lv)||ver_(lv+1,b,pr);')
r=z(r,'if(nR)printf(" ряды:','printf(" | ВХОД: Т %ld, Ц %ld, прочих %ld, не повторено %ld",vhT,vhC,vhO,vhNe); if(nR)printf(" ряды:')
open(B+'/vhod.cpp','w').write(r)
r=open(A+'/razbor_v.cpp').read()
r=z(r,'int MPR=8,DALN=45,DAL2=70;','''long pobN=0; bool pob(const Ur&u){ if(PROV2){ pobN++; if(!krajNez(u)&&!lem6Nez(u)&&!krajNez2(u)&&!ryadNez(u)){ printf("ОШИБКА: закрытие в obogatit не подтвердилось, набор %s\\n",nabor(u).c_str()); exit(9);} } return true; }
int MPR=8,DALN=45,DAL2=70;''')
i=r.index('bool obogatit(Ur&u){'); j=r.index('return ch&&perenos(u);}',i); o=re.sub(r'(kr[NMQV])\+\+;((?:kr[NM]q\[[^\]]*(?:\[0\])?\]\+\+;)?)return true;',r'\1++;\2return pob(u);',r[i:j]); assert o.count('return pob(u);')==6
r=r[:i]+o+r[j:]; r=z(r,'printf("  закрытий правилом KRAJ пересчитано:','printf("  закрытий в obogatit пересчитано: %ld\\n",pobN); printf("  закрытий правилом KRAJ пересчитано:')
open(B+'/razbor_v9.cpp','w').write(r)
