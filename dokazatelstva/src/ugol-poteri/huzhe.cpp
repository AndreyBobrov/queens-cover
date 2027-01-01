// К ugol-poteri.md, раздел 7: есть ли рисунок дыр на местах 1..RZ хуже, чем в таблице программы shag? Написана отдельно, отсечение своё:
// у недостроенного рисунка (решено до места up, осталось r дыр) для каждого j0 с j0+2<=up берём худшее: остальные дыры стоят сразу за up и не уменьшают l.
// Запуск: ./shag 587 125 8 > t.txt; ./huzhe 587 125 8 t.txt. Пятое число портит таблицу (например 0.5): тогда рисунки хуже обязаны найтись у всех чисел.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; int k,RZ,h,cel; bool D[900]; double por; ll uz,naid,list_; int lastX[10];
bool est(int up,int r,bool konec){ // true: уже ясно, что рисунок не хуже таблицы
  int hb=0; for(int j0=0;j0+2<=(konec?RZ:up);j0++){ if(j0)hb+=D[j0-1]; if(D[j0]||D[j0+1]||D[j0+2])continue; int i0=j0-hb; int h1=0; for(int z=j0+3;z<=up;z++)h1+=D[z]; int l=18+4*i0-2*h1; double ro=1; int c=0; bool ok=false;
    for(int N=1;j0+N+1<=RZ;N++){ int z=j0+N+1; bool dy= z<=up? D[z] : (!konec && z<=up+r); c+=!dy; if(c>l){ok=true;break;} if(c>0)ro=max(ro,(double)N/c); else {ro=1e9;} } if(!ok||ro>1e8)continue;
    double i=ro*l+1; if(cel==0&&i<=por+1e-6)return true; if(cel==1&&k-4.5-1.5*i0-i-2-j0>=por-1e-6)return true; } return false; }
int q;
void rec(int up,int r,int n){ uz++; if(r==0){ // дальше дыр нет
    for(int z=1;z<2*q;z+=2)if(!D[z])return; if(D[2*q+1])return; list_++; if(!est(up,0,true)){naid++; for(int i=0;i<n;i++)lastX[i]=0; int w=0; for(int z=1;z<=up;z++)if(D[z])lastX[w++]=z;} return; }
  if(est(up,r,false))return; if(up>=RZ)return; int z=up+1; bool nado=z%2&&z<2*q, nel=z==2*q+1; if(!nel){D[z]=1;rec(z,r-1,n+1);D[z]=0;} if(!nado)rec(z,r,n); }
int main(int c,char**v){ k=atoi(v[1]);RZ=atoi(v[2]);int H=atoi(v[3]); double P=c>5?atof(v[5]):0; ifstream in(v[4]); string s; int vsego=0,pl=0; while(getline(in,s)){ int a,b; double I,R; size_t p=s.find(": I <= "); if(p==string::npos||s.find(" q ")==string::npos)continue; sscanf(s.c_str()+s.find(' '),"%d q %d",&a,&b); I=atof(s.c_str()+p+7); R=atof(s.c_str()+s.find("R1 >= ")+6); if(a>H)continue;
    for(cel=0;cel<2;cel++){ h=a;q=b; por=cel?R+P-0.05:I-P+0.05; uz=naid=list_=0; rec(0,h,0); vsego++; pl+=naid>0; if(naid&&P==0){printf("h %d q %d %s: нашёлся хуже таблицы:",h,q,cel?"R1":"I"); for(int i=0;i<h;i++)printf(" %d",lastX[i]); puts("");} } }
  printf("k %d RZ %d порча %.2f: проверено чисел %d, из них хуже таблицы нашлось у %d\n",k,RZ,P,vsego,pl); }
