// Плотные начала (теорема Д, plotnye-nachala.md). Крайняя строка теряет не больше l <= 3, k >= 587: среди свободных строк не бывает
// троек 0,a,b из списка и четвёрок 0,a,b,c с c <= 9, кроме 0,2,7,9; ещё 0,2,6,10; 0,2,9,10; 0,3,9,10. Годится, только если строка 0 крайняя (основной разбор).
#pragma once
#include <vector>
#include <array>
static long nachZ=0,nachPlo=0;
inline bool nachalo(double k,int l,const int*t,int n){ if(l>3||k<587||n<3||t[0]!=0)return false; unsigned m=0; int v=0; for(int i=1;i<n;i++)if(t[i]<=10){ m|=1u<<t[i]; v+=t[i]<=9; }
  auto est=[&](int a,int b){ return (m>>a&1)&&(m>>b&1); };
  if(est(1,2)||est(1,3)||est(2,3)||est(1,4)||est(2,4)||est(3,4)||est(1,5)||est(4,5)||est(3,6))return true;
  if(est(2,5)&&k>=(l==3?607:587))return true; if(est(3,5)&&k>=(l==3?720:632))return true; if(est(2,6)&&k>=(l==3?615:591))return true;
  if(v>=3&&(m&0x3ff)!=((1u<<2)|(1u<<7)|(1u<<9)))return true; return (m>>10&1)&&(est(2,6)||est(2,9)||est(3,9)); }
// вторая запись для пересчёта: список наборов выписан целиком, вхождение ищем перебором
inline bool nachaloProv(double k,int l,const int*t,int n){ static std::vector<std::array<int,5>> S; if(S.empty()){ for(auto z:std::vector<std::array<int,4>>{{1,2,587,587},{1,3,587,587},{2,3,587,587},{1,4,587,587},{2,4,587,587},{3,4,587,587},{1,5,587,587},{4,5,587,587},{3,6,587,587},{2,5,587,607},{3,5,632,720},{2,6,591,615}})S.push_back({z[0],z[1],-1,z[2],z[3]});
    for(int a=1;a<=7;a++)for(int b=a+1;b<=8;b++)for(int c=b+1;c<=9;c++)if(a!=2||b!=7||c!=9)S.push_back({a,b,c,587,587}); S.push_back({2,6,10,587,587}); S.push_back({2,9,10,587,587}); S.push_back({3,9,10,587,587}); }
  if(n<1||t[0]!=0||l>3)return false; auto e=[&](int x){ if(x<0)return true; for(int i=0;i<n;i++)if(t[i]==x)return true; return false; }; for(auto&s:S)if(e(s[0])&&e(s[1])&&e(s[2])&&k>=s[l==3?4:3])return true; return false; }
