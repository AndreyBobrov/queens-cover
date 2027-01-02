// Пары: первые три свободные строки ровно 0, a, b (recenzent5/ITOG8.md; проверено recenzent2/ITOG_PARY.md, список pary_provereno.txt; порог везде k = 587). Две записи.
#pragma once
#include <numeric>
inline bool paraPravilo(int a,int b,bool c24,bool c33){ return c24&&a==2&&b==7; } // только теорема Е, пункт 2
inline bool paraTabl(int a,int b,bool c24,bool c33){ static const int T[][2]={{2,7}}; for(auto&p:T)if(p[0]==a&&p[1]==b)return c24; return false; }
