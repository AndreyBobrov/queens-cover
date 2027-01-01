import Granica
/-! Проверка: `lake env lean Aksiomy.lean`. Должны быть только propext, Classical.choice, Quot.sound. -/
#print axioms Granica.primer00
#print axioms Granica.primer11
#print axioms Granica.primer10
#print axioms Granica.svedenie
#print axioms Granica.lemma_dl
#print axioms Granica.lemma_kor
#print axioms Granica.spisok00_yavno
#print axioms Granica.Vid11.nechetnye
#print axioms Granica.Vid11.odna_chetnost
#print axioms Granica.Vid11.chetnye_vmeste
#print axioms Granica.Vid11.chetnye_vroz
#print axioms Granica.Vid10.nechetnyj
#print axioms Granica.Vid10.chetnyj
#print axioms Granica.net10
#print axioms Granica.net00_vse
#print axioms Granica.net11_vse
#print axioms Granica.teorema_o_granitse
#print axioms Granica.granica_2345
#print Granica.SUsloviemO
#check @Granica.granica_2345
#print Granica.TeoremaOGranitse
-- порог без условия чётности (пока часть)
#print axioms Granica.Porog.lemmaPolovina
#print axioms Granica.Porog.lemmaPolovinaSil
#print axioms Granica.Porog.lemmaDveStroki
#print axioms Granica.Porog.lemmaZapasKlassov
#print axioms Granica.Porog.lemmaPustyeKlassy
#print axioms Granica.Porog.lemmaByudzhet
#print axioms Granica.Porog.lemmaDalnie
#print axioms Granica.Porog.lemmaDveStrokiVerh
#print axioms Granica.Porog.lemmaC
#print axioms Granica.Porog.lemmaPoteriSleva
#print axioms Granica.Porog.lemmaGZv
#print axioms Granica.Porog.razmery_do_107
#print axioms Granica.Porog.kollaps_ot_3500
#print axioms Granica.Porog.lemmaTriPodryad
#print axioms Granica.Porog.teoremaTri
#print axioms Granica.Porog.lemmaH
#print axioms Granica.Porog.polovina_klassa
#print axioms Granica.Porog.lemmaTriStrokiChislo
#print axioms Granica.Porog.lemma20_ravnye
#print axioms Granica.Porog.lemma20_raznye
-- сплошные края
#print axioms Granica.Porog.lemma_zh1
#print axioms Granica.Porog.net_so_sploshnymi_krayami
#check @Granica.Porog.net_so_sploshnymi_krayami
#print axioms Granica.Porog.okno
#print axioms Granica.Porog.granitsy
#print axioms Granica.Porog.ugol
#print axioms Granica.Porog.net_reshetki
#print axioms Granica.Porog.net_pochti_sploshnyh_krayov
#print axioms Granica.Porog.net_razrezhennyh
#print axioms Granica.Porog.srednyaya_stroka
#check @Granica.Porog.net_reshetki
#check @Granica.Porog.net_pochti_sploshnyh_krayov
#check @Granica.Porog.net_razrezhennyh
#print axioms Granica.Porog.Ugol.reshetka
#print axioms Granica.Porog.ugol_reshetka
#print axioms Granica.Porog.ugol_reshetka_lev_niz
#print axioms Granica.Porog.kuski
#print axioms Granica.Porog.kuski_h
#print axioms Granica.Porog.kuski_summy
#print axioms Granica.Porog.kuski_stolb_raz
#print axioms Granica.Porog.kuski_stolb_sum
#print axioms Granica.Porog.poteri_s_dyrami
#print axioms Granica.Porog.poteri_stroki
#print axioms Granica.Porog.poteri_dvuh_strok
#print axioms Granica.Porog.poteri_dvuh_stolbtsov
#print axioms Granica.Porog.mest_ne_menshe
#print axioms Granica.Porog.pervaya_trojka
#print axioms Granica.Porog.shag_dva_linii
#print axioms Granica.Porog.shag_raven_odnomu
#print axioms Granica.Porog.ugol_sploshnoj
#print axioms Granica.Porog.konec_ryada
#print axioms Granica.Porog.hvost_summ
#print axioms Granica.Porog.hvost_raznostej
#print axioms Granica.Porog.trojka_est
#print axioms Granica.Porog.lishnie_stolb
#print axioms Granica.Porog.lishnie_str
#print axioms Granica.Porog.dyry_verha
#print axioms Granica.Porog.dyry_leva
#print axioms Granica.Porog.dyr_ne_bolshe
#print axioms Granica.Porog.sosed_verh
#print axioms Granica.Porog.sosed_vpravo
#print axioms Granica.Porog.chetyre_ugla
#print axioms Granica.Porog.geometriya_uglov
#print axioms Granica.Porog.net_sploshnogo_ugla
#print axioms Granica.Porog.net_ugla_s_poteryami
#print axioms Granica.Porog.net_ugla_lev_niz
