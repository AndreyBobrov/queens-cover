import Granica.Porog.Sborka12
import Granica.Porog.Dyry
import Granica.Porog.Soglasovanie
import Granica.Porog.Zahod
import Granica.Porog.PochtiFinish
import Granica.Porog.Otrezki
import Granica.Porog.PoteriKraya
import Granica.Porog.Svedenie2

/-!
# Почти сплошной край: теорема без допущений (`dokazatelstva/pochti.md`)

`net_pochti_sploshnyh_krayov`: у двух противоположных краёв свободные строки не могут идти почти подряд.
-/

namespace Granica.Porog

open Finset

theorem pochti587 : PochtiDo 587 :=
  pochti_587 svedenie2
    (pochti_geometriya lemma_dyry_niz lemma_dyry_verh lemma_otrezki lemma_soglasovanie lemma_chetyre_storony
      cena_dyry_i lemma_poteri_kraya lemma_zahod fun _ _ _ _ _ hk hL => chetnost_stolbtsov hL hk)
    pochti_finish

/-- **Почти сплошные края.** Пусть n = 4k+1 ≥ 2349 и 2k+1 ферзей накрывают доску n×n, но заняты не все столбцы одной
чётности или не все строки одной чётности. Свободные столбцы лежат от a до b, свободные строки от c₀ до t₀, и
t₀ - c₀ ≤ b - a (иначе поменяем оси). Тогда нет свободных строк c < t, вне которых не больше трёх свободных строк и таких,
что c+1, c+2, t-1, t-2 свободны, а среди c+3, ..., c+37 и среди t-3, ..., t-37 не больше чем по пять занятых.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, then the empty rows cannot be
almost consecutive near both the bottom and the top edge (up to five holes at each edge, up to three rows skipped).
No unproved hypotheses. -/
theorem net_pochti_sploshnyh_krayov (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : C.card = 2 * k + 1)
    (hN : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (a b c₀ t₀ c t : ℤ)
    (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c₀ t₀) (hW : t₀ - c₀ ≤ b - a)
    (hc : c ∈ svobStroki k C) (ht : t ∈ svobStroki k C) (hct : c < t)
    (hpr : ((svobStroki k C).filter fun y => y < c ∨ t < y).card ≤ 3)
    (hc1 : c + 1 ∈ svobStroki k C) (hc2 : c + 2 ∈ svobStroki k C)
    (ht1 : t - 1 ∈ svobStroki k C) (ht2 : t - 2 ∈ svobStroki k C)
    (hdn : ((Icc (3 : ℤ) 37).filter fun r => c + r ∉ svobStroki k C).card ≤ 5)
    (hdv : ((Icc (3 : ℤ) 37).filter fun r => t - r ∉ svobStroki k C).card ≤ 5) : False :=
  pochti587 k C a b c₀ t₀ c t hk ⟨hC, hN, hO⟩ hA hB hW ⟨hc, ht, hct, hpr, hc1, hc2, ht1, ht2, hdn, hdv⟩

end Granica.Porog

#print axioms Granica.Porog.net_pochti_sploshnyh_krayov
