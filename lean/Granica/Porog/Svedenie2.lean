import Granica.Porog.Osnova2
import Granica.Porog.Polovina

/-!
# Сведение: расстановка без условия чётности даёт набор линий нарушителя (`Svedenie2`)

Текст для людей: `dokazatelstva/porog.md`, факты 1-3. Классы берутся по чётности центральных
координат; у суммы и разности она та же, что у цвета клетки ферзя `x + y`.
-/

namespace Granica.Porog

open Finset

/-- Класс чётности множества. -/
private def klass (S : Finset ℤ) (r : ℤ) : Finset ℤ := S.filter (· % 2 = r)

/-- Ферзи одного цвета. -/
private def tsvet (C : Finset (ℤ × ℤ)) (r : ℤ) : Finset (ℤ × ℤ) :=
  C.filter fun c => (c.1 + c.2) % 2 = r

/-- У непустого множества есть края. -/
private lemma est_kraya {E : Finset ℤ} (h : E.Nonempty) : ∃ a b, Kraya E a b :=
  ⟨E.min' h, E.max' h, E.min'_mem h, E.max'_mem h, fun x hx => ⟨E.min'_le x hx, E.le_max' x hx⟩⟩

/-- Два класса чётности вместе дают всё множество. -/
private lemma klassy_vmeste (S : Finset ℤ) : (klass S 0).card + (klass S 1).card = S.card := by
  unfold klass
  rw [← card_filter_add_card_filter_not (s := S) (· % 2 = 0)]
  congr 2
  apply filter_congr
  intro x _
  omega

/-- Два цвета вместе дают всех ферзей. -/
private lemma tsveta_vmeste (C : Finset (ℤ × ℤ)) :
    (tsvet C 0).card + (tsvet C 1).card = C.card := by
  unfold tsvet
  rw [← card_filter_add_card_filter_not (s := C) (fun c => (c.1 + c.2) % 2 = 0)]
  congr 2
  apply filter_congr
  intro x _
  omega

/-- Свободных линий не меньше 2k. -/
private lemma svob_razmer (k : ℕ) (C : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (hC : C.card = 2 * k + 1) :
    2 * k ≤ ((Icc (-(2 * k : ℤ)) (2 * k)) \ C.image f).card := by
  have h1 := le_card_sdiff (C.image f) (Icc (-(2 * k : ℤ)) (2 * k))
  have h2 : (C.image f).card ≤ C.card := card_image_le
  have h3 : (Icc (-(2 * k : ℤ)) (2 * k)).card = 4 * k + 1 := by
    rw [Int.card_Icc]; omega
  omega

/-- Каждая свободная клетка накрыта диагональю. -/
private lemma svob_nakryto (k : ℕ) (C : Finset (ℤ × ℤ)) (h : Nakryvaet (4 * k + 1) C) :
    Nakryto (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) := by
  intro x hx y hy
  obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
  obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
  rw [mem_Icc] at hx1 hy1
  obtain ⟨c, hc, hl⟩ := h.2 (x + 2 * k, y + 2 * k) (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega)
  rcases hl with hl | hl | hl | hl <;> dsimp only at hl
  · exact absurd (mem_image.2 ⟨c, hc, by omega⟩) hx2
  · exact absurd (mem_image.2 ⟨c, hc, by omega⟩) hy2
  · exact Or.inr (mem_image.2 ⟨c, hc, by omega⟩)
  · exact Or.inl (mem_image.2 ⟨c, hc, by omega⟩)

/-- Сумм одного класса не больше, чем ферзей этого цвета. -/
private lemma summy_tsvet (k : ℕ) (C : Finset (ℤ × ℤ)) (r : ℤ) :
    (klass (zanSummy k C) r).card ≤ (tsvet C r).card := by
  refine le_trans (card_le_card ?_) (card_image_le (s := tsvet C r) (f := fun c => c.1 + c.2 - 4 * k))
  intro s hs
  obtain ⟨hs, hr⟩ := mem_filter.1 hs
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
  exact mem_image.2 ⟨c, mem_filter.2 ⟨hc, by omega⟩, rfl⟩

/-- Разностей одного класса не больше, чем ферзей этого цвета. -/
private lemma raznosti_tsvet (C : Finset (ℤ × ℤ)) (r : ℤ) :
    (klass (zanRaznosti C) r).card ≤ (tsvet C r).card := by
  refine le_trans (card_le_card ?_) (card_image_le (s := tsvet C r) (f := fun c => c.2 - c.1))
  intro s hs
  obtain ⟨hs, hr⟩ := mem_filter.1 hs
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
  exact mem_image.2 ⟨c, mem_filter.2 ⟨hc, by omega⟩, rfl⟩

/-- Факт 2 для пары непустых классов. -/
private lemma fakt2 {A B S D : Finset ℤ} (h : Nakryto A B S D) (i j r : ℤ) (hr : (i + j) % 2 = r)
    (hA : 0 < (klass A i).card) (hB : 0 < (klass B j).card) :
    (klass A i).card + (klass B j).card ≤ (klass S r).card + (klass D r).card + 2 := by
  obtain ⟨a, b, hE⟩ := est_kraya (card_pos.1 hA)
  obtain ⟨c, t, hF⟩ := est_kraya (card_pos.1 hB)
  refine zapas_neotr ?_ hE hF
  intro x hx y hy
  obtain ⟨hx, hxi⟩ := mem_filter.1 hx
  obtain ⟨hy, hyj⟩ := mem_filter.1 hy
  rcases h x hx y hy with h | h
  · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
  · exact Or.inr (mem_filter.2 ⟨h, by omega⟩)

/-- Факт 2 через число ферзей цвета. -/
private lemma fakt2_tsvet {k : ℕ} {C : Finset (ℤ × ℤ)} (h : Nakryvaet (4 * k + 1) C) (i j r : ℤ)
    (hr : (i + j) % 2 = r) (hA : 0 < (klass (svobStolbtsy k C) i).card)
    (hB : 0 < (klass (svobStroki k C) j).card) :
    (klass (svobStolbtsy k C) i).card + (klass (svobStroki k C) j).card
      ≤ 2 * (tsvet C r).card + 2 := by
  have h1 := fakt2 (svob_nakryto k C h) i j r hr hA hB
  have h2 := summy_tsvet k C r
  have h3 := raznosti_tsvet C r
  omega

/-- Если свободных линий чётности `p` нет, все линии этой чётности заняты. -/
private lemma vse_zanyaty (k : ℕ) (C : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (p : ℤ)
    (h : (klass ((Icc (-(2 * k : ℤ)) (2 * k)) \ C.image fun c => f c - 2 * k) p).card = 0)
    (x : ℤ) (h0 : 0 ≤ x) (hn : x < ((4 * k + 1 : ℕ) : ℤ)) (hp : x % 2 = p) : ∃ c ∈ C, f c = x := by
  by_contra hx
  have : x - 2 * k ∈ klass ((Icc (-(2 * k : ℤ)) (2 * k)) \ C.image fun c => f c - 2 * k) p := by
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by push_cast at hn; omega⟩, ?_⟩, by omega⟩
    intro hm
    obtain ⟨c, hc, he⟩ := mem_image.1 hm
    exact hx ⟨c, hc, by omega⟩
  rw [card_eq_zero.1 h] at this
  exact notMem_empty _ this

/-- Без условия чётности непусты обе чётности свободных столбцов или обе чётности строк. -/
private lemma oba_klassa {k : ℕ} {C : Finset (ℤ × ℤ)} (h : Nakryvaet (4 * k + 1) C)
    (hO : ¬ SUsloviemO (4 * k + 1) C) :
    (0 < (klass (svobStolbtsy k C) 0).card ∧ 0 < (klass (svobStolbtsy k C) 1).card) ∨
    (0 < (klass (svobStroki k C) 0).card ∧ 0 < (klass (svobStroki k C) 1).card) := by
  by_contra hN
  have hA : ∃ p : Fin 2, (klass (svobStolbtsy k C) (p.val : ℤ)).card = 0 := by
    by_cases h0 : (klass (svobStolbtsy k C) 0).card = 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by change (klass (svobStolbtsy k C) 1).card = 0; omega⟩
  have hB : ∃ q : Fin 2, (klass (svobStroki k C) (q.val : ℤ)).card = 0 := by
    by_cases h0 : (klass (svobStroki k C) 0).card = 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by change (klass (svobStroki k C) 1).card = 0; omega⟩
  obtain ⟨p, hp⟩ := hA
  obtain ⟨q, hq⟩ := hB
  exact hO ⟨h, p, q, vse_zanyaty k C Prod.fst p.val hp, vse_zanyaty k C Prod.snd q.val hq⟩

/-- Факт 3 в числах: `a`, `b` размеры классов, `q` число ферзей каждого цвета. -/
private lemma fakt3_chisla {k a₀ a₁ b₀ b₁ q₀ q₁ : ℕ} (hk : 4 ≤ k) (hq : q₀ + q₁ = 2 * k + 1)
    (ha : 2 * k ≤ a₀ + a₁) (hb : 2 * k ≤ b₀ + b₁)
    (h00 : 0 < a₀ → 0 < b₀ → a₀ + b₀ ≤ 2 * q₀ + 2) (h11 : 0 < a₁ → 0 < b₁ → a₁ + b₁ ≤ 2 * q₀ + 2)
    (h01 : 0 < a₀ → 0 < b₁ → a₀ + b₁ ≤ 2 * q₁ + 2) (h10 : 0 < a₁ → 0 < b₀ → a₁ + b₀ ≤ 2 * q₁ + 2)
    (h : (0 < a₀ ∧ 0 < a₁) ∨ (0 < b₀ ∧ 0 < b₁)) : q₀ ≤ k + 2 ∧ q₁ ≤ k + 2 := by
  omega

/-- Ферзей каждого цвета не больше k+2. -/
private lemma tsvet_le {k : ℕ} {C : Finset (ℤ × ℤ)} (hk : 4 ≤ k) (hC : C.card = 2 * k + 1)
    (h : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (r : ℤ) :
    (tsvet C r).card ≤ k + 2 := by
  have h1 := fakt3_chisla hk ((tsveta_vmeste C).trans hC)
    ((svob_razmer k C _ hC).trans_eq (klassy_vmeste (svobStolbtsy k C)).symm)
    ((svob_razmer k C _ hC).trans_eq (klassy_vmeste (svobStroki k C)).symm)
    (fakt2_tsvet h 0 0 0 rfl) (fakt2_tsvet h 1 1 0 rfl)
    (fakt2_tsvet h 0 1 1 rfl) (fakt2_tsvet h 1 0 1 rfl) (oba_klassa h hO)
  by_cases h0 : r = 0
  · exact h0 ▸ h1.1
  by_cases h2 : r = 1
  · exact h2 ▸ h1.2
  have h3 : tsvet C r = ∅ := filter_eq_empty_iff.2 fun c _ => by omega
  rw [h3, card_empty]
  omega

/-- Факты 1 и 3 (`Svedenie2`), без дополнительных гипотез. -/
theorem svedenie2 : Svedenie2 := by
  intro k C hk hC h hO
  exact
    { nakryto := svob_nakryto k C h
      doskaA := fun x hx => mem_Icc.1 (mem_sdiff.1 hx).1
      doskaB := fun y hy => mem_Icc.1 (mem_sdiff.1 hy).1
      razA := svob_razmer k C _ hC
      razB := svob_razmer k C _ hC
      razS := card_image_le.trans hC.le
      razD := card_image_le.trans hC.le
      chetS := fun r => (summy_tsvet k C r).trans (tsvet_le hk hC h hO r)
      chetD := fun r => (raznosti_tsvet C r).trans (tsvet_le hk hC h hO r) }

end Granica.Porog

#print axioms Granica.Porog.svedenie2
