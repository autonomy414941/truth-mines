module

public import TruthMines.Results.PowerMoment.MixedEnergy

/-! # Arbitrary diagonal equations on a positive cube -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

abbrev Six := Fin 6 → ℕ
abbrev Coeffs := Fin 6 → ℤ

def splitSix (p : Six) : Pair := (![p 0,p 1,p 2],![p 3,p 4,p 5])

lemma splitSix_inj : Function.Injective splitSix := by
  intro p q he
  have hh (i : J) : (splitSix p).1 i = (splitSix q).1 i := congrArg (fun z => z.1 i) he
  have ht (i : J) : (splitSix p).2 i = (splitSix q).2 i := congrArg (fun z => z.2 i) he
  funext i
  fin_cases i
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · exact ht 0
  · exact ht 1
  exact ht 2

lemma sum_six (f : Fin 6 → ℤ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

lemma positive_six (ℓ B : ℕ) {c : Coeffs} (hc : ∀ i, c i ≠ 0) (r : ℤ)
    (s : Finset Six) (h : ∀ x ∈ s, (∀ i, 0 < x i ∧ x i ≤ B) ∧
      ∑ i, c i * (x i:ℤ)^ℓ = r) :
    (#s : ℝ) ≤ energy (sumPow ℓ) (triples B) := by
  apply le_trans _ (mixed_bound ℓ B (hc 0) (neg_ne_zero.mpr (hc 1)) (hc 2)
    (hc 3) (neg_ne_zero.mpr (hc 4)) (hc 5) r)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn splitSix ?_ splitSix_inj.injOn
  intro x hx
  obtain ⟨hb,he⟩ := h x hx
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_triples.mpr ?_,mem_triples.mpr ?_⟩,?_⟩
  · intro j
    fin_cases j
    · exact hb 0
    · exact hb 1
    exact hb 2
  · intro j
    fin_cases j
    · exact hb 3
    · exact hb 4
    exact hb 5
  rw [← he,sum_six]
  simp [splitSix,form]
  ring

end PowerMoment
