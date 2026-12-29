module

public import TruthMines.Results.FiveBody.Orders
public import TruthMines.Results.FiveBody.Grouping

/-!
# Extending a tight binary to the full matching of the five particles
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def Alone {ι : Type*} (d : ℝ) (q : Config ι) (i : ι) := ∀ j, i ≠ j → d ≤ ‖q j-q i‖

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

lemma others_far (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ ≤ d)
    {k : ι} (hik : i ≠ k) (hjk : j ≠ k) : d ≤ ‖q k-q i‖ ∧ d ≤ ‖q k-q j‖ := by
  have hd := h.positive
  constructor
  · by_contra! h'
    exact hjk (h.unique hij hik (by linarith) (by linarith))
  · by_contra! h'
    rw [norm_sub_rev] at hne
    exact hik (h.unique hij.symm hjk (by linarith) (by linarith))

lemma order (h : Guard hm d B q u) (e : Fin 5 ≃ ι) (hij : i ≠ j) (hne : ‖q j-q i‖ ≤ d) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j ∧ Alone d q (p 2) ∧
      (‖q (p 4)-q (p 3)‖ ≤ d ∨ (Alone d q (p 3) ∧ Alone d q (p 4))) := by
  by_cases hh : ∃ k l, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l ∧ ‖q l-q k‖ < d
  · obtain ⟨k,l,hik,hjk,hil,hjl,hkl,ht⟩ := hh
    obtain ⟨p,rfl,rfl,rfl,rfl⟩ := order_disjoint e hij hik hjk hil hjl hkl
    have h₁ := h.others_far hij hne (p.injective.ne (by decide : (0:Fin 5) ≠ 2))
      (p.injective.ne (by decide))
    have h₂ := h.others_far hkl ht.le (p.injective.ne (by decide : (3:Fin 5) ≠ 2))
      (p.injective.ne (by decide))
    refine ⟨p,rfl,rfl,?_,Or.inl ht.le⟩
    intro k hne'
    obtain ⟨a,rfl⟩ := p.surjective k
    rw [norm_sub_rev]
    fin_cases a
    · exact h₁.1
    · exact h₁.2
    · exact (hne' rfl).elim
    · exact h₂.1
    · exact h₂.2
  · have hs (k : ι) (hik : i ≠ k) (hjk : j ≠ k) : Alone d q k := by
      intro l hkl
      by_cases hil : i = l
      · rw [← hil,norm_sub_rev]
        exact (h.others_far hij hne hik hjk).1
      by_cases hjl : j = l
      · rw [← hjl,norm_sub_rev]
        exact (h.others_far hij hne hik hjk).2
      exact le_of_not_gt fun hu => hh ⟨k,l,hik,hjk,hil,hjl,hkl,hu⟩
    obtain ⟨p,rfl,rfl⟩ := order_pair e hij
    exact ⟨p,rfl,rfl,hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
      Or.inr ⟨hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
        hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide))⟩⟩

end Guard
end TruthMines.FiveBody
