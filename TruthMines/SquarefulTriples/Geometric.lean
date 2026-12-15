import TruthMines.SquarefulTriples.Small

/-!
# Summing bounds for dyadic intervals of labels

Start each interval at the smallest remaining label. The induction is
on a finite set and works unchanged for arbitrary restrictions of support.
-/

open Finset Real

noncomputable section

namespace SquarefulTriples

theorem dyadic {T C e : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C) (he : e < 0)
    (m : Form → ℝ)
    (hh : ∀ D : ℝ, T ≤ D → ∀ S : Finset Form, (∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2*D) →
      ∑ f ∈ S, m f ≤ C * D^e) (S : Finset Form) (hS : ∀ f ∈ S, T ≤ f.weight) :
    ∑ f ∈ S, m f ≤ C / (1-2^e) * T^e := by
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) he)
  let A := C / (1-2^e)
  have hA : 0 ≤ A := by unfold A; positivity
  have hA' : C + A*2^e = A := by
    unfold A
    field_simp
    ring
  suffices hh' : ∀ R : ℝ, T ≤ R → (∀ f ∈ S, R ≤ f.weight) → ∑ f ∈ S, m f ≤ A * R^e from
    hh' T le_rfl hS
  clear hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro R hR hS
    have hr := zero_lt_one.trans_le (hT.trans hR)
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]
      positivity
    obtain ⟨f,hf,hmin⟩ := S.exists_min_image (fun f => (f.weight : ℝ)) hs
    let D : ℝ := f.weight
    have hD : R ≤ D := hS f hf
    have hd := hr.trans_le hD
    let P (g : Form) := (g.weight : ℝ) ≤ 2*D
    have h₁ := hh D (hR.trans hD) (S.filter P) (fun g hg =>
      ⟨hmin g (mem_filter.mp hg).1,(mem_filter.mp hg).2⟩)
    have hsub : S.filter (fun g => ¬P g) ⊂ S := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      exact (mem_filter.mp (h hf)).2 (show D ≤ 2*D by linarith)
    have h₂ := ih _ hsub (2*D) (hR.trans (hD.trans (by linarith)))
      (fun g hg => le_of_not_ge (mem_filter.mp hg).2)
    rw [← sum_filter_add_sum_filter_not S P m]
    refine (add_le_add h₁ h₂).trans ?_
    rw [Real.mul_rpow (by norm_num) hd.le,← mul_assoc,← add_mul,hA']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hD he.le) hA

end SquarefulTriples
