/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialLiftHolder
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffinePullback

/-! # The full ordinary Hölder norm of the genuine radial lift -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff NNReal BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial X]

/-- Uniform bounded Hölder control of the actual radial lift in all
orders, for the analytic even class with smooth radial lift. -/
theorem exists_radialBoundedHolder_bound (m : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BoundedHolder (ℝ × P) ℝ m α,
      ContDiff ℝ ω (u : ℝ × P → ℝ) →
      ContDiff ℝ m (radialExtend u : X × P → ℝ) →
      (∀ z : ℝ × P, u (-z.1,z.2) = u z) →
      ∃ v : BoundedHolder (X × P) ℝ m α, (v : X × P → ℝ) = radialExtend u ∧
        ‖v‖ ≤ C*‖u‖ := by
  choose K hK hsup using fun j : Fin (m+1) =>
    exists_radial_top_bound (X := X) (P := P) j.val
  obtain ⟨D,hD,hholder⟩ := exists_radial_top_holder_bound (X := X) (P := P) m α hα hα₁
  let C := (∑ j : Fin (m+1), K j) + 2*D
  have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun j _ => hK j) (by positivity)
  refine ⟨C,hC,?_⟩
  intro u hu hU he
  have hb := (u.norm_le_iff ‖u‖₊).1 le_rfl
  have hj (j : ℕ) (hj : j ≤ m) (z : X × P) :
      ‖iteratedFDeriv ℝ j (radialExtend u) z‖ ≤ C*‖u‖ := by
    let l : Fin (m+1) := ⟨j,by omega⟩
    have hl : K l ≤ C :=
      (Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ 2*D))
    have h := hsup l hu (hU.of_le (by exact_mod_cast hj)) he
      (norm_nonneg u) (fun x => hb.1 j hj x) z
    exact h.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg u))
  have hh (x y : ℝ × P) : ‖iteratedFDeriv ℝ m (u : ℝ × P → ℝ) x-
      iteratedFDeriv ℝ m (u : ℝ × P → ℝ) y‖ ≤ (2*‖u‖)*dist x y^(α:ℝ) :=
    (HolderJetBoundsOn.ofBoundedHolder u hα₁).norm_sub_le m le_rfl x (mem_univ _) y (mem_univ _)
  have hH (x y : X × P) : ‖iteratedFDeriv ℝ m (radialExtend u) x-
      iteratedFDeriv ℝ m (radialExtend u) y‖ ≤ (C*‖u‖)*dist x y^(α:ℝ) := by
    have h := hholder hu hU he (H := 2*‖u‖) (by positivity) hh x y
    have hDC : 2*D ≤ C := le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hK j)
    refine h.trans ?_
    calc
      _ = (2*D)*(‖u‖*dist x y^(α:ℝ)) := by ring
      _ ≤ C*(‖u‖*dist x y^(α:ℝ)) := mul_le_mul_of_nonneg_right hDC (by positivity)
      _ = _ := by ring
  let c := (C*‖u‖).toNNReal
  have hc : (c:ℝ) = C*‖u‖ := Real.coe_toNNReal _ (mul_nonneg hC (norm_nonneg u))
  have hJ : ∀ j ≤ m, ∀ z : X × P, ‖iteratedFDeriv ℝ j (radialExtend u) z‖ ≤ (c:ℝ) := by
    simpa only [hc] using hj
  have hholder' : HolderWith c α (iteratedFDeriv ℝ m (radialExtend u : X × P → ℝ)) := by
    apply (holderWith_iff_differenceQuotient_le _ _ _).2
    intro z
    rw [differenceQuotient,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg dist_nonneg _)),
      mul_comm,← div_eq_mul_inv,hc]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr z.property) _)).2 (hH _ _)
  exact ⟨BoundedHolder.ofBound _ hU c hJ hholder',BoundedHolder.coe_ofBound _ _ _ _ _,
    (BoundedHolder.norm_ofBound_le _ _ _ _ _).trans_eq hc⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
