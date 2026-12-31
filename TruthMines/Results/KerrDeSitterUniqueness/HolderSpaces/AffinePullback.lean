/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffineAverage

/-! # Pullback of an ordinary Hölder function by an affine contraction -/

@[expose] public noncomputable section

open Set
open scoped NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ℕ} {α : ℝ≥0}

/-- The jet-bound criterion gives the same bound for the canonical
Banach norm. -/
theorem HolderJetBoundsOn.norm_le_of_coe {C : ℝ} {u : BoundedHolder E F m α}
    (h : HolderJetBoundsOn m α C u univ) (hC : 0 ≤ C) : ‖u‖ ≤ C := by
  have hC' : (C.toNNReal:ℝ) = C := Real.coe_toNNReal C hC
  rw [← hC']
  apply (BoundedHolder.norm_le_iff u C.toNNReal).2
  constructor
  · intro n hn x
    simpa only [hC'] using h.norm_le n hn x (mem_univ _)
  · apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    have hp : 0 < dist z.val.1 z.val.2 ^ (α:ℝ) :=
      Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
    unfold differenceQuotient
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).2
    simpa only [hC'] using h.norm_sub_le m le_rfl z.val.1 (mem_univ _) z.val.2 (mem_univ _)

/-- Construct a member from the actual jet bounds. -/
@[no_expose] def ofJetBounds {C : ℝ} {f : E → F}
    (h : HolderJetBoundsOn m α C f univ) (hC : 0 ≤ C) : BoundedHolder E F m α :=
  BoundedHolder.ofFun f (h.hasBoundedHolder hC)

@[simp] theorem coe_ofJetBounds {C : ℝ} {f : E → F}
    (h : HolderJetBoundsOn m α C f univ) (hC : 0 ≤ C) :
    (ofJetBounds h hC : E → F) = f := BoundedHolder.coe_ofFun _ _

theorem norm_ofJetBounds_le {C : ℝ} {f : E → F}
    (h : HolderJetBoundsOn m α C f univ) (hC : 0 ≤ C) :
    ‖ofJetBounds h hC‖ ≤ C := by
  apply HolderJetBoundsOn.norm_le_of_coe _ hC
  simpa only [coe_ofJetBounds] using h

namespace BoundedHolder

/-- Actual affine pullback. The linear part has norm at most one. -/
@[no_expose] def affineHolder (A : E →L[ℝ] F) (b : F) (hA : ‖A‖ ≤ 1)
    (hα : α ≤ 1) (u : BoundedHolder F G m α) : BoundedHolder E G m α :=
  ofJetBounds ((HolderJetBoundsOn.ofBoundedHolder u hα).affine (by positivity) A b hA)
    (by positivity)

@[simp] theorem affineHolder_apply (A : E →L[ℝ] F) (b : F) (hA : ‖A‖ ≤ 1)
    (hα : α ≤ 1) (u : BoundedHolder F G m α) (x : E) :
    affineHolder A b hA hα u x = u (A x+b) := congrFun (coe_ofJetBounds _ _) x

theorem norm_affineHolder_le (A : E →L[ℝ] F) (b : F) (hA : ‖A‖ ≤ 1)
    (hα : α ≤ 1) (u : BoundedHolder F G m α) :
    ‖affineHolder A b hA hα u‖ ≤ 2*‖u‖ := norm_ofJetBounds_le _ _

/-- Pullback is bounded linear on the genuine Hölder spaces. -/
def affineCLM (A : E →L[ℝ] F) (b : F) (hA : ‖A‖ ≤ 1)
    (hα : α ≤ 1) : BoundedHolder F G m α →L[ℝ] BoundedHolder E G m α :=
  ({ toFun := affineHolder A b hA hα
     map_add' := by intro u v; ext x; simp
     map_smul' := by intro c u; ext x; simp } :
    BoundedHolder F G m α →ₗ[ℝ] BoundedHolder E G m α).mkContinuous 2
    (norm_affineHolder_le A b hA hα)

@[simp] theorem affineCLM_apply (A : E →L[ℝ] F) (b : F) (hA : ‖A‖ ≤ 1)
    (hα : α ≤ 1) (u : BoundedHolder F G m α) (x : E) :
    affineCLM A b hA hα u x = u (A x+b) := affineHolder_apply A b hA hα u x

end BoundedHolder

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
