/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Derivative
import Mathlib.Analysis.Calculus.MeanValue

/-! # The lower-order Hölder inclusion on the whole space

A bounded Lipschitz function is globally Hölder for every exponent in
[0,1]. The small-distance bound comes from Lipschitz continuity, the
large-distance bound from boundedness. This gives the successive-order
inclusion used to form the zeroth-order term of the elliptic operator.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped NNReal Topology

namespace TruthMines.Core.Analysis.HolderSpaces.BoundedHolder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {m n : ℕ}

omit [NormedSpace ℝ E] in
theorem holderWith_of_lipschitz_bounded {f : E → F} {C : ℝ≥0}
    (hL : LipschitzWith C f) (hb : ∀ x, ‖f x‖ ≤ C) (hα : α ≤ 1) :
    HolderWith (2*C) α f := by
  apply (holderWith_iff_differenceQuotient_le _ α _).2
  intro z
  let r := dist z.val.1 z.val.2
  have hr : 0 < r := dist_pos.mpr z.property
  have hR : 0 < r^(α:ℝ) := Real.rpow_pos_of_pos hr _
  change ‖(r^(α:ℝ))⁻¹ • (f z.val.1 - f z.val.2)‖ ≤ ↑(2*C)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hR).mpr
  push_cast
  by_cases h : r ≤ 1
  · have hh : r ≤ r^(α:ℝ) := by
      calc
        r = r^(1:ℝ) := (Real.rpow_one r).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr h (by exact_mod_cast hα)
    have hdist : ‖f z.val.1 - f z.val.2‖ ≤ (C:ℝ)*r := by
      rw [← dist_eq_norm]
      exact hL.dist_le_mul z.val.1 z.val.2
    exact hdist.trans ((mul_le_mul_of_nonneg_left hh C.coe_nonneg).trans (by
      have := mul_nonneg C.coe_nonneg hR.le
      nlinarith))
  · have h1 : 1 ≤ r^(α:ℝ) := Real.one_le_rpow (le_of_not_ge h) α.coe_nonneg
    have hh := (norm_sub_le (f z.val.1) (f z.val.2)).trans (add_le_add (hb _) (hb _))
    exact hh.trans (by nlinarith [mul_nonneg C.coe_nonneg (sub_nonneg.mpr h1)])

theorem iteratedFDeriv_holderWith_lower (u : BoundedHolder E F m α) (hn : n ≤ m)
    (hα : α ≤ 1) : HolderWith (2*‖u‖₊) α (iteratedFDeriv ℝ n (u : E → F)) := by
  have hu := (u.norm_le_iff ‖u‖₊).1 le_rfl
  rcases hn.eq_or_lt with he | hl
  · subst n
    apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    have hh := (holderWith_iff_differenceQuotient_le _ α _).1 hu.2 z
    push_cast
    exact hh.trans (by linarith [norm_nonneg u] : ‖u‖ ≤ 2*‖u‖)
  · apply holderWith_of_lipschitz_bounded _ (hu.1 _ hl.le) hα
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (u.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast hl))
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_iteratedFDeriv, Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    exact hu.1 _ (Nat.succ_le_of_lt hl) x

/-- Actual inclusion from higher to lower differentiability order. Its
pointwise action is the identity. -/
@[no_expose] def lowerHolder (u : BoundedHolder E F m α) (hn : n ≤ m) (hα : α ≤ 1) :
    BoundedHolder E F n α :=
  ofBound u (u.contDiff.of_le (by exact_mod_cast hn)) (2*‖u‖₊)
    (fun j hj x => ((u.norm_le_iff ‖u‖₊).1 le_rfl).1 j (hj.trans hn) x |>.trans (by
      push_cast
      linarith [norm_nonneg u]))
    (iteratedFDeriv_holderWith_lower u hn hα)

@[simp] theorem coe_lowerHolder (u : BoundedHolder E F m α) (hn : n ≤ m) (hα : α ≤ 1) :
    (lowerHolder u hn hα : E → F) = u := coe_ofBound _ _ _ _ _

theorem lowerHolder_norm_le (u : BoundedHolder E F m α) (hn : n ≤ m) (hα : α ≤ 1) :
    ‖lowerHolder u hn hα‖ ≤ 2*‖u‖ := norm_ofBound_le _ _ _ _ _

/-- The lower-order inclusion is a continuous linear map. -/
def lowerCLM (hn : n ≤ m) (hα : α ≤ 1) :
    BoundedHolder E F m α →L[ℝ] BoundedHolder E F n α :=
  ({ toFun := fun u => lowerHolder u hn hα
     map_add' := by intro u v; ext x; simp [coe_lowerHolder]
     map_smul' := by intro c u; ext x; simp [coe_lowerHolder] } :
    BoundedHolder E F m α →ₗ[ℝ] BoundedHolder E F n α).mkContinuous 2
    (fun u => lowerHolder_norm_le u hn hα)

@[simp] theorem lowerCLM_apply (hn : n ≤ m) (hα : α ≤ 1) (u : BoundedHolder E F m α) (x : E) :
    lowerCLM hn hα u x = u x := congrFun (coe_lowerHolder u hn hα) x

/-- All members are globally Hölder as functions, with a bound uniform
in the differentiability order. -/
theorem holderWith_coe (u : BoundedHolder E F m α) (hα : α ≤ 1) :
    HolderWith (2*‖u‖₊) α (u : E → F) := by
  have h := iteratedFDeriv_holderWith_lower u (Nat.zero_le m) hα
  rw [iteratedFDeriv_zero_eq_comp] at h
  intro x y
  rw [← (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.edist_eq]
  exact h x y

end TruthMines.Core.Analysis.HolderSpaces.BoundedHolder
end
