/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ResolventHigher
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Euclidean Schauder resolvent

On the actual bounded Hölder Banach spaces the shifted Laplacian
lam I - Δ is a continuous linear isomorphism from order m+2 to
order m for lam > 0 and 0 < α < 1. Its inverse is the heat-kernel
Laplace transform. The two inverse identities use the heat equation
and exact commutation of the resolvent with spatial derivatives.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000

open MeasureTheory InnerProductSpace
open scoped NNReal Topology Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {m : ℕ} {α : ℝ≥0}

/-- The actual heat-resolvent operator between the two Hölder spaces. -/
def heatResolventCLM {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α) (hα₁ : α < 1) :
    BoundedHolder E F m α →L[ℝ] BoundedHolder E F (m+2) α :=
  ({ toFun := heatResolventHolder hlam hα₀ hα₁
     map_add' := by
       intro U V
       apply BoundedHolder.ext
       intro x
       rw [BoundedHolder.add_apply, coe_heatResolventHolder, coe_heatResolventHolder, coe_heatResolventHolder]
       have he : ((U+V : BoundedHolder E F m α) : E → F) = (U : E → F)+(V : E → F) :=
         funext (BoundedHolder.add_apply U V)
       rw [he]
       exact heatResolvent_add hlam U.contDiff.continuous V.contDiff.continuous
         (norm_nonneg U) (norm_nonneg V) U.norm_apply_le V.norm_apply_le x
     map_smul' := by
       intro c U
       apply BoundedHolder.ext
       intro x
       rw [BoundedHolder.smul_apply, coe_heatResolventHolder, coe_heatResolventHolder]
       have he : ((c • U : BoundedHolder E F m α) : E → F) = c • (U : E → F) :=
         funext (BoundedHolder.smul_apply c U)
       rw [he]
       exact heatResolvent_smul lam c U x } :
    BoundedHolder E F m α →ₗ[ℝ] BoundedHolder E F (m+2) α).mkContinuous
    (schauderBound E lam α) (norm_heatResolventHolder_le hlam hα₀ hα₁)

@[simp] theorem coe_heatResolventCLM {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F m α) :
    (heatResolventCLM hlam hα₀ hα₁ U : E → F) = heatResolvent lam U :=
  coe_heatResolventHolder hlam hα₀ hα₁ U

theorem norm_heatResolventCLM_le {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F m α) :
    ‖heatResolventCLM hlam hα₀ hα₁ U‖ ≤ schauderBound E lam α*‖U‖ :=
  norm_heatResolventHolder_le hlam hα₀ hα₁ U

/-- A twice-applied derivative in one orthonormal-basis direction. -/
def laplaceTerm (v : E) : BoundedHolder E F (m+2) α →L[ℝ] BoundedHolder E F m α :=
  (BoundedHolder.directionalCLM (m := m) v).comp (BoundedHolder.directionalCLM (m := m+1) v)

/-- The genuine Euclidean Laplacian as a bounded linear map of order two. -/
def laplaceCLM : BoundedHolder E F (m+2) α →L[ℝ] BoundedHolder E F m α :=
  ∑ i : Fin (Module.finrank ℝ E), laplaceTerm ((stdOrthonormalBasis ℝ E) i)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem laplaceCLM_sum (U : BoundedHolder E F (m+2) α) :
    laplaceCLM U = ∑ i : Fin (Module.finrank ℝ E),
      laplaceTerm ((stdOrthonormalBasis ℝ E) i) U := by
  unfold laplaceCLM
  exact sum_apply _ _ U

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem laplaceTerm_apply (v : E) (U : BoundedHolder E F (m+2) α) (x : E) :
    laplaceTerm v U x = iteratedFDeriv ℝ 2 (U : E → F) x ![v,v] := by
  change BoundedHolder.directionalCLM v (BoundedHolder.directionalCLM v U) x = _
  rw [BoundedHolder.directionalCLM_apply]
  have he : (BoundedHolder.directionalCLM v U : E → F) =
      (ContinuousLinearMap.apply ℝ F v) ∘ fderiv ℝ (U : E → F) :=
    funext (BoundedHolder.directionalCLM_apply v U)
  rw [he]
  have hD : ContDiff ℝ 1 (fderiv ℝ (U : E → F)) :=
    U.contDiff.fderiv_right (by exact_mod_cast (show 2 ≤ m+2 by omega))
  have hd := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x
    ((hD.differentiable (by simp) x).hasFDerivAt)
  rw [hd.fderiv]
  change fderiv ℝ (fderiv ℝ (U : E → F)) x v v = _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem laplaceCLM_apply (U : BoundedHolder E F (m+2) α) (x : E) :
    laplaceCLM U x = (Δ (U : E → F)) x := by
  let B := stdOrthonormalBasis ℝ E
  rw [laplaceCLM_sum, laplacian_eq_iteratedFDeriv_orthonormalBasis (U : E → F) B]
  change (BoundedHolder.evalCLM x) (∑ i : Fin (Module.finrank ℝ E), laplaceTerm (B i) U) = _
  rw [map_sum]
  simp only [BoundedHolder.evalCLM_apply, laplaceTerm_apply]

/-- The shifted Laplacian, with the actual underlying pointwise action. -/
def shiftedLaplaceCLM (lam : ℝ) (hα : α ≤ 1) :
    BoundedHolder E F (m+2) α →L[ℝ] BoundedHolder E F m α :=
  lam • BoundedHolder.lowerCLM (E := E) (F := F) (m := m+2) (n := m)
    (by omega) hα - laplaceCLM

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem shiftedLaplaceCLM_decomp (lam : ℝ) (hα : α ≤ 1)
    (U : BoundedHolder E F (m+2) α) :
    shiftedLaplaceCLM lam hα U = lam • BoundedHolder.lowerCLM (by omega : m ≤ m+2) hα U - laplaceCLM U := by
  rfl

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem shiftedLaplaceCLM_apply (lam : ℝ) (hα : α ≤ 1)
    (U : BoundedHolder E F (m+2) α) (x : E) :
    shiftedLaplaceCLM lam hα U x = lam • U x - (Δ (U : E → F)) x := by
  rw [shiftedLaplaceCLM_decomp]
  change BoundedHolder.evalCLM x (lam • BoundedHolder.lowerCLM (by omega : m ≤ m+2) hα U - laplaceCLM U) = _
  rw [map_sub, map_smul, BoundedHolder.evalCLM_apply, BoundedHolder.evalCLM_apply,
    BoundedHolder.lowerCLM_apply, laplaceCLM_apply]

theorem heatResolvent_directional {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (v : E) (U : BoundedHolder E F (m+1) α) :
    BoundedHolder.directionalCLM v (heatResolventCLM hlam hα₀ hα₁ U) =
      heatResolventCLM hlam hα₀ hα₁ (BoundedHolder.directionalCLM v U) := by
  apply BoundedHolder.ext
  intro x
  rw [BoundedHolder.directionalCLM_apply, coe_heatResolventCLM, coe_heatResolventCLM]
  let V := BoundedHolder.fderivHolder U
  have hV : (V : E → (E →L[ℝ] F)) = fderiv ℝ (U : E → F) :=
    BoundedHolder.coe_fderivHolder U
  have hD (z : E) : ‖fderiv ℝ (U : E → F) z‖ ≤ ‖U‖ := by
    rw [← hV]
    exact (V.norm_apply_le z).trans (BoundedHolder.norm_fderivHolder_le U)
  have hU : ContDiff ℝ 1 (U : E → F) :=
    U.contDiff.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  rw [fderiv_heatResolvent_input hlam hU (norm_nonneg U) (norm_nonneg U) U.norm_apply_le hD]
  have he : (BoundedHolder.directionalCLM v U : E → F) =
      (ContinuousLinearMap.apply ℝ F v) ∘ fderiv ℝ (U : E → F) :=
    funext (BoundedHolder.directionalCLM_apply v U)
  rw [he, heatResolvent_postcomp hlam _ (hU.continuous_fderiv (by simp)) (norm_nonneg U) hD x]
  rfl

theorem heatResolvent_laplaceCLM {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F (m+2) α) :
    laplaceCLM (heatResolventCLM hlam hα₀ hα₁ U) =
      heatResolventCLM hlam hα₀ hα₁ (laplaceCLM U) := by
  rw [laplaceCLM_sum, laplaceCLM_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let v := (stdOrthonormalBasis ℝ E) i
  change BoundedHolder.directionalCLM v (BoundedHolder.directionalCLM v (heatResolventCLM hlam hα₀ hα₁ U)) =
    heatResolventCLM hlam hα₀ hα₁ (BoundedHolder.directionalCLM v (BoundedHolder.directionalCLM v U))
  rw [heatResolvent_directional hlam hα₀ hα₁, heatResolvent_directional hlam hα₀ hα₁]

/-- Right inverse: the heat transform solves the shifted Laplace equation. -/
theorem shiftedLaplace_heatResolvent {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F m α) :
    shiftedLaplaceCLM lam hα₁.le (heatResolventCLM hlam hα₀ hα₁ U) = U := by
  apply BoundedHolder.ext
  intro x
  rw [shiftedLaplaceCLM_apply, coe_heatResolventCLM]
  exact heatResolvent_eq hlam U.contDiff.continuous (norm_nonneg U)
    U.norm_apply_le hα₀ hα₁.le (U.holderWith_coe hα₁.le) x

/-- Left inverse, by derivative commutation on the original Hölder
functions. In particular no unbounded or distributional kernel is
silently discarded. -/
theorem heatResolvent_shiftedLaplace {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F (m+2) α) :
    heatResolventCLM hlam hα₀ hα₁ (shiftedLaplaceCLM lam hα₁.le U) = U := by
  rw [shiftedLaplaceCLM_decomp, map_sub, map_smul, ← heatResolvent_laplaceCLM hlam hα₀ hα₁]
  apply BoundedHolder.ext
  intro x
  change BoundedHolder.evalCLM (m := m+2) (α := α) x
    (lam • heatResolventCLM hlam hα₀ hα₁ (BoundedHolder.lowerCLM (by omega : m ≤ m+2) hα₁.le U) -
      laplaceCLM (heatResolventCLM hlam hα₀ hα₁ U)) = U x
  rw [map_sub, map_smul, BoundedHolder.evalCLM_apply, BoundedHolder.evalCLM_apply,
    coe_heatResolventCLM, laplaceCLM_apply]
  have he : (BoundedHolder.lowerCLM (by omega : m ≤ m+2) hα₁.le U : E → F) = U :=
    funext (BoundedHolder.lowerCLM_apply _ _ U)
  rw [he, coe_heatResolventCLM]
  exact heatResolvent_eq hlam U.contDiff.continuous (norm_nonneg U)
    U.norm_apply_le hα₀ hα₁.le (U.holderWith_coe hα₁.le) x

/-- **Whole-space Euclidean Schauder resolvent theorem.**
For every finite differentiability order and every 0 < α < 1,
lam > 0, the actual shifted Euclidean Laplacian is an isomorphism
of bounded Hölder Banach spaces, with inverse the heat resolvent. -/
def euclideanSchauderEquiv {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α) (hα₁ : α < 1) :
    BoundedHolder E F (m+2) α ≃L[ℝ] BoundedHolder E F m α where
  toLinearEquiv :=
    { (shiftedLaplaceCLM lam hα₁.le).toLinearMap with
      invFun := heatResolventCLM hlam hα₀ hα₁
      left_inv := heatResolvent_shiftedLaplace hlam hα₀ hα₁
      right_inv := shiftedLaplace_heatResolvent hlam hα₀ hα₁ }
  continuous_toFun := (shiftedLaplaceCLM lam hα₁.le).continuous
  continuous_invFun := (heatResolventCLM hlam hα₀ hα₁).continuous

theorem euclideanSchauderEquiv_apply {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F (m+2) α) (x : E) :
    euclideanSchauderEquiv hlam hα₀ hα₁ U x = lam • U x - (Δ (U : E → F)) x :=
  shiftedLaplaceCLM_apply lam hα₁.le U x

theorem euclideanSchauderEquiv_symm_apply {lam : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α)
    (hα₁ : α < 1) (U : BoundedHolder E F m α) (x : E) :
    (euclideanSchauderEquiv hlam hα₀ hα₁).symm U x = heatResolvent lam (U : E → F) x :=
  congrFun (coe_heatResolventCLM hlam hα₀ hα₁ U) x

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
