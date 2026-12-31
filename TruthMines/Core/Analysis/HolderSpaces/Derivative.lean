/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Bounded differentiation and linear postcomposition on Hölder spaces

The actual Fréchet derivative lowers the differentiability order by one
without loss of the top Hölder exponent. Linear postcomposition preserves
the order and exponent. Both maps are continuous linear maps for the
canonical norm on the Banach spaces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped NNReal Topology

namespace TruthMines.Core.Analysis.HolderSpaces.BoundedHolder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ℕ} {α : ℝ≥0}

private theorem iterated_fderiv_right (f : E → F) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fderiv ℝ f) x =
      continuousMultilinearCurryRightEquiv' ℝ n E F (iteratedFDeriv ℝ (n+1) f x) := by
  have h := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := n) (x := x)
  apply (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact h.symm

private theorem fderiv_bound_data (u : BoundedHolder E F (m+1) α) :
    ContDiff ℝ m (fderiv ℝ (u : E → F)) ∧
      (∀ n : ℕ, n ≤ m → ∀ x : E,
        ‖iteratedFDeriv ℝ n (fderiv ℝ (u : E → F)) x‖ ≤ ‖u‖) ∧
      HolderWith ‖u‖₊ α (iteratedFDeriv ℝ m (fderiv ℝ (u : E → F))) := by
  have hu := (u.norm_le_iff ‖u‖₊).1 le_rfl
  refine ⟨u.contDiff.fderiv_right (by exact_mod_cast le_rfl), ?_, ?_⟩
  · intro n hn x
    rw [norm_iteratedFDeriv_fderiv]
    exact hu.1 (n+1) (by omega) x
  · intro x y
    rw [iterated_fderiv_right, iterated_fderiv_right,
      (continuousMultilinearCurryRightEquiv' ℝ m E F).isometry.edist_eq]
    exact hu.2 x y

/-- The actual derivative as an element of the lower-order Hölder
space. Its output value is a continuous linear map at each point. -/
@[no_expose] def fderivHolder (u : BoundedHolder E F (m+1) α) : BoundedHolder E (E →L[ℝ] F) m α :=
  ofBound (fderiv ℝ (u : E → F)) (fderiv_bound_data u).1 ‖u‖₊
    (fderiv_bound_data u).2.1 (fderiv_bound_data u).2.2

@[simp] theorem coe_fderivHolder (u : BoundedHolder E F (m+1) α) :
    (fderivHolder u : E → (E →L[ℝ] F)) = fderiv ℝ (u : E → F) :=
  coe_ofBound _ _ _ _ _

theorem norm_fderivHolder_le (u : BoundedHolder E F (m+1) α) : ‖fderivHolder u‖ ≤ ‖u‖ :=
  norm_ofBound_le _ _ _ _ _

/-- Bounded differentiation between the successive Hölder Banach
spaces, with operator norm at most one. -/
def fderivCLM : BoundedHolder E F (m+1) α →L[ℝ] BoundedHolder E (E →L[ℝ] F) m α :=
  ({ toFun := fderivHolder
     map_add' := by
       intro u v
       apply BoundedHolder.ext
       intro x
       have hu : DifferentiableAt ℝ (u : E → F) x :=
         (u.contDiff.differentiable (by simp)) x
       have hv : DifferentiableAt ℝ (v : E → F) x :=
         (v.contDiff.differentiable (by simp)) x
       change (fderivHolder (u+v)) x = (fderivHolder u + fderivHolder v) x
       rw [BoundedHolder.add_apply, coe_fderivHolder, coe_fderivHolder, coe_fderivHolder]
       have hfun : ((u+v : BoundedHolder E F (m+1) α) : E → F) =
           (fun y => u y + v y) := funext (fun y => add_apply u v y)
       rw [hfun]
       exact fderiv_fun_add hu hv
     map_smul' := by
       intro c u
       apply BoundedHolder.ext
       intro x
       rw [BoundedHolder.smul_apply, coe_fderivHolder, coe_fderivHolder]
       have hfun : ((c • u : BoundedHolder E F (m+1) α) : E → F) = c • (u : E → F) :=
         funext (fun y => smul_apply c u y)
       rw [hfun, fderiv_const_smul_field]
       simp only [Pi.smul_apply, RingHom.id_apply] } :
    BoundedHolder E F (m+1) α →ₗ[ℝ] BoundedHolder E (E →L[ℝ] F) m α).mkContinuous 1
  (by intro u; change ‖fderivHolder u‖ ≤ 1 * ‖u‖; simpa only [one_mul] using norm_fderivHolder_le u)

@[simp] theorem fderivCLM_apply (u : BoundedHolder E F (m+1) α) (x : E) :
    fderivCLM u x = fderiv ℝ (u : E → F) x := by
  change fderivHolder u x = _
  exact congrFun (coe_fderivHolder u) x

theorem norm_fderivCLM_le :
    ‖(fderivCLM : BoundedHolder E F (m+1) α →L[ℝ] BoundedHolder E (E →L[ℝ] F) m α)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (by intro u; change ‖fderivHolder u‖ ≤ 1 * ‖u‖; simpa only [one_mul] using norm_fderivHolder_le u)

private theorem postcomp_bound (L : F →L[ℝ] G) (u : BoundedHolder E F m α) :
    ContDiff ℝ m (L ∘ (u : E → F)) ∧
    (∀ n : ℕ, n ≤ m → ∀ x : E,
      ‖iteratedFDeriv ℝ n (L ∘ (u : E → F)) x‖ ≤ ‖L‖ * ‖u‖) ∧
    HolderWith (‖L‖₊ * ‖u‖₊) α (iteratedFDeriv ℝ m (L ∘ (u : E → F))) := by
  have h := (u.norm_le_iff ‖u‖₊).1 le_rfl
  have hcomp (n : ℕ) (hn : n ≤ m) (x : E) :
      iteratedFDeriv ℝ n (L ∘ (u : E → F)) x =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (u : E → F) x) :=
    L.iteratedFDeriv_comp_left u.contDiff.contDiffAt (by exact_mod_cast hn)
  refine ⟨L.contDiff.comp u.contDiff, ?_, ?_⟩
  · intro n hn x
    rw [hcomp n hn x]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (h.1 n hn x) (norm_nonneg _))
  · apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    have hh := (holderWith_iff_differenceQuotient_le _ α _).1 h.2 z
    let Q := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E) F G L
    have hc : differenceQuotient E (DerivativeValue E G m) α
        (iteratedFDeriv ℝ m (L ∘ (u : E → F))) z =
        Q (differenceQuotient E (DerivativeValue E F m) α
          (iteratedFDeriv ℝ m (u : E → F)) z) := by
      simp only [differenceQuotient, hcomp m le_rfl, map_smul, map_sub, Q,
        ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    rw [hc]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg _))

/-- Values of a bounded Hölder function can be mapped by any continuous
linear map, with the same differentiability order and Hölder exponent. -/
@[no_expose] def postcompHolder (L : F →L[ℝ] G) (u : BoundedHolder E F m α) :
    BoundedHolder E G m α :=
  ofBound (L ∘ (u : E → F)) (postcomp_bound L u).1 (‖L‖₊ * ‖u‖₊)
    (postcomp_bound L u).2.1 (postcomp_bound L u).2.2

@[simp] theorem coe_postcompHolder (L : F →L[ℝ] G) (u : BoundedHolder E F m α) :
    (postcompHolder L u : E → G) = L ∘ (u : E → F) :=
  coe_ofBound _ _ _ _ _

theorem norm_postcompHolder_le (L : F →L[ℝ] G) (u : BoundedHolder E F m α) :
    ‖postcompHolder L u‖ ≤ ‖L‖ * ‖u‖ :=
  norm_ofBound_le _ _ _ _ _

/-- Bounded linear postcomposition has operator norm at most the norm
of the map on values. -/
def postcompCLM (L : F →L[ℝ] G) : BoundedHolder E F m α →L[ℝ] BoundedHolder E G m α :=
  ({ toFun := postcompHolder L
     map_add' := by
       intro u v
       apply BoundedHolder.ext
       intro x
       simp only [coe_postcompHolder, BoundedHolder.add_apply, Function.comp_apply, map_add]
     map_smul' := by
       intro c u
       apply BoundedHolder.ext
       intro x
       simp only [coe_postcompHolder, BoundedHolder.smul_apply, Function.comp_apply, map_smul,
         RingHom.id_apply] } :
    BoundedHolder E F m α →ₗ[ℝ] BoundedHolder E G m α).mkContinuous ‖L‖
  (norm_postcompHolder_le L)

@[simp] theorem postcompCLM_apply (L : F →L[ℝ] G) (u : BoundedHolder E F m α) (x : E) :
    postcompCLM L u x = L (u x) := congrFun (coe_postcompHolder L u) x

theorem norm_postcompCLM_le (L : F →L[ℝ] G) :
    ‖(postcompCLM L : BoundedHolder E F m α →L[ℝ] BoundedHolder E G m α)‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_postcompHolder_le L)

/-- The actual directional derivative in a fixed source direction
as a bounded linear map between successive Hölder spaces. -/
def directionalCLM (v : E) : BoundedHolder E F (m+1) α →L[ℝ] BoundedHolder E F m α :=
  (postcompCLM (ContinuousLinearMap.apply ℝ F v)).comp fderivCLM

@[simp] theorem directionalCLM_apply (v : E) (u : BoundedHolder E F (m+1) α) (x : E) :
    directionalCLM v u x = fderiv ℝ (u : E → F) x v := by
  simp [directionalCLM]

theorem norm_directionalCLM_le (v : E) :
    ‖(directionalCLM v : BoundedHolder E F (m+1) α →L[ℝ] BoundedHolder E F m α)‖ ≤ ‖v‖ := by
  have hv : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun A => by
      rw [mul_comm]
      exact A.le_opNorm v)
  let P : BoundedHolder E (E →L[ℝ] F) m α →L[ℝ] BoundedHolder E F m α :=
    postcompCLM (ContinuousLinearMap.apply ℝ F v)
  let D : BoundedHolder E F (m+1) α →L[ℝ] BoundedHolder E (E →L[ℝ] F) m α := fderivCLM
  have hP : ‖P‖ ≤ ‖v‖ := (norm_postcompCLM_le _).trans hv
  have hD : ‖D‖ ≤ 1 := norm_fderivCLM_le
  change ‖P.comp D‖ ≤ ‖v‖
  calc
    _ ≤ ‖P‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖v‖ * 1 := mul_le_mul hP hD (norm_nonneg _) (norm_nonneg _)
    _ = ‖v‖ := mul_one _

end TruthMines.Core.Analysis.HolderSpaces.BoundedHolder
end
