/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Averaging
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Affine pullback and averages of affine contractions -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.HolderSpaces

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pullback along an actual affine map. Its derivative jets have the
constant linear pullback in each slot. -/
theorem iteratedFDeriv_affine {m n : ℕ} {f : F → G} (hf : ContDiff ℝ m f)
    (hn : n ≤ m) (A : E →L[ℝ] F) (b : F) (x : E) :
    iteratedFDeriv ℝ n (fun y => f (A y+b)) x =
      (iteratedFDeriv ℝ n f (A x+b)).compContinuousLinearMap (fun _ => A) := by
  have h := A.iteratedFDeriv_comp_right
    (hf.comp (contDiff_id.add contDiff_const) : ContDiff ℝ m (fun y => f (y+b))) x
    (by exact_mod_cast hn)
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_right] using h

private theorem affine_comp_norm_le {n : ℕ} (A : E →L[ℝ] F) (hA : ‖A‖ ≤ 1)
    (M : F [×n]→L[ℝ] G) :
    ‖M.compContinuousLinearMap (fun _ => A)‖ ≤ ‖M‖ := by
  refine (M.norm_compContinuousLinearMap_le _).trans ?_
  have hprod : ∏ _ : Fin n, ‖A‖ ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin n, (1:ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hA)
      _ = 1 := by simp
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _)

/-- An affine contraction preserves a common bound on actual Hölder jets. -/
theorem HolderJetBoundsOn.affine {m : ℕ} {α : ℝ≥0} {C : ℝ} {f : F → G}
    (h : HolderJetBoundsOn m α C f univ) (hC : 0 ≤ C)
    (A : E →L[ℝ] F) (b : F) (hA : ‖A‖ ≤ 1) :
    HolderJetBoundsOn m α C (fun x => f (A x+b)) univ := by
  have hf : ContDiff ℝ m f := contDiff_iff_contDiffAt.2 fun x => h.smooth x (mem_univ _)
  refine ⟨fun x _ => (hf.comp (A.contDiff.add contDiff_const)).contDiffAt, ?_, ?_⟩
  · intro n hn x _
    rw [iteratedFDeriv_affine hf hn]
    exact (affine_comp_norm_le A hA _).trans (h.norm_le n hn _ (mem_univ _))
  · intro n hn x _ y _
    rw [iteratedFDeriv_affine hf hn, iteratedFDeriv_affine hf hn]
    let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
      (fun _ : Fin n => A)
    change ‖L (iteratedFDeriv ℝ n f (A x+b)) - L (iteratedFDeriv ℝ n f (A y+b))‖ ≤ _
    rw [← map_sub]
    refine (affine_comp_norm_le A hA _).trans ((h.norm_sub_le n hn _ (mem_univ _) _ (mem_univ _)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow dist_nonneg _ α.coe_nonneg
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))

variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  (μ : Measure T) [IsProbabilityMeasure μ] [CompleteSpace G]

omit [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] [CompleteSpace G] in
private theorem affineFamily_jet_continuous {m n : ℕ} {f : F → G} (hf : ContDiff ℝ m f)
    (hn : n ≤ m) {A : T → E →L[ℝ] F} {b : T → F} (hA : Continuous A) (hb : Continuous b)
    (x : E) : Continuous (fun t => iteratedFDeriv ℝ n (fun y => f (A t y+b t)) x) := by
  simp only [iteratedFDeriv_affine hf hn]
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin n => E) (fun _ : Fin n => F) G
  have hL : Continuous (fun t : T => L (fun _ => A t)) :=
    L.cont.comp (continuous_pi fun _ => hA)
  have hg : Continuous (fun t : T => iteratedFDeriv ℝ n f (A t x+b t)) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).comp
      ((hA.clm_apply continuous_const).add hb)
  exact hL.clm_apply hg

variable {m : ℕ} {α : ℝ≥0} {A : T → E →L[ℝ] F} {b : T → F}
  (hA : Continuous A) (hb : Continuous b) (hc : ∀ t, ‖A t‖ ≤ 1)
  (hα : 0 < α) (hα₁ : α ≤ 1)

include hA hb hc hα hα₁ in
theorem affineAverage_bounds (u : BoundedHolder F G m α) :
    HolderJetBoundsOn m α (2*‖u‖) (fun x => ∫ t, u (A t x+b t) ∂μ) univ := by
  apply averageFunction_bounds μ (by positivity) _ _ hα
  · intro t
    exact (HolderJetBoundsOn.ofBoundedHolder u hα₁).affine (by positivity) (A t) (b t) (hc t)
  · intro n hn x
    exact (affineFamily_jet_continuous u.contDiff hn hA hb x).aestronglyMeasurable

/-- The actual probability average of affine contractions on the source. -/
@[no_expose] def affineAverageHolder (u : BoundedHolder F G m α) :
    BoundedHolder E G m α :=
  BoundedHolder.ofFun _ ((affineAverage_bounds μ hA hb hc hα hα₁ u).hasBoundedHolder (by positivity))

@[simp] theorem affineAverageHolder_apply (u : BoundedHolder F G m α) (x : E) :
    affineAverageHolder μ hA hb hc hα hα₁ u x = ∫ t, u (A t x+b t) ∂μ :=
  congrFun (BoundedHolder.coe_ofFun _ _) x

theorem norm_affineAverageHolder_le (u : BoundedHolder F G m α) :
    ‖affineAverageHolder μ hA hb hc hα hα₁ u‖ ≤ 2*‖u‖ := by
  have h := affineAverage_bounds μ hA hb hc hα hα₁ u
  have he : (affineAverageHolder μ hA hb hc hα hα₁ u : E → G) =
      (fun x => ∫ t, u (A t x+b t) ∂μ) := funext (affineAverageHolder_apply μ hA hb hc hα hα₁ u)
  change ‖affineAverageHolder μ hA hb hc hα hα₁ u‖ ≤ ((2*‖u‖₊ : ℝ≥0):ℝ)
  apply (BoundedHolder.norm_le_iff _ (2*‖u‖₊)).2
  rw [he]
  constructor
  · intro n hn x
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm] using h.norm_le n hn x (mem_univ _)
  · apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    have hp : 0 < dist z.val.1 z.val.2 ^ (α:ℝ) :=
      Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
    unfold differenceQuotient
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).2
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm] using
      h.norm_sub_le m le_rfl z.val.1 (mem_univ _) z.val.2 (mem_univ _)

omit [CompleteSpace G] in
include hA hb in
private theorem affineValue_integrable (u : BoundedHolder F G m α) (x : E) :
    Integrable (fun t => u (A t x+b t)) μ :=
  (integrable_const (μ := μ) ‖u‖).mono'
    (u.contDiff.continuous.comp ((hA.clm_apply continuous_const).add hb)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _t => u.norm_apply_le _)

/-- Averaging affine contractions gives a bounded linear map between
the actual Hölder spaces, without averaging in their norm topology. -/
def affineAverageCLM : BoundedHolder F G m α →L[ℝ] BoundedHolder E G m α :=
  ({ toFun := affineAverageHolder μ hA hb hc hα hα₁
     map_add' := by
       intro u v
       ext x
       simp only [affineAverageHolder_apply, BoundedHolder.add_apply]
       exact integral_add (affineValue_integrable μ hA hb u x) (affineValue_integrable μ hA hb v x)
     map_smul' := by
       intro c u
       ext x
       simp only [affineAverageHolder_apply, BoundedHolder.smul_apply, RingHom.id_apply]
       exact integral_smul c _ } : BoundedHolder F G m α →ₗ[ℝ] BoundedHolder E G m α).mkContinuous 2
    (norm_affineAverageHolder_le μ hA hb hc hα hα₁)

@[simp] theorem affineAverageCLM_apply (u : BoundedHolder F G m α) (x : E) :
    affineAverageCLM μ hA hb hc hα hα₁ u x = ∫ t, u (A t x+b t) ∂μ :=
  affineAverageHolder_apply μ hA hb hc hα hα₁ u x

end TruthMines.Core.Analysis.HolderSpaces
end
