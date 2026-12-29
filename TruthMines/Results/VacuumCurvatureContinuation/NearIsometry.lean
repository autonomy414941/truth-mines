module

public import TruthMines.Results.VacuumCurvatureContinuation.Width
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Two-point estimates in the approximate Minkowski coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d T : ℝ} {q : V} (c : Setup g E R Λ M r)

variable {c} {A : ℝ} (w : c.Width A T)

include w

theorem Width.aux_rate (hd : dilation r d) (hq : q ∈ wedge T r) :
    DifferentiableAt ℝ (auxiliary g E A ∘ c.patch d) q ∧
    ‖fderiv ℝ (auxiliary g E A ∘ c.patch d) q - diag d‖ ≤ 1/8 := by
  obtain ⟨hs,hb⟩ := auxiliary_control c.ctrl w.old w.cut (w.inner hd hq)
  have hf := hs.differentiableAt one_ne_zero
  have hg := (c.patch_smooth hd (w.full hq)).differentiableAt (by simp)
  refine ⟨hf.comp q hg,?_⟩
  rw [fderiv_comp q hf hg]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (jac g E (c.patch d) q) _).trans ?_
  have hh := (w.close hd hq).trans w.slope
  unfold jac at *
  rw [← ContinuousLinearMap.sub_comp]
  have h₁ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hb (w.rate hd hq) (norm_nonneg _) ((norm_nonneg _).trans hb))
  exact (add_le_add (h₁.trans w.error) hh).trans (by norm_num)

theorem Width.chord (hd : dilation r d) {p : V} (hp : p ∈ wedge T r) (hq : q ∈ wedge T r) :
    ‖auxiliary g E A (c.patch d q) - auxiliary g E A (c.patch d p) - diag d (q-p)‖ ≤
      1/8*‖q-p‖ :=
  (wedge_convex T r).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hx => (w.aux_rate hd hx).1) (fun _ hx => (w.aux_rate hd hx).2) hp hq

theorem Width.apart (hd : dilation r d) {p : V} (hp : p ∈ wedge T r) (hq : q ∈ wedge T r) :
    7/8*‖q-p‖ ≤ ‖auxiliary g E A (c.patch d q) - auxiliary g E A (c.patch d p)‖ := by
  have h := norm_sub_norm_le (diag d (q-p))
    (auxiliary g E A (c.patch d q) - auxiliary g E A (c.patch d p))
  rw [norm_sub_rev (diag d (q-p))] at h
  linarith [w.chord hd hp hq,(diag_norm c.size.pos c.size.one hd (q-p)).1]

theorem Width.apart_time (hd : dilation r d) {p : V} (hp : p ∈ wedge T r)
    (hq : q ∈ wedge T r) (he : q 0 = p 0) :
    |(auxiliary g E A (c.patch d q) - auxiliary g E A (c.patch d p)) 0| ≤ 1/8*‖q-p‖ := by
  have h := (time_le _).trans (w.chord hd hp hq)
  have ht : diag d (q-p) 0 = 0 := by
    rw [diag_eq]
    change q 0 - p 0 = 0
    exact sub_eq_zero.mpr he
  simpa only [PiLp.sub_apply,ht,sub_zero] using h

theorem Width.change (hd : dilation r d) : Change (wedge T r) (c.patch d) where
  opens := wedge_open T r
  inj := by
    intro p hp q hq he
    have h := w.apart hd hp hq
    rw [he,sub_self,norm_zero] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith : ‖q-p‖ ≤ 0))).symm
  smooth := fun _ hq => c.patch_smooth hd (w.full hq)
  regular := by
    intro q hq x y he
    have hz : jac g E (c.patch d) q (x-y) = 0 := by
      rw [jac,ContinuousLinearMap.comp_apply,map_sub,he,sub_self,map_zero]
    have hh := w.limit hd hq (x-y)
    rw [hz,zero_sub,norm_neg] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (by linarith [(diag_norm c.size.pos c.size.one hd (x-y)).1]))

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
