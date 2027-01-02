/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarLogFundamental
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialC1
import Mathlib.Tactic

/-! # Actual smooth compact-source Newton potentials

Differentiating against the compact smooth source avoids any false
smoothness requirement on a sharply truncated singular kernel.
The compact-test fundamental-solution identities give the literal
pointwise Poisson equations for the smooth convolutions.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem smooth_compact_newton_potential {n:ℕ}(hn:3≤n)
    (f:Euclidean n→ℝ)(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):
    let u:=euclideanConvolution f (gamma n)
    ContDiff ℝ ∞ u ∧ (∀x,Δ u x=f x) ∧
      fderiv ℝ u=euclideanConvolution f (fderiv ℝ (gamma n)) ∧
      (∀x,Integrable (fun y=>f y • gamma n (x-y))) ∧
      (∀x,Integrable (fun y=>f y • fderiv ℝ (gamma n) (x-y))):=by
  let p:ℝ:=n+1
  let q:ℝ:=(n+1)/(n:ℝ)
  have hn0:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have hp:(n:ℝ)<p:=by dsimp[p];linarith
  have hpq:p.HolderConjugate q:=by
    rw [Real.holderConjugate_iff]
    constructor
    · dsimp[p];linarith
    · dsimp[p,q];field_simp;ring
  have hLp:MemLp f (ENNReal.ofReal p) volume:=hf.continuous.memLp_of_hasCompactSupport hc
  have hI:Integrable f:=hf.continuous.integrable_of_hasCompactSupport hc
  have H:=gamma_convolution_C1 hn hp hpq hLp hI
  have hΓ:=gamma_locallyIntegrable hn
  have hs:ContDiff ℝ ∞ (euclideanConvolution f (gamma n)):=by
    rw [euclideanConvolution_scalar_swap]
    exact euclideanConvolution_smooth hΓ hf hc
  refine ⟨hs,?_,H.2.2.2,H.1,H.2.1⟩
  intro x
  rw [euclideanConvolution_scalar_swap,euclideanConvolution_laplacian hΓ hf hc]
  let φ:=fun y:Euclidean n=>f (x-y)
  have hφ:ContDiff ℝ ∞ φ:=hf.comp (contDiff_const.sub contDiff_id)
  have hφc:HasCompactSupport φ:=hc.comp_homeomorph (Homeomorph.subLeft x)
  have h:=gamma_distribution_identity hn φ hφ hφc
  unfold euclideanConvolution
  change (∫ y,gamma n y*Δ f (x-y))=f x
  simpa only [show ∀y:Euclidean n,Δ φ y=Δ f (x-y) from
    fun y=>euclidean_laplacian_reflect_translate hf x y,φ,sub_zero] using h.2

theorem planar_smooth_compact_newton_potential {R:ℝ}(hR:0<R)
    (f:Plane→ℝ)(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):
    let u:=euclideanConvolution f (planarGamma R)
    ContDiff ℝ ∞ u ∧ (∀x,Δ u x=f x) ∧
      (∀i:Fin 2,partialDeriv i u=euclideanConvolution f (planarGammaPartial i)) ∧
      (∀x,Integrable (fun y=>f y*planarGamma R (x-y))) ∧
      (∀i:Fin 2,∀x,Integrable (fun y=>f y*planarGammaPartial i (x-y))):=by
  let u:=euclideanConvolution f (planarGamma R)
  have hΓ:=planarGamma_locallyIntegrable hR
  have he:u=euclideanConvolution (planarGamma R) f:=euclideanConvolution_scalar_swap _ _
  have hs:ContDiff ℝ ∞ u:=he ▸ euclideanConvolution_smooth hΓ hf hc
  refine ⟨hs,?_,?_,?_,?_⟩
  · intro x
    change Δ u x=f x
    rw [he,euclideanConvolution_laplacian hΓ hf hc]
    let φ:=fun y:Plane=>f (x-y)
    have hφ:ContDiff ℝ ∞ φ:=hf.comp (contDiff_const.sub contDiff_id)
    have hφc:HasCompactSupport φ:=hc.comp_homeomorph (Homeomorph.subLeft x)
    have H:=planarGamma_distribution_identity hR φ hφ hφc
    change (∫y,planarGamma R y*Δ f (x-y))=f x
    simpa only [show ∀y:Plane,Δ φ y=Δ f (x-y) from
      fun y=>euclidean_laplacian_reflect_translate hf x y,φ,sub_zero] using H.2
  · intro i
    funext x
    let φ:=fun y:Plane=>f (x-y)
    have hφ:ContDiff ℝ ∞ φ:=hf.comp (contDiff_const.sub contDiff_id)
    have hφc:HasCompactSupport φ:=hc.comp_homeomorph (Homeomorph.subLeft x)
    have H:=planarGamma_partial_distribution_identity hR φ hφ hφc i
    have hP:partialDeriv i φ=fun y=> -partialDeriv i f (x-y):=
      funext fun y=>partialDeriv_comp_sub_left x y (hf.differentiable (by simp) _)
    unfold partialDeriv
    change (fderiv ℝ u x) (stdBasis i)=euclideanConvolution f (planarGammaPartial i) x
    rw [he,euclideanConvolution_fderiv hΓ hf hc,euclideanConvolution]
    have hI:=euclideanConvolution_integrable hΓ
      (hf.continuous_fderiv (by simp)) (hc.fderiv ℝ) x
    rw [ContinuousLinearMap.integral_apply hI]
    simp only [smul_apply,smul_eq_mul]
    change (∫ y,planarGamma R y*partialDeriv i f (x-y))=
      euclideanConvolution f (planarGammaPartial i) x
    rw [euclideanConvolution_scalar_swap]
    change _=∫y,planarGammaPartial i y*f (x-y)
    rw [hP] at H
    simp_rw [mul_neg,integral_neg] at H
    exact neg_injective H.2
  · intro x
    have hI:=euclideanConvolution_integrable hΓ hf.continuous hc x
    have hmp:MeasurePreserving (fun y:Plane=>x-y) volume volume:=
      (volume:Measure Plane).measurePreserving_sub_left x
    have H:Integrable (fun y=>f y*planarGamma R (x-y)):=by
      apply (hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding).1
      simpa [Function.comp_def,sub_sub_cancel,mul_comm,smul_eq_mul] using hI
    exact H
  · intro i x
    let φ:=fun y:Plane=>f (x-y)
    have H:=planarGamma_partial_distribution_identity hR φ (hf.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft x)) i
    have hmp:MeasurePreserving (fun y:Plane=>x-y) volume volume:=
      (volume:Measure Plane).measurePreserving_sub_left x
    apply (hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding).1
    simpa [φ,Function.comp_def,sub_sub_cancel,mul_comm] using H.1

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
