/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticGradientTraceSmooth
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth local static current and its genuine divergence

The current extends smoothly where the distinguished eigenvalue is
positive, including the horizon. Germ equality and sign-invariance
allow the same current to be assembled from local unit eigenline
sections without a global orientation of that line. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

theorem staticWeightedEigenCurrent_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (nu : Fld) (ell : M → ℝ)
    (hnu : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (hell : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ ell U) (he : 0 < ell p) :
    ContMDiffAt I3 I3.tangent ∞ (T% (staticWeightedEigenCurrent S nu ell)) p := by
  let A := along S.cov nu nu
  let B := riemannianGrad S.g S.V
  let L := riemannianGrad S.g ell
  let d := NullOptics.expansion S.cov nu
  let g := S.g.pairField B nu
  let c := fun q => (2/3:ℝ) * S.V q / ell q
  let w := fun q => ell q ^ (2/3:ℝ)
  have hn := (hnu p hp).contMDiffAt (hU.mem_nhds hp)
  have hl := (hell p hp).contMDiffAt (hU.mem_nhds hp)
  have hA : ContMDiffAt I3 I3.tangent ∞ (T% A) p :=
    (CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU nu nu hnu hnu p hp).contMDiffAt
      (hU.mem_nhds hp)
  have hB : ContMDiffAt I3 I3.tangent ∞ (T% B) p := S.gradV_smooth p
  have hL : ContMDiffAt I3 I3.tangent ∞ (T% L) p := staticGrad_smoothAt S.g ell hl
  have hd : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ d p :=
    (staticExpansion_smoothOn S hU nu hnu p hp).contMDiffAt (hU.mem_nhds hp)
  have hg : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ g p :=
    (Bundle.contMDiffAt_section p).mp ((S.g.smooth_form p).clm_bundle_apply₂ hB hn)
  have hw : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ w p :=
    (Real.contDiffAt_rpow_const_of_ne (p := (2/3:ℝ)) he.ne').comp_contMDiffAt hl
  have hi : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (ell q)⁻¹) p :=
    (contDiffAt_inv ℝ he.ne').comp_contMDiffAt hl
  have hc : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ c p := by
    have hc' : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ ((fun _ : M => (2/3:ℝ)) •
        (S.V • (fun q => (ell q)⁻¹))) p :=
      (show ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun _ : M => (2/3:ℝ)) p from contMDiffAt_const).smul
        ((S.V_smooth p).smul hi)
    apply hc'.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro q
    change (2/3:ℝ) * S.V q / ell q = (2/3:ℝ) * (S.V q * (ell q)⁻¹)
    rw [div_eq_mul_inv, mul_assoc]
  change ContMDiffAt I3 I3.tangent ∞
    (T% (w • (S.V • (d • nu - A) + (B - g • nu) + c • L))) p
  have h₁ := (S.V_smooth p).smul_section ((hd.smul_section hn).sub_section hA)
  have h₂ := hB.sub_section (hg.smul_section hn)
  exact hw.smul_section ((h₁.add_section h₂).add_section (hc.smul_section hL))

theorem staticWeightedEigenCurrent_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) (nu : Fld) (ell : M → ℝ)
    (hnu : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (hell : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ ell U) (he : ∀ p ∈ U, 0 < ell p) :
    ContMDiffOn I3 I3.tangent ∞ (T% (staticWeightedEigenCurrent S nu ell)) U :=
  fun p hp => (staticWeightedEigenCurrent_smoothAt S hU hp nu ell hnu hell
    (he p hp)).contMDiffWithinAt

/-- Germ equality for the actual covariant trace. -/
theorem staticExpansion_congr_germ (S : CompactOrientedStaticDeSitterTriple M)
    (X Y : Fld) {p : M} (hX : MDifferentiableAt I3 I3.tangent (T% X) p)
    (hY : MDifferentiableAt I3 I3.tangent (T% Y) p) (he : X =ᶠ[𝓝 p] Y) :
    NullOptics.expansion S.cov X p = NullOptics.expansion S.cov Y p := by
  unfold NullOptics.expansion
  rw [S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq hX hY Filter.univ_mem he]

/-- Germ equality for the actual local current. -/
theorem staticWeightedEigenCurrent_congr_germ (S : CompactOrientedStaticDeSitterTriple M)
    (X Y : Fld) (ell : M → ℝ) {p : M} (hX : MDifferentiableAt I3 I3.tangent (T% X) p)
    (hY : MDifferentiableAt I3 I3.tangent (T% Y) p) (he : X =ᶠ[𝓝 p] Y) :
    staticWeightedEigenCurrent S X ell p = staticWeightedEigenCurrent S Y ell p := by
  have hD := S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq hX hY Filter.univ_mem he
  have h0 := he.eq_of_nhds
  unfold staticWeightedEigenCurrent
  rw [staticExpansion_congr_germ S X Y hX hY he, hD, h0]

theorem staticWeightedEigenCurrent_congr_sign_germ (S : CompactOrientedStaticDeSitterTriple M)
    (X Y : Fld) (ell : M → ℝ) {p : M} (hX : MDifferentiableAt I3 I3.tangent (T% X) p)
    (hY : MDifferentiableAt I3 I3.tangent (T% Y) p)
    (he : X =ᶠ[𝓝 p] Y ∨ X =ᶠ[𝓝 p] -Y) :
    staticWeightedEigenCurrent S X ell p = staticWeightedEigenCurrent S Y ell p := by
  rcases he with he | he
  · exact staticWeightedEigenCurrent_congr_germ S X Y ell hX hY he
  · have hneg : MDifferentiableAt I3 I3.tangent (T% (-Y)) p := by
      have heq : -Y = (fun _ : M => (-1:ℝ)) • Y := by
        funext q
        change -Y q = (-1:ℝ) • Y q
        simp
      rw [heq]
      exact mdifferentiableAt_const.smul_section hY
    exact (staticWeightedEigenCurrent_congr_germ S X (-Y) ell hX hneg he).trans
      (staticWeightedEigenCurrent_neg S Y ell p hY)

/-- Constant scalar multiples commute with the actual connection trace. -/
theorem staticExpansion_const_smul (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) {p : M} (hX : MDifferentiableAt I3 I3.tangent (T% X) p) (c : ℝ) :
    NullOptics.expansion S.cov ((fun _ : M => c) • X) p =
      c * NullOptics.expansion S.cov X p := by
  unfold NullOptics.expansion
  rw [S.cov.isCovariantDerivativeOnUniv.leibniz hX mdifferentiableAt_const]
  simp [mvfderiv_const, smul_eq_mul]

namespace StaticWeylFrame
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
  (F : StaticWeylFrame S U)

/-- The actual intrinsic divergence of the sign-even weighted current.
The eigenframe is needed only locally; the factors are all explicit
and nonnegative at an ordered positive-lapse frame. -/
theorem eigenCurrent_divergence (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) :
    NullOptics.expansion S.cov (staticWeightedEigenCurrent S (F.e 0) (F.ell 0)) p =
      S.V p * F.gapWeight p / 3 * (2*(F.ell 1 p-F.ell 2 p)^2 +
        2*(F.ell 0 p-F.ell 1 p)*(F.ell 0 p-F.ell 2 p)/(3*F.ell 0 p)*F.xiGapSquare p) := by
  let J := staticWeightedEigenCurrent S (F.e 0) (F.ell 0)
  let X := S.V • F.frameField F.xiCurrent
  let c := fun _ : M => -(1/3:ℝ)
  have hJ : MDifferentiableAt I3 I3.tangent (T% J) p :=
    (staticWeightedEigenCurrent_smoothAt S hU hp _ _ (F.smooth 0)
      (F.ell_smooth hU 0) he).mdifferentiableAt (by simp)
  have hX : MDifferentiableAt I3 I3.tangent (T% X) p :=
    ((S.V_smooth p).mdifferentiableAt (by simp)).smul_section
      (F.frameField_mdifferentiableAt hU hp _ (F.xiCurrent_md hU hp hV he))
  have hcX : MDifferentiableAt I3 I3.tangent (T% (c • X)) p :=
    mdifferentiableAt_const.smul_section hX
  have hpos := ((F.ell_smooth hU 0 p hp).contMDiffAt (hU.mem_nhds hp)).continuousAt
  have heq : J =ᶠ[𝓝 p] c • X := by
    filter_upwards [hU.mem_nhds hp, S.V_smooth.continuous.continuousAt.eventually
      (Ioi_mem_nhds hV), hpos.eventually (Ioi_mem_nhds he)] with q hq hv he'
    exact F.current_eq_xi hU hq hv he'
  change NullOptics.expansion S.cov J p = _
  rw [staticExpansion_congr_germ S J (c • X) hJ hcX heq,
    staticExpansion_const_smul S X hX, show NullOptics.expansion S.cov X p =
      NullOptics.expansion S.cov (S.V • F.frameField F.xiCurrent) p from rfl,
    F.xi_current_divergence hU hp hV he]
  ring

theorem eigenCurrent_divergence_nonneg (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p)
    (h01 : F.ell 1 p ≤ F.ell 0 p) (h02 : F.ell 2 p ≤ F.ell 0 p) :
    0 ≤ NullOptics.expansion S.cov (staticWeightedEigenCurrent S (F.e 0) (F.ell 0)) p := by
  rw [F.eigenCurrent_divergence hU hp hV he]
  have hW : 0 < F.gapWeight p := Real.rpow_pos_of_pos he _
  have hS : 0 ≤ F.xiGapSquare p := by unfold xiGapSquare; positivity
  positivity

theorem eigenCurrent_divergence_pos (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p)
    (h01 : F.ell 1 p ≤ F.ell 0 p) (h02 : F.ell 2 p < F.ell 1 p) :
    0 < NullOptics.expansion S.cov (staticWeightedEigenCurrent S (F.e 0) (F.ell 0)) p := by
  rw [F.eigenCurrent_divergence hU hp hV he]
  have hW : 0 < F.gapWeight p := Real.rpow_pos_of_pos he _
  have hS : 0 ≤ F.xiGapSquare p := by unfold xiGapSquare; positivity
  have hgap : 0 < F.ell 1 p - F.ell 2 p := sub_pos.mpr h02
  have hgap₀ : 0 ≤ F.ell 0 p - F.ell 2 p := sub_nonneg.mpr (h02.le.trans h01)
  positivity

end StaticWeylFrame
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
