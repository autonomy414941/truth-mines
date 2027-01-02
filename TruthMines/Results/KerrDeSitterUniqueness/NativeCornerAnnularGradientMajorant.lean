/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnnularSplitGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnnularProjectedNewtonSplit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSectorLambdaEquation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSmoothTwistEnergyLifts
import Mathlib.Tactic

/-! Theorem F: actual annular Newton splitting followed by the
one-equation absorption at half the radius. The ordinary flat
weighted source is preserved in the center inverse convolution;
no global fifth-moment bound on the inverse-radius source is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem radialSigned_annular_gradient_center_majorant {M N B O:ℝ}
    (hM:0≤M)(hN:0≤N)(hB:0≤B)(hO:0≤O):
    ∃L≥0,∃b≥0,∀c:Euclidean 3,
      let P:=radialSignedFlatProjection 0
      let r:=‖P c‖
      let D:=ball (P c) (r/4)
      (0 < r) → (r ≤ 1) → ∀(Vp h:Euclidean 2→ℝ),
      Measurable Vp→Measurable h→(∀z,0≤Vp z)→(∀z,0≤h z)→
      (∃A≥0,∀z∈D,Vp z≤A∧h z≤A)→
      flatPotentialMomentThreeHalves Vp≤ENNReal.ofReal M→
      flatPotentialMomentFive h≤ENNReal.ofReal N→
      ∀f g:Euclidean 3→ℝ,ContDiffOn ℝ ∞ f (ball c (r/4))→
      ContDiffOn ℝ ∞ g (ball c (r/4))→
      (∀x∈ball c (r/4),∀y∈ball c (r/4),|f x-f y|≤O*r^(3/5:ℝ))→
      (∀x∈ball c (r/4),|g x|≤Vp (P x)+B+B*h (P x)/‖P x‖)→
      (∀x∈ball c (r/4),|Δ f x-g x|≤(4/r+h (P x))*‖fderiv ℝ f x‖)→
      let V:=D.indicator (fun z=>Vp z+B+B*h z/‖z‖)
      let I:=flatNewtonInverseConvolution r V (P c)
      I≠⊤∧‖fderiv ℝ f c‖≤L*r^(-(2/5):ℝ)+b*I.toReal:=by
  let P:=radialSignedFlatProjection 0
  obtain ⟨C,hC,hKer⟩:=radialSignedFlatProjection_kernel_bounds 0
  obtain ⟨W,hW,K,hK,Hsplit⟩:=projected_annular_cutoff_newton_split_with_center_majorant
    (p:=1) (by norm_num) (radialSignedFlatProjection_measurable 0)
    (radialSignedFlatProjection_dist_le 0) hC.le hM hN hB hKer
  let N':=max N K
  let O':=(O+2*W)*(2:ℝ)^(3/5:ℝ)
  have hN':0≤N':=hN.trans (le_max_left _ _)
  have hO':0≤O':=by dsimp[O'];positivity
  obtain ⟨J,hJ,Habs⟩:=euclidean_annular_split_gradient_bound
    (p:=1) (radialSignedFlatProjection_measurable 0) hC.le hN' (by norm_num : (0:ℝ)≤2) hO'
    (fun c s V hV=>by exact (hKer c s V hV).2)
  let b:=(euclideanSurfaceMass 3)⁻¹*C
  have hb:0≤b:=by dsimp[b];positivity [euclideanSurfaceMass_pos (n:=3) (by norm_num)]
  let L:=J*(1/2:ℝ)^(-(2/5):ℝ)
  have hL:0≤L:=by dsimp[L];positivity
  refine ⟨L,hL,b,hb,?_⟩
  intro c P' r D hr hr1 Vp h hVm hhm hV0 hh0 hBd hVp hHp f g hf hg hosc hsource hEq
  have hVM:(∫⁻ z in D,ENNReal.ofReal (Vp z)^(3/2:ℝ))≤ENNReal.ofReal M:=
    (setLIntegral_le_lintegral _ _).trans hVp
  have hHM:(∫⁻ z in D,ENNReal.ofReal (h z)^(5:ℝ))≤ENNReal.ofReal N:=
    (setLIntegral_le_lintegral _ _).trans hHp
  obtain ⟨src,hsrc,hSupp,hZero,hSrc,w0s,hLap,hVal,hCenter,G,hGm,hG0,hGzero,hGmom,hGrad⟩:=
    Hsplit c hr hr1 Vp h hVm hhm hV0 hh0 hBd hVM hHM g hg hsource
  let w0:=euclideanConvolution src (gamma 3)
  let f1:=fun z=>f z-w0 z
  let ρ:=r/2
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρ1:ρ≤1:=by dsimp[ρ];linarith
  have hsmall:ρ/4=r/8:=by dsimp[ρ];ring
  have hsub:ball c (r/8)⊆ball c (r/4):=ball_subset_ball (by linarith)
  have hf1:ContDiffOn ℝ ∞ f1 (ball c (ρ/4)):=by
    rw [hsmall]
    exact (hf.mono hsub).sub w0s.contDiffOn
  have hOeq:(O+2*W)*r^(3/5:ℝ)=O'*ρ^(3/5:ℝ):=by
    dsimp[O']
    rw [show r=ρ*2 from by dsimp[ρ];ring,Real.mul_rpow hρ.le (by norm_num)]
    ring
  have hf1osc(x:Euclidean 3)(hx:x∈ball c (ρ/4))(y:Euclidean 3)(hy:y∈ball c (ρ/4)):
      |f1 x-f1 y|≤O'*ρ^(3/5:ℝ):=by
    rw [hsmall] at hx hy
    have Hv:|w0 x-w0 y|≤2*W*r^(3/5:ℝ):=by
      calc
        _≤|w0 x|+|w0 y|:=abs_sub _ _
        _≤W*r^(3/5:ℝ)+W*r^(3/5:ℝ):=add_le_add (hVal x hx) (hVal y hy)
        _=_:=by ring
    change |f x-w0 x-(f y-w0 y)|≤_
    rw [show f x-w0 x-(f y-w0 y)=(f x-f y)-(w0 x-w0 y) from by ring]
    calc
      _≤|f x-f y|+|w0 x-w0 y|:=abs_sub _ _
      _≤O*r^(3/5:ℝ)+2*W*r^(3/5:ℝ):=add_le_add (hosc x (hsub hx) y (hsub hy)) Hv
      _=_:=by rw [←hOeq];ring
  have hfd(x:Euclidean 3)(hx:x∈ball c (r/8)):
      fderiv ℝ f x=fderiv ℝ f1 x+fderiv ℝ w0 x:=by
    have hDf:HasFDerivAt f (fderiv ℝ f x) x:=((hf.contDiffAt
      (isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp)).hasFDerivAt
    have hDw:HasFDerivAt w0 (fderiv ℝ w0 x) x:=(w0s.differentiable (by simp) x).hasFDerivAt
    have H:fderiv ℝ f1 x=fderiv ℝ f x-fderiv ℝ w0 x:=(hDf.sub hDw).fderiv
    rw [H,sub_add_cancel]
  have hDiffBound(x:Euclidean 3)(hx:x∈ball c (r/8)):
      ‖fderiv ℝ f x‖≤‖fderiv ℝ f1 x‖+‖fderiv ℝ w0 x‖:=by
    rw [hfd x hx]
    exact norm_add_le _ _
  have hF1Eq(x:Euclidean 3)(hx:x∈ball c (ρ/4)):
      |Δ f1 x|≤(2/ρ+h (P x))*(‖fderiv ℝ f1 x‖+‖fderiv ℝ w0 x‖):=by
    rw [hsmall] at hx
    have E:Δ f1 x=Δ f x-Δ w0 x:=
      ((hf.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).of_le (by simp)).laplacian_sub
        (w0s.contDiffAt.of_le (by simp))
    rw [E,hLap x hx]
    have hcoef:2/ρ=4/r:=by dsimp[ρ];ring
    rw [hcoef]
    exact (hEq x (hsub hx)).trans (mul_le_mul_of_nonneg_left (hDiffBound x hx)
      (add_nonneg (by positivity) (hh0 _)))
  have hGmom':flatPotentialMomentFive G≤ENNReal.ofReal N':=
    hGmom.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hHmom':flatPotentialMomentFive h≤ENNReal.ofReal N':=
    hHp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hJc:=Habs ρ hρ hρ1 c f1 w0 h G hf1 hf1osc hhm hGm hh0 hG0 hHmom' hGmom'
    (fun x hx=>hGrad x (hsmall ▸ hx)) hF1Eq
  have hJr:J*ρ^(-(2/5):ℝ)=L*r^(-(2/5):ℝ):=by
    dsimp[ρ,L]
    rw [show r/2=r*(1/2) from by ring,Real.mul_rpow hr.le (by norm_num)]
    ring
  rw [hJr] at hJc
  have hc:c∈ball c (r/8):=mem_ball_self (by positivity)
  exact ⟨hCenter.1,(hDiffBound c hc).trans (add_le_add hJc hCenter.2.2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
