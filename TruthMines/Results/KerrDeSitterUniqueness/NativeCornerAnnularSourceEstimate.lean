/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAnnularGradientMajorant
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularCoupledSourceAlgebra
import Mathlib.Tactic

/-! Actual one-radius sector source bounds: the remaining
coordinate is comparable to the annular radius, and the density
drift is the genuine logarithmic derivative. The singular source
is carried only inside the local Newton integral. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem sector_partial_abs_le_norm (f:Euclidean 3→ℝ)(z:Euclidean 3)(i:Fin 3):
    |partialDeriv i f z|≤‖fderiv ℝ f z‖:=by
  rw [←Real.norm_eq_abs,partialDeriv]
  exact ((fderiv ℝ f z).le_opNorm (stdBasis i)).trans_eq (by rw [norm_stdBasis,mul_one])

theorem radialSigned_annular_gradient_of_sector_equation {M N Tcap O:ℝ}
    (hM:0≤M)(hN:0≤N)(_hTcap:0≤Tcap)(hO:0≤O):
    let B:=max (2*Tcap) 5
    ∃L≥0,∃b≥0,∀c:Euclidean 3,
      let P:=radialSignedFlatProjection 0
      let r:=‖P c‖
      let D:=ball (P c) (r/4)
      (0<r)→(r≤1)→∀(Vp h:Euclidean 2→ℝ),
      Measurable Vp→Measurable h→(∀z,0≤Vp z)→(∀z,0≤h z)→
      (∃A≥0,∀z∈D,Vp z≤A∧h z≤A)→
      flatPotentialMomentThreeHalves Vp≤ENNReal.ofReal M→
      flatPotentialMomentFive h≤ENNReal.ofReal N→
      ∀(q f Q T:Euclidean 3→ℝ)(sgn:ℝ),|sgn|≤1→
      ContDiff ℝ ∞ q→ContDiffOn ℝ ∞ f (ball c (r/4))→
      ContDiff ℝ ∞ Q→ContDiff ℝ ∞ T→
      (∀x∈ball c (r/4),∀y∈ball c (r/4),|f x-f y|≤O*r^(3/5:ℝ))→
      (∀x∈ball c (r/4),0<q x∧r/4≤x 2∧0<‖P x‖∧‖P x‖≤5*r/4∧
        0≤Q x∧Q x≤Vp (P x)∧|T x|≤Tcap∧‖fderiv ℝ q x‖/q x≤h (P x))→
      (∀x∈ball c (r/4),Δ f x=cornerSectorEquationRHS sgn q f Q T x)→
      let V:=D.indicator (fun z=>Vp z+B+B*h z/‖z‖)
      let I:=flatNewtonInverseConvolution r V (P c)
      I≠⊤∧‖fderiv ℝ f c‖≤L*r^(-(2/5):ℝ)+b*I.toReal:=by
  let B:=max (2*Tcap) 5
  have hB:0≤B:=(by norm_num : (0:ℝ)≤5).trans (le_max_right _ _)
  obtain ⟨L,hL,b,hb,H⟩:=radialSigned_annular_gradient_center_majorant hM hN hB hO
  refine ⟨L,hL,b,hb,?_⟩
  intro c P r D hr hr1 Vp h hVm hhm hV0 hh0 hBd hMv hNh q f Q T sgn hs qs fs Qs Ts hosc hdata hEq
  let g:=fun x:Euclidean 3=>-Q x/2+sgn*2*T x-partialDeriv 2 q x/(x 2*q x)
  have hp(x:Euclidean 3)(hx:x∈ball c (r/4)):0<x 2:=(by positivity : 0<r/4).trans_le (hdata x hx).2.1
  have hgs:ContDiffOn ℝ ∞ g (ball c (r/4)):=by
    have hP:ContDiff ℝ ∞ (partialDeriv 2 q):=
      (qs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have hCoord:ContDiff ℝ ∞ (fun x:Euclidean 3=>x 2):=
      (show ContDiff ℝ ∞ ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)):Euclidean 3→ℝ) from (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).contDiff)
    exact (((Qs.neg.div_const _).add (contDiff_const.mul Ts)).contDiffOn).sub
      (hP.contDiffOn.div (hCoord.mul qs).contDiffOn
        (fun x hx=>mul_ne_zero (hp x hx).ne' (hdata x hx).1.ne'))
  have hG(x:Euclidean 3)(hx:x∈ball c (r/4)):
      |g x|≤Vp (P x)+B+B*h (P x)/‖P x‖:=by
    obtain ⟨hq,hx2,hpn,hpmax,hQ0,hQ,hT,hDq⟩:=hdata x hx
    have hxpos:=hp x hx
    have hK:2*Tcap≤B:=le_max_left _ _
    have h5:5≤B:=le_max_right _ _
    have hQ':|Q x/2|≤Vp (P x):=by rw [abs_div,abs_of_nonneg hQ0,abs_of_nonneg (by norm_num : 0≤(2:ℝ))];linarith
    have hT':|sgn*2*T x|≤B:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      calc
        _≤(1*2)*Tcap:=mul_le_mul (mul_le_mul_of_nonneg_right hs (by norm_num)) hT (abs_nonneg _) (by positivity)
        _≤B:=by linarith
    have hinv:(x 2)⁻¹≤B/‖P x‖:=by
      apply (le_div_iff₀ hpn).2
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hxpos).2
      have H0:5*(r/4)≤B*(x 2):=mul_le_mul h5 hx2 (by positivity) hB
      linarith
    have hpart:|partialDeriv 2 q x|/q x≤h (P x):=
      (div_le_div_of_nonneg_right (sector_partial_abs_le_norm q x 2) hq.le).trans hDq
    have hsub:|partialDeriv 2 q x/(x 2*q x)|≤B*h (P x)/‖P x‖:=by
      rw [abs_div,abs_of_pos (mul_pos hxpos hq)]
      calc
        _=(|partialDeriv 2 q x|/q x)*(x 2)⁻¹:=by field_simp
        _≤h (P x)*(B/‖P x‖):=mul_le_mul hpart hinv (inv_nonneg.mpr hxpos.le) (hh0 _)
        _=_:=by ring
    change |-Q x/2+sgn*2*T x-partialDeriv 2 q x/(x 2*q x)|≤_
    calc
      _≤|-Q x/2+sgn*2*T x|+|partialDeriv 2 q x/(x 2*q x)|:=abs_sub _ _
      _≤(|-Q x/2|+|sgn*2*T x|)+|partialDeriv 2 q x/(x 2*q x)|:=
        add_le_add (abs_add_le _ _) le_rfl
      _≤_:=by rw [neg_div,abs_neg];exact add_le_add (add_le_add hQ' hT') hsub
  have hDrift(x:Euclidean 3)(hx:x∈ball c (r/4)):
      |Δ f x-g x|≤(4/r+h (P x))*‖fderiv ℝ f x‖:=by
    obtain ⟨hq,hx2,hpn,hpmax,hQ0,hQ,hT,hDq⟩:=hdata x hx
    have hxpos:=hp x hx
    have hi:(x 2)⁻¹≤4/r:=by
      apply (le_div_iff₀ hr).2
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hxpos).2
      linarith
    have hdot:|angularEuclideanDot q f x/q x|≤h (P x)*‖fderiv ℝ f x‖:=by
      rw [abs_div,abs_of_pos hq]
      calc
        _≤(‖fderiv ℝ q x‖*‖fderiv ℝ f x‖)/q x:=
          div_le_div_of_nonneg_right (angularEuclideanDot_abs_le q f x) hq.le
        _=(‖fderiv ℝ q x‖/q x)*‖fderiv ℝ f x‖:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hDq (norm_nonneg _)
    have hpF:|(x 2)⁻¹*partialDeriv 2 f x|≤(4/r)*‖fderiv ℝ f x‖:=by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hxpos.le)]
      exact mul_le_mul hi (sector_partial_abs_le_norm f x 2) (abs_nonneg _) (by positivity)
    have E:Δ f x-g x= -(angularEuclideanDot q f x/q x)-(x 2)⁻¹*partialDeriv 2 f x:=by
      rw [hEq x hx]
      unfold cornerSectorEquationRHS g
      ring
    rw [E]
    calc
      _≤|-(angularEuclideanDot q f x/q x)|+|(x 2)⁻¹*partialDeriv 2 f x|:=abs_sub _ _
      _≤h (P x)*‖fderiv ℝ f x‖+(4/r)*‖fderiv ℝ f x‖:=by rw [abs_neg];exact add_le_add hdot hpF
      _=_:=by ring
  exact H c hr hr1 Vp h hVm hhm hV0 hh0 hBd hMv hNh f g fs hgs hosc hG hDrift

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
