/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import Mathlib.Tactic

/-! Local positive logarithms in the actual one-radius lift. A
smooth scalar positive envelope gives the correct germ at each
positive divided density, without requiring global positivity. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialLogCut (a x:ℝ):ℝ:=Real.smoothTransition ((x-a/4)/(a/4))

def radialLogArgument (a x:ℝ):ℝ:=
  radialLogCut a x*x+(1-radialLogCut a x)*a

theorem radialLogArgument_smooth (a:ℝ):ContDiff ℝ ∞ (radialLogArgument a):=by
  have hs:ContDiff ℝ ∞ (radialLogCut a):=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).mul contDiff_const)

theorem radialLogArgument_pos {a:ℝ}(ha:0<a)(x:ℝ):0<radialLogArgument a x:=by
  by_cases hx:x≤a/4
  · have h:(x-a/4)/(a/4)≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp [radialLogArgument,radialLogCut,Real.smoothTransition.zero_of_nonpos h,ha]
  · have hx':0<x:=by linarith
    have h0:0≤radialLogCut a x:=Real.smoothTransition.nonneg _
    have h1:radialLogCut a x≤1:=Real.smoothTransition.le_one _
    by_cases h:radialLogCut a x=0
    · simp [radialLogArgument,h,ha]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne h0 (Ne.symm h)) hx')
        (mul_nonneg (sub_nonneg.mpr h1) ha.le)

theorem radialLogArgument_eq {a x:ℝ}(ha:0<a)(hx:a/2≤x):
    radialLogArgument a x=x:=by
  have h:1≤(x-a/4)/(a/4):=(le_div_iff₀ (by positivity : 0<a/4)).2 (by linarith)
  simp [radialLogArgument,radialLogCut,Real.smoothTransition.one_of_one_le h]

def radialLogSubEnvelope (a:ℝ)(q v:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  Real.log (radialLogArgument a (q p))-v p

theorem radialLogSubEnvelope_smooth {a:ℝ}(ha:0<a){q v:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v):
    ContDiff ℝ ∞ (radialLogSubEnvelope a q v):=
  (((radialLogArgument_smooth a).comp qs).log
    (fun p=>(radialLogArgument_pos ha (q p)).ne')).sub vs

theorem radialLogSubEnvelope_even (a:ℝ){q v:OrbitPlane→ℝ}
    (qe:∀x y,q (-x,y)=q (x,y))(ve:∀x y,v (-x,y)=v (x,y)):
    ∀x y,radialLogSubEnvelope a q v (-x,y)=radialLogSubEnvelope a q v (x,y):=by
  intro x y
  simp only [radialLogSubEnvelope,qe,ve]

theorem radialLogSubEnvelope_germ {a:ℝ}(ha:0<a){q v:OrbitPlane→ℝ}
    (qc:Continuous q){p:OrbitPlane}(hp:a/2<q p):
    radialLogSubEnvelope a q v=ᶠ[𝓝 p] fun w=>Real.log (q w)-v w:=by
  filter_upwards [qc.continuousAt.tendsto.eventually (Ioi_mem_nhds hp)] with w hw
  unfold radialLogSubEnvelope
  rw [radialLogArgument_eq ha hw.le]

private theorem meridianDot1 (q f:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot 1 q f p=orbD 0 q p*orbD 0 f p+orbD 1 q p*orbD 1 f p:=by
  change (1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 f p)+orbD 1 q p*orbD 1 f p=_
  simp

/-- Actual local lifted first and second jets of log(q)-v on a
positive meridian. No globally positive q is postulated. -/
theorem lift3_local_logSub_trace {q v:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))
    (vs:ContDiff ℝ ∞ v)(ve:∀x y,v (-x,y)=v (x,y))
    {z:E₃}(hp:0<q (radialPoint z))(hr:0<(radialPoint z).1):
    let ell:=fun p=>Real.log (q p)-v p
    ContDiffAt ℝ ∞ (lift3 ell) z∧
    Δ (lift3 ell) z=flatRadialLaplacian true false ell (radialPoint z)∧
    (∑i:Fin 3,partialDeriv i (lift3 q) z*partialDeriv i (lift3 ell) z)=
      conformalDot 1 q ell (radialPoint z)∧
    partialDeriv 2 (lift3 ell) z=orbD 1 ell (radialPoint z)∧
    partialDeriv 2 (lift3 q) z=orbD 1 q (radialPoint z):=by
  let ell:=fun p=>Real.log (q p)-v p
  let p:=radialPoint z
  let e:=radialLogSubEnvelope (q p) q v
  have es:ContDiff ℝ ∞ e:=radialLogSubEnvelope_smooth hp qs vs
  have ee:=radialLogSubEnvelope_even (q p) qe ve
  have E:e=ᶠ[𝓝 p]ell:=radialLogSubEnvelope_germ hp qs.continuous (by linarith)
  have E3:lift3 e=ᶠ[𝓝 z]lift3 ell:=
    E.comp_tendsto radialPoint_continuous.continuousAt.tendsto
  have D(i:Fin 2):orbD i e p=orbD i ell p:=(orbD_eventuallyEq E i).eq_of_nhds
  have H(i:Fin 3):partialDeriv i (lift3 e) z=partialDeriv i (lift3 ell) z:=by
    unfold partialDeriv
    rw [E3.fderiv_eq]
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient es ee
  obtain ⟨h,_,_,hh⟩:=even_normal_derivative_quotient qs qe
  change ContDiffAt ℝ ∞ (lift3 ell) z∧_
  refine ⟨(lift3_smooth es ee).contDiffAt.congr_of_eventuallyEq E3.symm,?_,?_,?_,?_⟩
  · rw [←(InnerProductSpace.laplacian_congr_nhds E3).eq_of_nhds,
      ←flatLap_germ true false E,lift3_laplacian_regular es ee gs ge hg,
      regularLift3Trace_eq gs hg hr]
  · change (∑i:Fin 3,partialDeriv i (lift3 q) z*partialDeriv i (lift3 ell) z)=conformalDot 1 q ell p
    simp_rw [←H]
    rw [lift3_gradientDot_regular qs qe es ee,meridianDot1,D 0,D 1]
  · change partialDeriv 2 (lift3 ell) z=orbD 1 ell p
    rw [←H, lift3_partial_regular es hg]
    exact D 1
  · rw [lift3_partial_regular qs hh]
    rfl

/-- Lift a smooth even local lapse equation on a compact positive
meridian band, including radius zero by the genuine continuous
regular trace. The source has no remaining singular term. -/
theorem singleRadialLapse_lift3 {q ell Q T:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))
    (es:ContDiff ℝ ∞ ell)(ee:∀x y,ell (-x,y)=ell (x,y))
    (Qc:Continuous Q)(Tc:Continuous T)
    {X a b:ℝ}(hX:0<X)(hab:a<b)
    (hq:∀p∈Icc (0:ℝ) X×ˢIcc a b,0<q p)
    (hEq:∀p∈Ioo (0:ℝ) X×ˢIoo a b,
      flatRadialLaplacian true false ell p+conformalDot 1 q ell p/q p=-Q p/2+2*T p):
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc a b→
      0<lift3 q z∧
      Δ (lift3 ell) z+
        (∑i:Fin 3,partialDeriv i (lift3 q) z*partialDeriv i (lift3 ell) z)/lift3 q z=
          -Q (radialPoint z)/2+2*T (radialPoint z):=by
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient es ee
  let L:=fun p=>q p*regularLift3Trace ell g p+conformalDot 1 q ell p
  let R:=fun p=>q p*(-Q p/2+2*T p)
  have hdot:Continuous (conformalDot 1 q ell):=by
    change Continuous (fun p=>conformalDot 1 q ell p)
    simp_rw [meridianDot1]
    exact ((orbD_smooth qs 0).continuous.mul (orbD_smooth es 0).continuous).add
      ((orbD_smooth qs 1).continuous.mul (orbD_smooth es 1).continuous)
  have Lc:Continuous L:=(qs.continuous.mul (regularLift3Trace_continuous es gs)).add hdot
  have Rc:Continuous R:=qs.continuous.mul ((Qc.neg.div_const _).add (continuous_const.mul Tc))
  have H:Ioo (0:ℝ) X×ˢIoo a b⊆{p|L p=R p}:=by
    intro p hp
    have Hq:=hq p ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
    have H:=hEq p hp
    rw [regularLift3Trace_eq gs hg hp.1.1] at H
    change L p=R p
    dsimp [L,R]
    field_simp [Hq.ne'] at H
    linarith
  have HC:=closure_minimal H (isClosed_eq Lc Rc)
  rw [closure_prod_eq,closure_Ioo hX.ne,closure_Ioo hab.ne] at HC
  intro z hz hy
  have hp:radialPoint z∈Icc (0:ℝ) X×ˢIcc a b:=⟨⟨norm_nonneg _,hz⟩,hy⟩
  have hqp:=hq _ hp
  refine ⟨hqp,?_⟩
  rw [lift3_laplacian_regular es ee gs ge hg,lift3_gradientDot_regular qs qe es ee,
    ←meridianDot1]
  change regularLift3Trace ell g (radialPoint z)+conformalDot 1 q ell (radialPoint z)/q (radialPoint z)=_
  have H0:=HC hp
  change L (radialPoint z)=R (radialPoint z) at H0
  dsimp [L,R] at H0
  field_simp [hqp.ne']
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
