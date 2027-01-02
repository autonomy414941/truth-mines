/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalRegularEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralIdentity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import all TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
import Mathlib.Tactic

/-! The actual corner regular axial logarithm on the two-plus-two
radial lift. The auxiliary sine quotient is changed only outside
a fixed neighborhood of the physical corner, so the smooth
whole-space extension is not an assertion about distant rods.
The product equation extends continuously to both radial axes. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def cornerSineCut (x:ℝ):ℝ:=Real.smoothTransition (2*(1-4*x^2))

def cornerPositiveSineRatio (x:ℝ):ℝ:=
  cornerSineCut x*sineRatio x+(1-cornerSineCut x)

theorem cornerPositiveSineRatio_smooth:ContDiff ℝ ∞ cornerPositiveSineRatio:=by
  have H:ContDiff ℝ ∞ cornerSineCut:=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))
  exact (H.mul sineRatio_smooth).add (contDiff_const.sub H)

theorem cornerPositiveSineRatio_even (x:ℝ):
    cornerPositiveSineRatio (-x)=cornerPositiveSineRatio x:=by
  simp [cornerPositiveSineRatio,cornerSineCut,sineRatio_even]

theorem cornerPositiveSineRatio_eq {x:ℝ}(hx:|x|≤1/4):
    cornerPositiveSineRatio x=sineRatio x:=by
  have h1:x≤1/4:=(abs_le.mp hx).2
  have h2:-(1/4:ℝ)≤x:=(abs_le.mp hx).1
  have h:1≤2*(1-4*x^2):=by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  simp [cornerPositiveSineRatio,cornerSineCut,Real.smoothTransition.one_of_one_le h]

theorem cornerPositiveSineRatio_pos (x:ℝ):0<cornerPositiveSineRatio x:=by
  by_cases hx:|x|<1/2
  · have h:0<sineRatio x:=by
      have H:|x|∈Ico (0:ℝ) Real.pi:=⟨abs_nonneg _,hx.trans (by linarith [Real.pi_gt_three])⟩
      rcases le_or_gt 0 x with hx0|hx0
      · apply sineRatio_pos
        rwa [abs_of_nonneg hx0] at H
      · rw [←sineRatio_even]
        apply sineRatio_pos
        rwa [abs_of_neg hx0] at H
    have h0:=Real.smoothTransition.nonneg (2*(1-4*x^2))
    have h1:=Real.smoothTransition.le_one (2*(1-4*x^2))
    unfold cornerPositiveSineRatio cornerSineCut
    rcases eq_or_lt_of_le h0 with he|hp
    · rw [←he];norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos hp h) (sub_nonneg.mpr h1)
  · have h2:(1/2:ℝ)≤|x|:=le_of_not_gt hx
    have h:2*(1-4*x^2)≤0:=by
      have H: (1/2:ℝ)^2≤|x|^2:=pow_le_pow_left₀ (by norm_num) h2 2
      rw [sq_abs] at H
      linarith
    simp [cornerPositiveSineRatio,cornerSineCut,Real.smoothTransition.zero_of_nonpos h]

def cornerPhysicalVLog (S:Space)(right north:Bool)(p:OrbitPlane):ℝ:=
  Real.log (cornerPositiveSineRatio p.2*S.v₀ (cornerPhysicalOrbit S right north p))

theorem cornerPhysicalVLog_smooth (S:Space)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalVLog S right north):=
  ((cornerPositiveSineRatio_smooth.comp contDiff_snd).mul
    (S.v₀_smooth.comp (cornerPhysicalOrbit_smooth S right north))).log
    (fun p=>(mul_pos (cornerPositiveSineRatio_pos p.2) (vProfile_pos S _)).ne')

theorem cornerPhysicalVLog_even (S:Space)(right north:Bool):
    DoublyEven (cornerPhysicalVLog S right north):=by
  constructor
  · intro x y
    simp [cornerPhysicalVLog,cornerPhysicalOrbit_evenX S right north S.v₀_reflected]
  · intro x y
    simp [cornerPhysicalVLog,cornerPositiveSineRatio_even,cornerPhysicalOrbit_evenY S right north S.v₀_reflected]

theorem cornerPhysicalVLog_eq (S:Space)(right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:|p.2|≤1/4):
    cornerPhysicalVLog S right north p=unitPhysicalVLog S true true right north c d p:=by
  have H:unitPhysicalChart S true true right north c d p=cornerPhysicalOrbit S right north p:=by
    rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords]
    rfl
  simp [cornerPhysicalVLog,unitPhysicalVLog,unitPhysicalAxialFactor,H,cornerPositiveSineRatio_eq hp]

private theorem orbD_eventuallyEq {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (H:f=ᶠ[𝓝 p]g)(i:Fin 2):orbD i f=ᶠ[𝓝 p]orbD i g:=by
  filter_upwards [eventually_eventually_nhds.mpr H] with z hz
  unfold orbD
  have hz' : f =ᶠ[𝓝 z] g := hz
  rw [hz'.fderiv_eq]

private theorem flatLaplacian_germ {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:f=ᶠ[𝓝 p]g):flatRadialLaplacian true true f p=flatRadialLaplacian true true g p:=by
  have D(i:Fin 2):orbD i f=ᶠ[𝓝 p]orbD i g:=orbD_eventuallyEq h i
  have D2(i:Fin 2):orbD i (orbD i f) p=orbD i (orbD i g) p:=
    (orbD_eventuallyEq (D i) i).eq_of_nhds
  unfold flatRadialLaplacian conformalLaplacian
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY true p*orbD 1 f p=_
  rw [D2 0,D2 1,(D 0).eq_of_nhds,(D 1).eq_of_nhds]
  rfl

private theorem flatDiv_germ {v w q:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:v=ᶠ[𝓝 p]w):
    flatRadialDivGradient true true v q p=flatRadialDivGradient true true w q p:=by
  have E(i:Fin 2):(fun z=>v z*orbD i q z)=ᶠ[𝓝 p](fun z=>w z*orbD i q z):=
    h.mul (Filter.EventuallyEq.rfl)
  unfold flatRadialDivGradient
  rw [(orbD_eventuallyEq (E 0) 0).eq_of_nhds,(orbD_eventuallyEq (E 1) 1).eq_of_nhds,h.eq_of_nhds]

private def regularLift22Trace (g h:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  2*g p+p.1*orbD 0 g p+2*h p+p.2*orbD 1 h p

private theorem regularLift22Trace_continuous {g h:OrbitPlane→ℝ}
    (gs:ContDiff ℝ ∞ g)(hs:ContDiff ℝ ∞ h):Continuous (regularLift22Trace g h):=
  (((continuous_const.mul gs.continuous).add
    (continuous_fst.mul (orbD_smooth gs 0).continuous)).add
    (continuous_const.mul hs.continuous)).add (continuous_snd.mul (orbD_smooth hs 1).continuous)

private theorem regularLift22Trace_eq {f g h:OrbitPlane→ℝ}
    (gs:ContDiff ℝ ∞ g)(hs:ContDiff ℝ ∞ h)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)
    {p:OrbitPlane}(hx:0<p.1)(hy:0<p.2):
    flatRadialLaplacian true true f p=regularLift22Trace g h p:=by
  have gx:orbD 0 (orbD 0 f) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 f=fun p=>p.1*g p from funext hg,
      orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  have gy:orbD 1 (orbD 1 f) p=h p+p.2*orbD 1 h p:=by
    rw [show orbD 1 f=fun p=>p.2*h p from funext hh,
      orbD_mul contDiff_snd hs,coordSndD1,one_mul]
  unfold flatRadialLaplacian conformalLaplacian regularLift22Trace
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY true p*orbD 1 f p=_
  rw [gx,gy,hg,hh]
  simp only [inv_one,one_pow,one_mul,flatRadialCoefficientX,flatRadialCoefficientY,ite_true]
  field_simp [hx.ne',hy.ne']
  ring

theorem lift22_divGradient_eq {v q:OrbitPlane→ℝ}(vs:ContDiff ℝ ∞ v)(ve:DoublyEven v)
    (qs:ContDiff ℝ ∞ q)(qe:DoublyEven q)(z:E₄):
    ∑ i:Fin 4,partialDeriv i (fun w=>lift22 v w*partialDeriv i (lift22 q) w) z=
      lift22 v z*Δ (lift22 q) z+
        (orbD 0 v (radialPoint22 z)*orbD 0 q (radialPoint22 z)+
          orbD 1 v (radialPoint22 z)*orbD 1 q (radialPoint22 z)):=by
  have hq:=lift22_smooth qs qe
  have hv:=lift22_smooth vs ve
  have D(i:Fin 4):DifferentiableAt ℝ (partialDeriv i (lift22 q)) z:=by
    exact ((hq.fderiv_right (m:=∞) (by simp)).contDiffAt.clm_apply contDiffAt_const).differentiableAt (by simp)
  simp_rw [lift22_partial_mul _ (hv.differentiable (by simp) z) (D _),Finset.sum_add_distrib,
    ←Finset.mul_sum]
  have H:Δ (lift22 q) z=∑ i:Fin 4,partialDeriv i (partialDeriv i (lift22 q)) z:=by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (lift22 q) (EuclideanSpace.basisFun (Fin 4) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply ((hq.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const (stdBasis i))]
    simp [ContinuousLinearMap.flip_apply]
  rw [←H,lift22_gradientDot vs ve qs qe]
  ring

/-- The actual corner product equation on the double radial lift.
The smooth quotient h is the true divided normal derivative of
the actual density, including the genuine limiting axis values. -/
theorem cornerPhysical_axialProduct_lift22 (S:Space)(T:GlobalTwist S)(right north:Bool):
    let q:=cornerPhysicalDensityProfile S right north
    let v:=cornerPhysicalVLog S right north
    let Q:=cornerPhysicalDensityPotential S right north
    let A:=cornerPhysicalOrbit S right north
    ∃h:OrbitPlane→ℝ,ContDiff ℝ ∞ h∧DoublyEven h∧(∀p,orbD 1 q p=p.2*h p)∧
      ∀z:E₄,(radialPoint22 z).1≤S.μ*Real.pi→(radialPoint22 z).2≤1/4→
        Δ (lift22 (fun p=>q p*v p)) z=
          (∑ i:Fin 4,partialDeriv i (fun w=>lift22 v w*partialDeriv i (lift22 q) w) z)-
          lift22 q z*Q (radialPoint22 z)/2-
          2*lift22 q z*twistEnergy S T (A (radialPoint22 z))-h (radialPoint22 z):=by
  let q:=cornerPhysicalDensityProfile S right north
  let v:=cornerPhysicalVLog S right north
  let Q:=cornerPhysicalDensityPotential S right north
  let A:=cornerPhysicalOrbit S right north
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have ps:ContDiff ℝ ∞ (fun p=>q p*v p):=qs.mul vs
  have pe:DoublyEven (fun p=>q p*v p):=⟨fun x y=>by simp [q,v,qe.1,ve.1],
    fun x y=>by simp [q,v,qe.2,ve.2]⟩
  obtain ⟨g,gs,ge,hg⟩:=doublyEven_quotientX qs qe
  obtain ⟨h,hs,he,hh⟩:=doublyEven_quotientY qs qe
  obtain ⟨a,as,ae,ha⟩:=doublyEven_quotientX ps pe
  obtain ⟨b,bs,be,hb⟩:=doublyEven_quotientY ps pe
  let L:=regularLift22Trace a b
  let R:=fun p:OrbitPlane=>v p*regularLift22Trace g h p+
    (orbD 0 v p*orbD 0 q p+orbD 1 v p*orbD 1 q p)-
    q p*Q p/2-2*q p*twistEnergy S T (A p)-h p
  have Lc:Continuous L:=regularLift22Trace_continuous as bs
  have Tc:Continuous (twistEnergy S T∘A):=by
    rw [show twistEnergy S T=fun p=>(compactnessTwistX S T p)^2+(compactnessTwistY S T p)^2 from
      funext (compactness_twist_energy S T)]
    exact (((compactnessTwistX_smooth S T).continuous.pow 2).add
       ((compactnessTwistY_smooth S T).continuous.pow 2)).comp (cornerPhysicalOrbit_smooth S right north).continuous
  have Qc:= (cornerPhysicalDensityPotential_smooth S right north).continuous
  have Rc:Continuous R:=((((vs.continuous.mul (regularLift22Trace_continuous gs hs)).add
    (((orbD_smooth vs 0).continuous.mul (orbD_smooth qs 0).continuous).add
      ((orbD_smooth vs 1).continuous.mul (orbD_smooth qs 1).continuous))).sub
    ((qs.continuous.mul Qc).div_const _)).sub ((continuous_const.mul qs.continuous).mul Tc)).sub hs.continuous
  have H:Ioo (0:ℝ) (S.μ*Real.pi)×ˢIoo (0:ℝ) (1/4)⊆{p|L p=R p}:=by
    intro p hp
    have hy:p.2∈Ioo 0 Real.pi:=⟨hp.2.1,hp.2.2.trans (by linarith [Real.pi_gt_three])⟩
    have hA:unitPhysicalChart S true true right north 0 0= A:=by
      funext x
      change unitPhysicalChart S true true right north 0 0 x=cornerPhysicalOrbit S right north x
      rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords]
      rfl
    have hQ:unitPhysicalQ S true true right north 0 0=q:=
      funext (unitPhysicalQ_corner S right north 0 0)
    have E:v=ᶠ[𝓝 p]unitPhysicalVLog S true true right north 0 0:=by
      have O:IsOpen {x : OrbitPlane | |x.2| < 1/4}:=
        isOpen_lt (continuous_snd.abs) continuous_const
      filter_upwards [O.mem_nhds (show |p.2|<1/4 by rw [abs_of_pos hp.2.1]; exact hp.2.2)] with z hz
      exact cornerPhysicalVLog_eq S right north 0 0 hz.le
    have Eq:= (unitPhysical_regular_equations S T true true right north 0 0
      (p:=p) (by rw [hA];exact cornerPhysicalOrbit_exterior S right north hp.1 hy)
      (fun _=>hp.1.1) (fun _=>hp.2.1)).2.1
    rw [hA,hQ] at Eq
    have EP:(fun p=>q p*v p)=ᶠ[𝓝 p](fun p=>q p*unitPhysicalVLog S true true right north 0 0 p):=
      Filter.EventuallyEq.rfl.mul E
    rw [←flatLaplacian_germ EP,←flatDiv_germ E,
      regularLift22Trace_eq as bs ha hb hp.1.1 hp.2.1,
      flatRadialDivGradient_eq true true (qs.of_le (by simp : (2:ℕ∞)≤∞)).contDiffAt (vs.differentiable (by simp) p),
      regularLift22Trace_eq gs hs hg hh hp.1.1 hp.2.1,hh] at Eq
    have Eh:flatRadialCoefficientY true p*(p.2*h p)=h p:=by
      simp only [flatRadialCoefficientY,ite_true]
      field_simp [hp.2.1.ne']
    rw [Eh] at Eq
    change L p=R p
    unfold conformalDot at Eq
    change L p=v p*regularLift22Trace g h p+
      ((1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 v p)+orbD 1 q p*orbD 1 v p)-
      q p*Q p/2-2*q p*twistEnergy S T (A p)-h p at Eq
    dsimp [R]
    norm_num at Eq
    linarith only [Eq,show orbD 0 q p*orbD 0 v p=orbD 0 v p*orbD 0 q p by ring,
      show orbD 1 q p*orbD 1 v p=orbD 1 v p*orbD 1 q p by ring]
  have HC:=closure_minimal H (isClosed_eq Lc Rc)
  rw [closure_prod_eq,closure_Ioo (mul_pos S.μ_pos Real.pi_pos).ne,
    closure_Ioo (by norm_num : (0:ℝ)≠1/4)] at HC
  refine ⟨h,hs,he,hh,?_⟩
  intro z hx hy
  have Hz:radialPoint22 z∈Icc (0:ℝ) (S.μ*Real.pi)×ˢIcc (0:ℝ) (1/4):=
    ⟨⟨norm_nonneg _,hx⟩,⟨norm_nonneg _,hy⟩⟩
  rw [lift22_laplacian ps pe as ae bs be ha hb,
    lift22_divGradient_eq vs ve qs qe,lift22_laplacian qs qe gs ge hs he hg hh]
  exact HC Hz

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
