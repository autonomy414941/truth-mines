/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxialUpperProduct
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import Mathlib.Tactic

/-! Actual lifted upper axial logarithms. The smooth auxiliary
denominator is literally the native normalized-twist denominator
on the specified polar neighborhood and only altered outside it.
Both true corner and open-axis radial inequalities extend to the
axis by continuity. -/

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

def positiveAxisTwistDenominator (x:ℝ):ℝ:=1+cornerSineCut x*Real.cos x

theorem positiveAxisTwistDenominator_smooth:ContDiff ℝ ∞ positiveAxisTwistDenominator:=by
  have H:ContDiff ℝ ∞ cornerSineCut:=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))
  exact contDiff_const.add (H.mul Real.contDiff_cos)

theorem positiveAxisTwistDenominator_even (x:ℝ):
    positiveAxisTwistDenominator (-x)=positiveAxisTwistDenominator x:=by
  simp [positiveAxisTwistDenominator,cornerSineCut]

theorem positiveAxisTwistDenominator_eq {x:ℝ}(hx:|x|≤1/4):
    positiveAxisTwistDenominator x=1+Real.cos x:=by
  have h1:x≤1/4:=(abs_le.mp hx).2
  have h2:-(1/4:ℝ)≤x:=(abs_le.mp hx).1
  have h:1≤2*(1-4*x^2):=by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  simp [positiveAxisTwistDenominator,cornerSineCut,Real.smoothTransition.one_of_one_le h]

theorem positiveAxisTwistDenominator_pos (x:ℝ):0<positiveAxisTwistDenominator x:=by
  by_cases hx:|x|<1/2
  · have hx':|x|<Real.pi/2:=hx.trans (by linarith [Real.pi_gt_three])
    exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx')).le)
  · have H:(1/2:ℝ)^2≤|x|^2:=pow_le_pow_left₀ (by norm_num) (le_of_not_gt hx) 2
    rw [sq_abs] at H
    have h:2*(1-4*x^2)≤0:=by linarith
    simp [positiveAxisTwistDenominator,cornerSineCut,Real.smoothTransition.zero_of_nonpos h]

/-- The actual native regular H with a smooth extension only
outside the admitted normal chart. -/
def localAxisTwistH (S:Space)(T:GlobalTwist S)(north:Bool)
    (A:OrbitPlane→OrbitPlane)(d:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  (2*T.J*(1-Real.cos (d p))*(relativeAxisSign north*(Real.cos (d p)+2))/
    positiveAxisTwistDenominator (d p)+(Real.sin (d p))^2*(nativeRegularFields S T).W (A p))/
      (S.v₀ (A p))^2

theorem localAxisTwistH_smooth (S:Space)(T:GlobalTwist S)(north:Bool)
    {A:OrbitPlane→OrbitPlane}{d:OrbitPlane→ℝ}(As:ContDiff ℝ ∞ A)(ds:ContDiff ℝ ∞ d):
    ContDiff ℝ ∞ (localAxisTwistH S T north A d):=by
  have cs:=Real.contDiff_cos.comp ds
  have ss:=Real.contDiff_sin.comp ds
  have ws:ContDiff ℝ ∞ ((nativeRegularFields S T).W∘A):=
    (nativeRegularFields S T).W_smooth.comp As
  exact ((((contDiff_const.mul (contDiff_const.sub cs)).mul
    (contDiff_const.mul (cs.add contDiff_const))).div
      (positiveAxisTwistDenominator_smooth.comp ds)
      (fun p=>(positiveAxisTwistDenominator_pos (d p)).ne')).add ((ss.pow 2).mul ws)).div
        ((S.v₀_smooth.comp As).pow 2) (fun p=>pow_ne_zero _ (vProfile_pos S (A p)).ne')

theorem localAxisTwistH_eq (S:Space)(T:GlobalTwist S)(north:Bool)
    (A:OrbitPlane→OrbitPlane)(d:OrbitPlane→ℝ){p:OrbitPlane}
    (hA:(A p).2=if north then d p else Real.pi-d p)(hd:|d p|≤1/4):
    localAxisTwistH S T north A d p=nativeAxisNormalizedTwist S T north (A p):=by
  unfold localAxisTwistH nativeAxisNormalizedTwist
  rw [hA,positiveAxisTwistDenominator_eq hd]
  cases north <;> simp [relativeAxisSign,Real.cos_pi_sub,Real.sin_pi_sub]; ring

def localAxisCorrection (S:Space)(T:GlobalTwist S)(north:Bool)
    (A:OrbitPlane→OrbitPlane)(d:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  Real.log (1+(localAxisTwistH S T north A d p)^2)/2

theorem localAxisCorrection_smooth (S:Space)(T:GlobalTwist S)(north:Bool)
    {A:OrbitPlane→OrbitPlane}{d:OrbitPlane→ℝ}(As:ContDiff ℝ ∞ A)(ds:ContDiff ℝ ∞ d):
    ContDiff ℝ ∞ (localAxisCorrection S T north A d):=
  ((contDiff_const.add ((localAxisTwistH_smooth S T north As ds).pow 2)).log
    (fun _=>by positivity)).div_const _

def cornerPhysicalVPlus (S:Space)(T:GlobalTwist S)(right north:Bool)(p:OrbitPlane):ℝ:=
  cornerPhysicalVLog S right north p+
    localAxisCorrection S T north (cornerPhysicalOrbit S right north) Prod.snd p

theorem cornerPhysicalVPlus_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalVPlus S T right north):=
  (cornerPhysicalVLog_smooth S right north).add
    (localAxisCorrection_smooth S T north (cornerPhysicalOrbit_smooth S right north) contDiff_snd)

theorem cornerPhysicalVPlus_even (S:Space)(T:GlobalTwist S)(right north:Bool):
    DoublyEven (cornerPhysicalVPlus S T right north):=by
  have Hv:=cornerPhysicalVLog_even S right north
  constructor
  · intro x y
    simp [cornerPhysicalVPlus,localAxisCorrection,localAxisTwistH,Hv.1,
      cornerPhysicalOrbit_evenX S right north S.v₀_reflected,
      cornerPhysicalOrbit_evenX S right north (nativeRegularFields S T).W_reflected]
  · intro x y
    simp [cornerPhysicalVPlus,localAxisCorrection,localAxisTwistH,Hv.2,
      positiveAxisTwistDenominator_even,cornerPhysicalOrbit_evenY S right north S.v₀_reflected,
      cornerPhysicalOrbit_evenY S right north (nativeRegularFields S T).W_reflected]

theorem cornerPhysicalVPlus_eq (S:Space)(T:GlobalTwist S)(right north:Bool){p:OrbitPlane}
    (hp:|p.2|≤1/4):
    cornerPhysicalVPlus S T right north p=unitPhysicalVPlus S T true right north 0 p:=by
  have hA:unitPhysicalChart S true true right north 0 0 p=cornerPhysicalOrbit S right north p:=by
    rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords];rfl
  unfold cornerPhysicalVPlus unitPhysicalVPlus localAxisCorrection nativeAxialCorrection
  rw [cornerPhysicalVLog_eq S right north 0 0 hp,hA,
    localAxisTwistH_eq S T north (cornerPhysicalOrbit S right north) Prod.snd
      (by rw [cornerPhysicalOrbit_coords]) hp]

theorem cornerPhysicalVPlus_correction (S:Space)(T:GlobalTwist S)(right north:Bool){p:OrbitPlane}
    (hp:|p.2|≤1/4):
    cornerPhysicalVPlus S T right north p=
      cornerPhysicalVLog S right north p+nativeAxialCorrection S T north (cornerPhysicalOrbit S right north p):=by
  unfold cornerPhysicalVPlus localAxisCorrection nativeAxialCorrection
  rw [localAxisTwistH_eq S T north (cornerPhysicalOrbit S right north) Prod.snd
      (by rw [cornerPhysicalOrbit_coords]) hp]

theorem cornerPhysical_upperProduct_lift22 (S:Space)(T:GlobalTwist S)(right north:Bool):
    let q:=cornerPhysicalDensityProfile S right north
    let v:=cornerPhysicalVPlus S T right north
    let Q:=cornerPhysicalDensityPotential S right north
    ∃h:OrbitPlane→ℝ,ContDiff ℝ ∞ h∧DoublyEven h∧(∀p,orbD 1 q p=p.2*h p)∧
      ∀z:E₄,(radialPoint22 z).1≤S.μ*Real.pi→(radialPoint22 z).2≤1/4→
        Δ (lift22 (fun p=>q p*v p)) z≥
          (∑ i:Fin 4,partialDeriv i (fun w=>lift22 v w*partialDeriv i (lift22 q) w) z)-
          lift22 q z*Q (radialPoint22 z)/2-h (radialPoint22 z):=by
  let q:=cornerPhysicalDensityProfile S right north
  let v:=cornerPhysicalVPlus S T right north
  let Q:=cornerPhysicalDensityPotential S right north
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVPlus_smooth S T right north
  have ve:=cornerPhysicalVPlus_even S T right north
  obtain ⟨h,hs,he,hh⟩:=doublyEven_quotientY qs qe
  refine ⟨h,hs,he,hh,?_⟩
  apply doubleRadialProduct_lift22_ge qs qe vs ve
    (cornerPhysicalDensityPotential_smooth S right north).continuous hs.continuous
    (mul_pos S.μ_pos Real.pi_pos) (by norm_num : (0:ℝ)<1/4)
  intro p hp
  have hA:unitPhysicalChart S true true right north 0 0=cornerPhysicalOrbit S right north:=by
    funext x;rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords];rfl
  have hq:unitPhysicalQ S true true right north 0 0=q:=funext (unitPhysicalQ_corner S right north 0 0)
  have E:v=ᶠ[𝓝 p]unitPhysicalVPlus S T true right north 0:=by
    have O:IsOpen {x:OrbitPlane | |x.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [O.mem_nhds (show |p.2|<1/4 by rw [abs_of_pos hp.2.1];exact hp.2.2)] with w hw
    exact cornerPhysicalVPlus_eq S T right north hw.le
  have hy:p.2∈Ioo (0:ℝ) Real.pi:=⟨hp.2.1,hp.2.2.trans (by linarith [Real.pi_gt_three])⟩
  have Eq:=(unitPhysical_upper_axial_equations S T true right north 0 (p:=p)
    (by rw [hA];exact cornerPhysicalOrbit_exterior S right north hp.1 hy)
    (fun _=>hp.1.1) hp.2.1).2
  rw [hq,hA] at Eq
  have EP:(fun p=>q p*v p)=ᶠ[𝓝 p](fun p=>q p*unitPhysicalVPlus S T true right north 0 p):=
    Filter.EventuallyEq.rfl.mul E
  rw [←flatLaplacian_germ EP,←flatDiv_germ E,hh] at Eq
  have Eh:flatRadialCoefficientY true p*(p.2*h p)=h p:=by
    simp only [flatRadialCoefficientY,ite_true]
    field_simp [hp.2.1.ne']
  rw [Eh] at Eq
  exact Eq

def axisPhysicalVPlus (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(p:OrbitPlane):ℝ:=
  axisPhysicalVLog S north c p+
    localAxisCorrection S T north (axisPhysicalOrbit S north c) Prod.fst p

theorem axisPhysicalVPlus_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalVPlus S T north c):=
  (axisPhysicalVLog_smooth S north c).add
    (localAxisCorrection_smooth S T north (axisPhysicalOrbit_smooth S north c) contDiff_fst)

theorem axisPhysicalVPlus_even (S:Space)(T:GlobalTwist S)(north:Bool)(c x y:ℝ):
    axisPhysicalVPlus S T north c (-x,y)=axisPhysicalVPlus S T north c (x,y):=by
  have H {f:OrbitPlane→ℝ}(he:IsReflectedEven2D f):
      f (axisPhysicalOrbit S north c (-x,y))=f (axisPhysicalOrbit S north c (x,y)):=by
    rw [axisPhysicalOrbit_coords,axisPhysicalOrbit_coords]
    cases north
    · simp only [Bool.false_eq_true,ite_false]
      rw [show Real.pi- -x=2*Real.pi-(Real.pi-x) by ring]
      exact (he _ _).2.2.2
    · exact (he _ _).2.2.1
  simp [axisPhysicalVPlus,axisPhysicalVLog_even,localAxisCorrection,localAxisTwistH,
    positiveAxisTwistDenominator_even,H S.v₀_reflected,H (nativeRegularFields S T).W_reflected]

theorem axisPhysicalVPlus_eq (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ){p:OrbitPlane}
    (hp:|p.1|≤1/4):
    axisPhysicalVPlus S T north c p=unitPhysicalVPlus S T false false north c (p.2,p.1):=by
  have H:unitPhysicalChart S false true false north c 0 (p.2,p.1)=axisPhysicalOrbit S north c p:=by
    rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords];simp
  unfold axisPhysicalVPlus unitPhysicalVPlus localAxisCorrection nativeAxialCorrection
  rw [axisPhysicalVLog_eq S north c hp,H,
    localAxisTwistH_eq S T north (axisPhysicalOrbit S north c) Prod.fst
      (by rw [axisPhysicalOrbit_coords]) hp]

theorem axisPhysicalVPlus_correction (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ){p:OrbitPlane}
    (hp:|p.1|≤1/4):
    axisPhysicalVPlus S T north c p=
      axisPhysicalVLog S north c p+nativeAxialCorrection S T north (axisPhysicalOrbit S north c p):=by
  unfold axisPhysicalVPlus localAxisCorrection nativeAxialCorrection
  rw [localAxisTwistH_eq S T north (axisPhysicalOrbit S north c) Prod.fst
      (by rw [axisPhysicalOrbit_coords]) hp]

theorem axisPhysical_upperProduct_lift3 (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    let q:=axisPhysicalDensityProfile S north c
    let v:=axisPhysicalVPlus S T north c
    let Q:=axisPhysicalDensityPotential S north c
    ∃h:OrbitPlane→ℝ,ContDiff ℝ ∞ h∧(∀x y,h (-x,y)=h (x,y))∧(∀p,orbD 0 q p=p.1*h p)∧
      ∀z:E₃,(radialPoint z).1≤1/4→(radialPoint z).2∈Icc (-c) (S.μ*Real.pi-c)→
        Δ (lift3 (fun p=>q p*v p)) z≥conductivityDiv (lift3 v) (lift3 q) z-
          lift3 q z*Q (radialPoint z)/2-h (radialPoint z):=by
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVPlus S T north c
  let Q:=axisPhysicalDensityPotential S north c
  let A:=axisPhysicalOrbit S north c
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVPlus_smooth S T north c
  have ve:=axisPhysicalVPlus_even S T north c
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient qs qe
  refine ⟨h,hs,he,hh,?_⟩
  apply singleRadialProduct_lift3_ge qs qe vs ve
    (axisPhysicalDensityPotential_smooth S north c).continuous hs.continuous
    (by norm_num : (0:ℝ)<1/4) (show -c<S.μ*Real.pi-c by linarith [mul_pos S.μ_pos Real.pi_pos])
  intro p hp
  let P:OrbitPlane:=(p.2,p.1)
  let qS:=fun w:OrbitPlane=>q (w.2,w.1)
  let vS:=fun w:OrbitPlane=>v (w.2,w.1)
  have hA:unitPhysicalChart S false true false north c 0 P=A p:=by
    change unitPhysicalChart S false true false north c 0 (p.2,p.1)=axisPhysicalOrbit S north c p
    rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords];simp
  have hq:unitPhysicalQ S false true false north c 0=qS:=funext (unitPhysicalQ_axis S false north c 0)
  have hPhys:A p∈Exterior:=by
    change axisPhysicalOrbit S north c p∈Exterior
    rw [axisPhysicalOrbit_coords]
    have hx:(c+p.2)/S.μ∈Ioo (0:ℝ) Real.pi:=⟨div_pos (by linarith [hp.2.1]) S.μ_pos,
      (div_lt_iff₀ S.μ_pos).2 (by linarith [hp.2.2])⟩
    have hy:p.1∈Ioo (0:ℝ) Real.pi:=⟨hp.1.1,hp.1.2.trans (by linarith [Real.pi_gt_three])⟩
    cases north
    · exact ⟨hx,sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
    · exact ⟨hx,hy⟩
  have E:vS=ᶠ[𝓝 P]unitPhysicalVPlus S T false false north c:=by
    have O:IsOpen {w:OrbitPlane | |w.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [O.mem_nhds (show |p.1|<1/4 by rw [abs_of_pos hp.1.1];exact hp.1.2)] with w hw
    exact axisPhysicalVPlus_eq S T north c (p:=(w.2,w.1)) hw.le
  have HV:flatRadialLaplacian false true (fun w=>qS w*vS w) P=
      flatRadialLaplacian true false (fun p=>q p*v p) p:=meridianSwap_lap (qs.mul vs) p
  have HD:flatRadialDivGradient false true vS qS P=flatRadialDivGradient true false v q p:=
    meridianSwap_div qs vs p
  have Hp:orbD 1 qS P=orbD 0 q p:=meridianSwap_orbD qs 1 P
  have Eq:=(unitPhysical_upper_axial_equations S T false false north c (p:=P)
    (hA.symm ▸ hPhys) (by simp) hp.1.1).2
  rw [hq,hA] at Eq
  have EP:(fun w=>qS w*vS w)=ᶠ[𝓝 P](fun w=>qS w*unitPhysicalVPlus S T false false north c w):=
    Filter.EventuallyEq.rfl.mul E
  rw [←flatLap_germ false true EP,←flatDiv_germ' false true E,HV,HD,Hp,hh] at Eq
  have Eh:flatRadialCoefficientY true P*(p.1*h p)=h p:=by
    change p.1⁻¹*(p.1*h p)=h p
    field_simp [hp.1.1.ne']
  rw [Eh] at Eq
  exact Eq

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
