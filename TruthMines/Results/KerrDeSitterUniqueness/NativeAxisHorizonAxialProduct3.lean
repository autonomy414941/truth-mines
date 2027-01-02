/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
import Mathlib.Tactic

/-! Actual open-axis and horizon versions of the one-radius
product equation, with the actual normal-first meridians.
The local sine logarithm is extended smoothly only outside the
specified physical chart. The equation includes the true radial
axis, by the verified smooth transfer. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem flatLap_germ (i j:Bool){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:f=ᶠ[𝓝 p]g):flatRadialLaplacian i j f p=flatRadialLaplacian i j g p:=by
  have D(k:Fin 2):orbD k f=ᶠ[𝓝 p]orbD k g:=orbD_eventuallyEq h k
  have D2(k:Fin 2):orbD k (orbD k f) p=orbD k (orbD k g) p:=
    (orbD_eventuallyEq (D k) k).eq_of_nhds
  unfold flatRadialLaplacian conformalLaplacian
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX i p*orbD 0 f p+flatRadialCoefficientY j p*orbD 1 f p=_
  rw [D2 0,D2 1,(D 0).eq_of_nhds,(D 1).eq_of_nhds]
  rfl

private theorem flatDiv_germ' (i j:Bool){v w q:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:v=ᶠ[𝓝 p]w):
    flatRadialDivGradient i j v q p=flatRadialDivGradient i j w q p:=by
  have E(k:Fin 2):(fun z=>v z*orbD k q z)=ᶠ[𝓝 p](fun z=>w z*orbD k q z):=
    h.mul (Filter.EventuallyEq.rfl)
  unfold flatRadialDivGradient
  rw [(orbD_eventuallyEq (E 0) 0).eq_of_nhds,(orbD_eventuallyEq (E 1) 1).eq_of_nhds,h.eq_of_nhds]

private theorem meridianSwap_orbD {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (i:Fin 2)(p:OrbitPlane):
    orbD i (fun w=>f (w.2,w.1)) p=orbD (if i=0 then 1 else 0) f (p.2,p.1):=by
  let A:OrbitPlane→L[ℝ]OrbitPlane:=(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have H:HasFDerivAt (fun w=>f (w.2,w.1)) ((fderiv ℝ f (p.2,p.1)).comp A) p:=
    ((fs.differentiable (by simp) (p.2,p.1)).hasFDerivAt).comp p A.hasFDerivAt
  unfold orbD
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  fin_cases i <;> rfl

private theorem meridianSwap_lap {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    flatRadialLaplacian false true (fun w=>f (w.2,w.1)) (p.2,p.1)=
      flatRadialLaplacian true false f p:=by
  have D(k:Fin 2):orbD k (fun w=>f (w.2,w.1))=
    fun w=>orbD (if k=0 then 1 else 0) f (w.2,w.1):=funext (meridianSwap_orbD fs k)
  unfold flatRadialLaplacian conformalLaplacian
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (fun w=>f (w.2,w.1))) (p.2,p.1)+
    orbD 1 (orbD 1 (fun w=>f (w.2,w.1))) (p.2,p.1)+
    flatRadialCoefficientX false (p.2,p.1)*orbD 0 (fun w=>f (w.2,w.1)) (p.2,p.1)+
    flatRadialCoefficientY true (p.2,p.1)*orbD 1 (fun w=>f (w.2,w.1)) (p.2,p.1)=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY false p*orbD 1 f p
  rw [D 0,D 1]
  simp only [Fin.isValue,one_ne_zero,ite_false,ite_true]
  rw [meridianSwap_orbD (orbD_smooth fs 1),meridianSwap_orbD (orbD_smooth fs 0)]
  simp [flatRadialCoefficientX,flatRadialCoefficientY]
  ring

private theorem meridianSwap_div {q v:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (vs:ContDiff ℝ ∞ v)(p:OrbitPlane):
    flatRadialDivGradient false true (fun w=>v (w.2,w.1)) (fun w=>q (w.2,w.1)) (p.2,p.1)=
      flatRadialDivGradient true false v q p:=by
  have qss:ContDiff ℝ ∞ (fun w:OrbitPlane=>q (w.2,w.1)):=qs.comp (contDiff_snd.prodMk contDiff_fst)
  have vss:ContDiff ℝ ∞ (fun w:OrbitPlane=>v (w.2,w.1)):=vs.comp (contDiff_snd.prodMk contDiff_fst)
  rw [flatRadialDivGradient_eq false true (qss.of_le (by simp : (2:ℕ∞)≤∞)).contDiffAt
      (vss.differentiable (by simp) _),
    flatRadialDivGradient_eq true false (qs.of_le (by simp : (2:ℕ∞)≤∞)).contDiffAt
      (vs.differentiable (by simp) _),meridianSwap_lap qs]
  unfold conformalDot
  change v p*flatRadialLaplacian true false q p+
    ((1:ℝ)⁻¹^2*(orbD 0 (fun w=>q (w.2,w.1)) (p.2,p.1)*
      orbD 0 (fun w=>v (w.2,w.1)) (p.2,p.1))+
      orbD 1 (fun w=>q (w.2,w.1)) (p.2,p.1)*orbD 1 (fun w=>v (w.2,w.1)) (p.2,p.1))=_
  rw [meridianSwap_orbD qs,meridianSwap_orbD qs,meridianSwap_orbD vs,meridianSwap_orbD vs]
  change _=v p*flatRadialLaplacian true false q p+
    ((1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 v p)+orbD 1 q p*orbD 1 v p)
  norm_num
  ring

private theorem twistComposition_continuous (S:Space)(T:GlobalTwist S)
    {A:OrbitPlane→OrbitPlane}(Ac:Continuous A):Continuous (twistEnergy S T∘A):=by
  rw [show twistEnergy S T=fun p=>(compactnessTwistX S T p)^2+(compactnessTwistY S T p)^2 from
    funext (compactness_twist_energy S T)]
  exact (((compactnessTwistX_smooth S T).continuous.pow 2).add
    ((compactnessTwistY_smooth S T).continuous.pow 2)).comp Ac

def axisPhysicalOrbit (S:Space)(north:Bool)(c:ℝ):OrbitPlane→OrbitPlane:=
  nativeOpenAxisNormalChart S north c∘microscopicEuclidean

theorem axisPhysicalOrbit_coords (S:Space)(north:Bool)(c:ℝ)(p:OrbitPlane):
    axisPhysicalOrbit S north c p=((c+p.2)/S.μ,if north then p.1 else Real.pi-p.1):=by
  rw [axisPhysicalOrbit,Function.comp_apply,nativeOpenAxisNormalChart_coords]
  rfl

theorem axisPhysicalOrbit_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalOrbit S north c):=
  (nativeOpenAxisNormalChart_smooth S north c).comp microscopicEuclidean_smooth

def axisPhysicalVLog (S:Space)(north:Bool)(c:ℝ)(p:OrbitPlane):ℝ:=
  Real.log (cornerPositiveSineRatio p.1*S.v₀ (axisPhysicalOrbit S north c p))

theorem axisPhysicalVLog_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalVLog S north c):=
  ((cornerPositiveSineRatio_smooth.comp contDiff_fst).mul
    (S.v₀_smooth.comp (axisPhysicalOrbit_smooth S north c))).log
    (fun p=>(mul_pos (cornerPositiveSineRatio_pos p.1) (vProfile_pos S _)).ne')

theorem axisPhysicalVLog_even (S:Space)(north:Bool)(c x y:ℝ):
    axisPhysicalVLog S north c (-x,y)=axisPhysicalVLog S north c (x,y):=by
  unfold axisPhysicalVLog
  rw [cornerPositiveSineRatio_even,axisPhysicalOrbit_coords,axisPhysicalOrbit_coords]
  cases north
  · simp only [Bool.false_eq_true,ite_false]
    rw [show Real.pi- -x=2*Real.pi-(Real.pi-x) by ring]
    rw [(S.v₀_reflected ((c+y)/S.μ) (Real.pi-x)).2.2.2]
  · simp only [ite_true]
    rw [(S.v₀_reflected ((c+y)/S.μ) x).2.2.1]

theorem axisPhysicalVLog_eq (S:Space)(north:Bool)(c:ℝ){p:OrbitPlane}
    (hp:|p.1|≤1/4):
    axisPhysicalVLog S north c p=unitPhysicalVLog S false true false north c 0 (p.2,p.1):=by
  have H:unitPhysicalChart S false true false north c 0 (p.2,p.1)=axisPhysicalOrbit S north c p:=by
    rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords]
    simp
  simp [axisPhysicalVLog,unitPhysicalVLog,unitPhysicalAxialFactor,H,cornerPositiveSineRatio_eq hp]

/-- The actual open-axis regular product equation with normal
coordinate first and its true divided density derivative. -/
theorem axisPhysical_axialProduct_lift3 (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    let q:=axisPhysicalDensityProfile S north c
    let v:=axisPhysicalVLog S north c
    let Q:=axisPhysicalDensityPotential S north c
    let A:=axisPhysicalOrbit S north c
    ∃h:OrbitPlane→ℝ,ContDiff ℝ ∞ h∧(∀x y,h (-x,y)=h (x,y))∧(∀p,orbD 0 q p=p.1*h p)∧
      ∀z:E₃,(radialPoint z).1≤1/4→(radialPoint z).2∈Icc (-c) (S.μ*Real.pi-c)→
        Δ (lift3 (fun p=>q p*v p)) z=conductivityDiv (lift3 v) (lift3 q) z-
          lift3 q z*Q (radialPoint z)/2-2*lift3 q z*twistEnergy S T (A (radialPoint z))-h (radialPoint z):=by
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let Q:=axisPhysicalDensityPotential S north c
  let A:=axisPhysicalOrbit S north c
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient qs qe
  refine ⟨h,hs,he,hh,?_⟩
  have Qc:Continuous Q:=(axisPhysicalDensityPotential_smooth S north c).continuous
  have Tc:=twistComposition_continuous S T (axisPhysicalOrbit_smooth S north c).continuous
  apply singleRadialProduct_lift3 qs qe vs ve Qc Tc hs.continuous (by norm_num : (0:ℝ)<1/4)
    (show -c<S.μ*Real.pi-c by linarith [mul_pos S.μ_pos Real.pi_pos])
  intro p hp
  let P:OrbitPlane:=(p.2,p.1)
  let qS:=fun w:OrbitPlane=>q (w.2,w.1)
  let vS:=fun w:OrbitPlane=>v (w.2,w.1)
  have hA:unitPhysicalChart S false true false north c 0 P=A p:=by
    change unitPhysicalChart S false true false north c 0 (p.2,p.1)=axisPhysicalOrbit S north c p
    rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords]
    simp
  have hq:unitPhysicalQ S false true false north c 0=qS:=
    funext (unitPhysicalQ_axis S false north c 0)
  have hPhys:A p∈Exterior:=by
    change axisPhysicalOrbit S north c p∈Exterior
    rw [axisPhysicalOrbit_coords]
    have hx:(c+p.2)/S.μ∈Ioo (0:ℝ) Real.pi:=⟨div_pos (by linarith [hp.2.1]) S.μ_pos,
      (div_lt_iff₀ S.μ_pos).2 (by linarith [hp.2.2])⟩
    have hy:p.1∈Ioo (0:ℝ) Real.pi:=⟨hp.1.1,hp.1.2.trans (by linarith [Real.pi_gt_three])⟩
    cases north
    · exact ⟨hx,sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
    · exact ⟨hx,hy⟩
  have E:vS=ᶠ[𝓝 P]unitPhysicalVLog S false true false north c 0:=by
    have O:IsOpen {w:OrbitPlane | |w.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [O.mem_nhds (show |p.1|<1/4 by rw [abs_of_pos hp.1.1];exact hp.1.2)] with w hw
    exact axisPhysicalVLog_eq S north c (p:=(w.2,w.1)) hw.le
  have HV:flatRadialLaplacian false true (fun w=>qS w*vS w) P=
      flatRadialLaplacian true false (fun p=>q p*v p) p:=meridianSwap_lap (qs.mul vs) p
  have HD:flatRadialDivGradient false true vS qS P=flatRadialDivGradient true false v q p:=
    meridianSwap_div qs vs p
  have Hp:orbD 1 qS P=orbD 0 q p:=meridianSwap_orbD qs 1 P
  have Eq:=(unitPhysical_regular_equations S T false true false north c 0
    (p:=P) (hA.symm ▸ hPhys) (by simp) (fun _=>hp.1.1)).2.1
  rw [hq,hA] at Eq
  have EP:(fun w=>qS w*vS w)=ᶠ[𝓝 P](fun w=>qS w*unitPhysicalVLog S false true false north c 0 w):=
    Filter.EventuallyEq.rfl.mul E
  rw [←flatLap_germ false true EP,←flatDiv_germ' false true E,HV,HD,Hp,hh] at Eq
  have Eh:flatRadialCoefficientY true P*(p.1*h p)=h p:=by
    change p.1⁻¹*(p.1*h p)=h p
    field_simp [hp.1.1.ne']
  rw [Eh] at Eq
  exact Eq

def horizonTranslatedOrbit (S:Space)(right:Bool)(d:ℝ)(p:OrbitPlane):OrbitPlane:=
  horizonOrbit S right (p.1,d+p.2)

theorem horizonTranslatedOrbit_smooth (S:Space)(right:Bool)(d:ℝ):
    ContDiff ℝ ∞ (horizonTranslatedOrbit S right d):=
  (horizonOrbit_smooth S right).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

def horizonTranslatedDensity (S:Space)(right:Bool)(d:ℝ)(p:OrbitPlane):ℝ:=
  horizonDensityProfile S right (p.1,d+p.2)

theorem horizonTranslatedDensity_smooth (S:Space)(right:Bool)(d:ℝ):
    ContDiff ℝ ∞ (horizonTranslatedDensity S right d):=
  (horizonDensityProfile_smooth S right).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

def horizonSineCut (r x:ℝ):ℝ:=Real.smoothTransition (2*(1-x^2/(4*r^2)))
def horizonPositiveSine (d r x:ℝ):ℝ:=horizonSineCut r x*Real.sin (d+x)+(1-horizonSineCut r x)

theorem horizonPositiveSine_smooth (d r:ℝ):ContDiff ℝ ∞ (horizonPositiveSine d r):=by
  have H:ContDiff ℝ ∞ (horizonSineCut r):=Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))
  exact (H.mul (Real.contDiff_sin.comp (contDiff_const.add contDiff_id))).add (contDiff_const.sub H)

theorem horizonPositiveSine_eq {d r x:ℝ}(hr:0<r)(hx:|x|≤r):
    horizonPositiveSine d r x=Real.sin (d+x):=by
  have H:x^2≤r^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hd:0<4*r^2:=by positivity
  have h:1≤2*(1-x^2/(4*r^2)):=by
    have h1:x^2/(4*r^2)≤1/4:=(div_le_iff₀ hd).2 (by linarith)
    linarith
  simp [horizonPositiveSine,horizonSineCut,Real.smoothTransition.one_of_one_le h]

theorem horizonPositiveSine_pos {d r:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(x:ℝ):
    0<horizonPositiveSine d r x:=by
  by_cases hx:|x|<2*r
  · have ht:=abs_lt.mp hx
    have hs:0<Real.sin (d+x):=Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have h0:=Real.smoothTransition.nonneg (2*(1-x^2/(4*r^2)))
    have h1:=Real.smoothTransition.le_one (2*(1-x^2/(4*r^2)))
    unfold horizonPositiveSine horizonSineCut
    rcases eq_or_lt_of_le h0 with he|hp
    · rw [←he];norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hs) (sub_nonneg.mpr h1)
  · have H:(2*r)^2≤x^2:=by
      rw [←sq_abs x];exact pow_le_pow_left₀ (by positivity) (le_of_not_gt hx) 2
    have hh:1≤x^2/(4*r^2):=(le_div_iff₀ (by positivity : 0<4*r^2)).2 (by nlinarith)
    have h:2*(1-x^2/(4*r^2))≤0:=by linarith
    simp [horizonPositiveSine,horizonSineCut,Real.smoothTransition.zero_of_nonpos h]

def horizonTranslatedVLog (S:Space)(right:Bool)(d r:ℝ)(p:OrbitPlane):ℝ:=
  Real.log (horizonPositiveSine d r p.2*S.v₀ (horizonTranslatedOrbit S right d p))

theorem horizonTranslatedVLog_smooth (S:Space)(right:Bool){d r:ℝ}
    (hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi):
    ContDiff ℝ ∞ (horizonTranslatedVLog S right d r):=
  (((horizonPositiveSine_smooth d r).comp contDiff_snd).mul
    (S.v₀_smooth.comp (horizonTranslatedOrbit_smooth S right d))).log
    (fun p=>(mul_pos (horizonPositiveSine_pos hr hd hd' p.2) (vProfile_pos S _)).ne')

theorem horizonTranslatedVLog_even (S:Space)(right:Bool)(d r x y:ℝ):
    horizonTranslatedVLog S right d r (-x,y)=horizonTranslatedVLog S right d r (x,y):=by
  unfold horizonTranslatedVLog horizonTranslatedOrbit
  rw [horizonOrbit_even S right S.v₀_reflected]

theorem horizonTranslatedVLog_eq (S:Space)(right:Bool){d r:ℝ}(hr:0<r){p:OrbitPlane}
    (hp:|p.2|≤r):
    horizonTranslatedVLog S right d r p=unitPhysicalVLog S true false right false 0 d p:=by
  have H:unitPhysicalChart S true false right false 0 d p=horizonTranslatedOrbit S right d p:=by
    rw [unitPhysicalChart_coords]
    rfl
  simp [horizonTranslatedVLog,unitPhysicalVLog,unitPhysicalAxialFactor,H,
    horizonPositiveSine_eq hr hp,horizonTranslatedOrbit,horizonOrbit]

/-- Genuine horizon equation without an axial normal factor, so
the last divided derivative source is absent. -/
theorem horizonPhysical_axialProduct_lift3 (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi):
    let q:=horizonTranslatedDensity S right d
    let v:=horizonTranslatedVLog S right d r
    let A:=horizonTranslatedOrbit S right d
    let Q:=fun p=>2*S.Λ*Real.exp (2*S.a (A p))
    ∀z:E₃,(radialPoint z).1≤S.μ*Real.pi→(radialPoint z).2∈Icc (-r) r→
      Δ (lift3 (fun p=>q p*v p)) z=conductivityDiv (lift3 v) (lift3 q) z-
        lift3 q z*Q (radialPoint z)/2-2*lift3 q z*twistEnergy S T (A (radialPoint z)):=by
  let q:=horizonTranslatedDensity S right d
  let v:=horizonTranslatedVLog S right d r
  let A:=horizonTranslatedOrbit S right d
  let Q:=fun p=>2*S.Λ*Real.exp (2*S.a (A p))
  have qs:=horizonTranslatedDensity_smooth S right d
  have qe:∀x y,q (-x,y)=q (x,y):=fun x y=>horizonDensityProfile_even S right x (d+y)
  have vs:=horizonTranslatedVLog_smooth S right hr hd hd'
  have ve:=horizonTranslatedVLog_even S right d r
  have Qc:Continuous Q:=continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (S.a_smooth.continuous.comp (horizonTranslatedOrbit_smooth S right d).continuous)))
  have Tc:=twistComposition_continuous S T (horizonTranslatedOrbit_smooth S right d).continuous
  have H:=singleRadialProduct_lift3 qs qe vs ve Qc Tc (continuous_const (y:=(0:ℝ)))
    (mul_pos S.μ_pos Real.pi_pos) (show -r<r by linarith)
  change ∀z:E₃,(radialPoint z).1≤S.μ*Real.pi→(radialPoint z).2∈Icc (-r) r→
    Δ (lift3 (fun p=>q p*v p)) z=conductivityDiv (lift3 v) (lift3 q) z-
      lift3 q z*Q (radialPoint z)/2-2*lift3 q z*twistEnergy S T (A (radialPoint z))
  intro z hx hy
  specialize H (fun p hp=>by
    have hA:unitPhysicalChart S true false right false 0 d=A:=by
      funext w
      change unitPhysicalChart S true false right false 0 d w=horizonTranslatedOrbit S right d w
      rw [unitPhysicalChart_coords]
      rfl
    have hq:unitPhysicalQ S true false right false 0 d=q:=funext (unitPhysicalQ_horizon S right false 0 d)
    have hPhys:A p∈Exterior:=horizonOrbit_exterior S right (p:=(p.1,d+p.2)) hp.1
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have E:v=ᶠ[𝓝 p]unitPhysicalVLog S true false right false 0 d:=by
      have O:IsOpen {x:OrbitPlane | |x.2|<r}:=isOpen_lt continuous_snd.abs continuous_const
      filter_upwards [O.mem_nhds (show |p.2|<r from abs_lt.mpr hp.2)] with w hw
      exact horizonTranslatedVLog_eq S right hr hw.le
    have Eq:=(unitPhysical_regular_equations S T true false right false 0 d
      (p:=p) (by rw [hA];exact hPhys) (fun _=>hp.1.1) (by simp)).2.1
    rw [hq,hA] at Eq
    have EP:(fun w=>q w*v w)=ᶠ[𝓝 p](fun w=>q w*unitPhysicalVLog S true false right false 0 d w):=
      Filter.EventuallyEq.rfl.mul E
    rw [←flatLap_germ true false EP,←flatDiv_germ' true false E] at Eq
    simpa [flatRadialCoefficientY] using Eq)
  simpa using H z hx hy

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
