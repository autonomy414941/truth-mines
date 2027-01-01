/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeightedCylinderModes
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! # Weighted Liouville on the actual harmonic cylinder

Every nonzero integral Fourier frequency has two growing-mode
coefficients, excluded by the weighted L¹ hypothesis. The mean
is constant, and genuine AddCircle Fourier uniqueness recovers
the whole harmonic function pointwise. This is the concluding
Liouville step of §6.4, not a statement about extracting the
harmonic limit from a sequence. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function Complex AddCircle
open scoped ContDiff Topology Interval BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem cylinder_cos_end (n : ℤ) :
    Real.cos (Real.pi*(n:ℝ)*2)=1 := by
  rw [show Real.pi*(n:ℝ)*2=(n:ℝ)*(2*Real.pi) by ring,Real.cos_int_mul_two_pi]

private theorem cylinder_sin_end (n : ℤ) :
    Real.sin (Real.pi*(n:ℝ)*2)=0 := by
  rw [show Real.pi*(n:ℝ)*2=0+(n:ℝ)*(2*Real.pi) by ring,Real.sin_add_int_mul_two_pi,Real.sin_zero]

theorem weightedCylinderMode_cos_zero {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+2,y)=f (x,y)) (hL : ∀ p,lap 1 f p=0)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume)
    {n : ℤ} (hn : n≠0) (y : ℝ) :
    weightedCylinderMode f (fun x=>Real.cos (Real.pi*(n:ℝ)*x)) y=0 := by
  let k := Real.pi*(n:ℝ)
  let w := fun x=>Real.cos (k*x)
  let w' := fun x=> -k*Real.sin (k*x)
  have hk : k≠0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)
  have hc : Continuous (fun x:ℝ=>k*x) := continuous_const.mul continuous_id
  have hw : Continuous w := Real.continuous_cos.comp hc
  have hw' : Continuous w' := continuous_const.mul (Real.continuous_sin.comp hc)
  have D (x : ℝ) : HasDerivAt w (w' x) x := by
    have H := (Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)
    convert H using 1
    · funext t
      rfl
    · change -k*Real.sin (k*x)= -Real.sin (k*x)*(k*1)
      ring
  have DD (x : ℝ) : HasDerivAt w' (-k^2*w x) x := by
    have H := ((Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul (-k)
    convert H using 1
    · funext t
      rfl
    · change -k^2*Real.cos (k*x)= -k*(Real.cos (k*x)*(k*1))
      ring
  have h0 : w 2=w 0 := by simpa [w,k] using cylinder_cos_end n
  have h1 : w' 2=w' 0 := by simp [w',k,cylinder_sin_end]
  have H := weightedCylinderMode_classify hf hp hL hI hw hw' D DD h0 h1
    (fun x=>Real.abs_cos_le_one (k*x))
  exact (by simpa only [hk,ite_false] using H : ∀ y,weightedCylinderMode f w y=0) y

theorem weightedCylinderMode_sin_zero {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+2,y)=f (x,y)) (hL : ∀ p,lap 1 f p=0)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume)
    {n : ℤ} (hn : n≠0) (y : ℝ) :
    weightedCylinderMode f (fun x=>Real.sin (Real.pi*(n:ℝ)*x)) y=0 := by
  let k := Real.pi*(n:ℝ)
  let w := fun x=>Real.sin (k*x)
  let w' := fun x=>k*Real.cos (k*x)
  have hk : k≠0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)
  have hc : Continuous (fun x:ℝ=>k*x) := continuous_const.mul continuous_id
  have hw : Continuous w := Real.continuous_sin.comp hc
  have hw' : Continuous w' := continuous_const.mul (Real.continuous_cos.comp hc)
  have D (x : ℝ) : HasDerivAt w (w' x) x := by
    have H := (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k)
    convert H using 1
    · funext t
      rfl
    · change k*Real.cos (k*x)=Real.cos (k*x)*(k*1)
      ring
  have DD (x : ℝ) : HasDerivAt w' (-k^2*w x) x := by
    have H := ((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul k
    convert H using 1
    · funext t
      rfl
    · change -k^2*Real.sin (k*x)= k*(-Real.sin (k*x)*(k*1))
      ring
  have h0 : w 2=w 0 := by simpa [w,k] using cylinder_sin_end n
  have h1 : w' 2=w' 0 := by simp [w',k,cylinder_cos_end]
  have H := weightedCylinderMode_classify hf hp hL hI hw hw' D DD h0 h1
    (fun x=>Real.abs_sin_le_one (k*x))
  exact (by simpa only [hk,ite_false] using H : ∀ y,weightedCylinderMode f w y=0) y

theorem weightedCylinderMode_mean_constant {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+2,y)=f (x,y)) (hL : ∀ p,lap 1 f p=0)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume) (y : ℝ) :
    weightedCylinderMode f (fun _=>1) y=weightedCylinderMode f (fun _=>1) 0 := by
  have D (x : ℝ) : HasDerivAt (fun _ : ℝ=>(1:ℝ)) 0 x := hasDerivAt_const _ _
  have DD (x : ℝ) : HasDerivAt (fun _ : ℝ=>(0:ℝ)) (-(0:ℝ)^2*1) x := by
    norm_num
    exact hasDerivAt_const _ _
  have H := weightedCylinderMode_classify hf hp hL hI continuous_const continuous_const
    D DD rfl rfl (fun _=>by norm_num)
  exact (by simpa only [ite_true] using H :
    ∀ y,weightedCylinderMode f (fun _=>1) y=weightedCylinderMode f (fun _=>1) 0) y

private theorem cylinderPeriod_pos : (0:ℝ)<2 := by norm_num
private instance cylinderPeriodFact : Fact (0<(2:ℝ)) := ⟨cylinderPeriod_pos⟩

private def cylinderCoeff (f : OrbitPlane→ℝ) (y : ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn (a:=0) (b:=2) cylinderPeriod_pos (fun x=>(f (x,y):ℂ)) n

private theorem cylinderCoeff_parts (f : OrbitPlane→ℝ) (hf : Continuous f) (y : ℝ) (n : ℤ) :
    (cylinderCoeff f y n).re=
      (1/2:ℝ)*weightedCylinderMode f (fun x=>Real.cos (Real.pi*((-n:ℤ):ℝ)*x)) y ∧
    (cylinderCoeff f y n).im=
      (1/2:ℝ)*weightedCylinderMode f (fun x=>Real.sin (Real.pi*((-n:ℤ):ℝ)*x)) y := by
  let k := Real.pi*((-n:ℤ):ℝ)
  let F := fun x:ℝ=>Complex.exp ((k*x:ℝ)*Complex.I)*(f (x,y):ℂ)
  have e (x : ℝ) : fourier (-n) (x : AddCircle ((2:ℝ)-0)) • (f (x,y):ℂ)=F x := by
    rw [fourier_coe_apply,smul_eq_mul]
    unfold F
    congr 2
    push_cast
    unfold k
    push_cast
    ring
  unfold cylinderCoeff
  rw [fourierCoeffOn_eq_integral]
  simp_rw [e]
  rw [sub_zero,intervalIntegral.integral_of_le cylinderPeriod_pos.le,←integral_Icc_eq_integral_Ioc]
  have hF : Continuous F :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (hf.comp (continuous_id.prodMk continuous_const)))
  have hInt : IntegrableOn F (Icc (0:ℝ) 2) volume :=
    hF.continuousOn.integrableOn_compact isCompact_Icc
  constructor
  · rw [real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (1/2:ℝ)*(RCLike.re (∫ x in Icc (0:ℝ) 2,F x))=
      (1/2:ℝ)*weightedCylinderMode f (fun x=>Real.cos (k*x)) y
    rw [←integral_re hInt]
    unfold weightedCylinderMode
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change (F x).re=_
    simp [F,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  · rw [real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    change (1/2:ℝ)*(RCLike.im (∫ x in Icc (0:ℝ) 2,F x))=
      (1/2:ℝ)*weightedCylinderMode f (fun x=>Real.sin (k*x)) y
    rw [←integral_im hInt]
    unfold weightedCylinderMode
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change (F x).im=_
    simp [F,Complex.exp_im,Complex.mul_re,Complex.mul_im]

private theorem cylinderCoeff_single {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x y,f (x+2,y)=f (x,y)) (hL : ∀ p,lap 1 f p=0)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume)
    (y : ℝ) (n : ℤ) :
    cylinderCoeff f y n=if n=0 then ((weightedCylinderMode f (fun _=>1) 0/2:ℝ):ℂ) else 0 := by
  have H := cylinderCoeff_parts f hf.continuous y n
  by_cases hn:n=0
  · subst n
    simp only [ite_true,neg_zero,Int.cast_zero,mul_zero,zero_mul,Real.cos_zero,Real.sin_zero] at H ⊢
    apply Complex.ext
    · rw [H.1,weightedCylinderMode_mean_constant hf hp hL hI y]
      simp
      ring
    · rw [H.2]
      simp [weightedCylinderMode]
  · have hn' : -n≠0 := neg_ne_zero.mpr hn
    simp only [hn,ite_false]
    apply Complex.ext
    · rw [H.1,weightedCylinderMode_cos_zero hf hp hL hI hn' y]
      simp
    · rw [H.2,weightedCylinderMode_sin_zero hf hp hL hI hn' y]
      simp

/-- The actual smooth 2-periodic harmonic cylinder admits no
nonconstant function integrable against (1+y²)⁻¹ on a full period. -/
theorem weighted_periodic_harmonic_constant {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ x y,f (x+2,y)=f (x,y)) (hLap : ∀ p,lap 1 f p=0)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume) :
    ∃ C : ℝ, ∀ p,f p=C := by
  let C := weightedCylinderMode f (fun _=>1) 0/2
  refine ⟨C,?_⟩
  intro p
  let g := fun x:ℝ=>(f (x,p.2):ℂ)
  have hp : Periodic g (2:ℝ) := fun x=>by unfold g;rw [hper]
  have hg : Continuous g := Complex.continuous_ofReal.comp (hf.continuous.comp
    (continuous_id.prodMk continuous_const))
  let F : C(AddCircle (2:ℝ),ℂ) :=
    ⟨hp.lift,(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2:ℝ))).continuous_iff.2 hg⟩
  have hcoeff (n : ℤ) : fourierCoeff F n=cylinderCoeff f p.2 n := by
    unfold cylinderCoeff
    rw [fourierCoeffOn_eq_integral,fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [sub_zero,zero_add,F,ContinuousMap.coe_mk,Periodic.lift_coe,g,fourier_coe_apply]
  have H (n : ℤ) : fourierCoeff F n=if n=0 then (C:ℂ) else 0 := by
    rw [hcoeff,cylinderCoeff_single hf hper hLap hI]
  have hsum : Summable (fourierCoeff F) := by
    rw [funext H]
    exact (hasSum_ite_eq 0 (C:ℂ)).summable
  have E := has_pointwise_sum_fourier_series_of_summable (f:=F) hsum (p.1:AddCircle (2:ℝ))
  have E' : HasSum (fun n:ℤ=>if n=0 then (C:ℂ) else 0) (F (p.1:AddCircle (2:ℝ))) := by
    convert E using 1
    funext n
    rw [H]
    by_cases hn:n=0 <;> simp [hn]
  have Z := E'.unique (hasSum_ite_eq 0 (C:ℂ))
  change hp.lift (p.1:AddCircle (2:ℝ))=(C:ℂ) at Z
  rw [Periodic.lift_coe] at Z
  change (f p:ℂ)=(C:ℂ) at Z
  exact_mod_cast Z

end TruthMines.Results.KerrDeSitterUniqueness
