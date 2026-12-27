module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingAngularShape
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Four rotating pulses with exact affine-weighted memory

A full rotation at constant amplitude, with smooth entrance and exit,
has a strictly positive rotation weight. Four translated copies with
opposite symmetric spin phases at the two middle locations cancel
all symmetric memory for an affine area weight, while their oriented
antisymmetric memory adds. The required signed pole profile can
therefore be obtained without a small-angle approximation.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def reading (u v o : ℝ) (f : ℝ→ℝ) :=
  ∫ t in (0:ℝ)..1,(u+v*(o+t))*f t

lemma reading_integ (u v o : ℝ) {f : ℝ→ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t=> (u+v*(o+t))*f t) volume 0 1 :=
  ((by fun_prop : Continuous (fun t : ℝ=>u+v*(o+t))).mul hf).intervalIntegrable _ _

lemma reading_add (u v o : ℝ) {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    reading u v o (fun t=>f t+g t)=reading u v o f+reading u v o g := by
  unfold reading
  rw [show (fun t=>(u+v*(o+t))*(f t+g t))=
    (fun t=>(u+v*(o+t))*f t+(u+v*(o+t))*g t) by funext t; ring]
  exact intervalIntegral.integral_add (reading_integ u v o hf) (reading_integ u v o hg)

lemma reading_smul (u v o a : ℝ) (f : ℝ→ℝ) :
    reading u v o (fun t=>a*f t)=a*reading u v o f := by
  unfold reading
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma reading_offset (u v o : ℝ) {f : ℝ→ℝ} (hf : Continuous f) :
    reading u v o f=reading u v 0 f+v*o*(∫ t in (0:ℝ)..1,f t) := by
  unfold reading
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (reading_integ u v 0 hf) (hf.intervalIntegrable _ _ |>.const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma reading_balance (u v : ℝ) {f : ℝ→ℝ} (hf : Continuous f) :
    reading u v 0 f-reading u v 2 f-reading u v 4 f+reading u v 6 f=0 := by
  rw [reading_offset u v 2 hf,reading_offset u v 4 hf,reading_offset u v 6 hf]
  ring

lemma symmetric_shift (ρ χ a d : ℝ) :
    symmetricPart ρ (χ+Real.pi) a d= -symmetricPart ρ χ a d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetricPart,Real.cos_add_pi,Real.sin_add_pi] <;> ring

def fourReading (u v : ℝ) (ρ χ : ℝ→ℝ) (i j : Fin 2) :=
  reading u v 0 (fun t=>logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j)+
  reading u v 2 (fun t=>logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j)+
  reading u v 4 (fun t=>logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j)+
  reading u v 6 (fun t=>logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j)

def sumReading (u v : ℝ) (f : ℝ→ℝ) :=
  reading u v 0 f+reading u v 2 f+reading u v 4 f+reading u v 6 f

lemma sumReading_smul (u v a : ℝ) (f : ℝ→ℝ) :
    sumReading u v (fun t=>a*f t)=a*sumReading u v f := by
  simp only [sumReading,reading_smul]
  ring

theorem fourReading_memory (u v : ℝ) {ρ χ : ℝ→ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ) (i j : Fin 2) :
    fourReading u v ρ χ i j=
      sumReading u v (fun t=>deriv χ t*(Real.sinh (ρ t))^2)*
        (!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j := by
  let f := fun t=>symmetricPart (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j
  let g := fun t=>deriv χ t*(Real.sinh (ρ t))^2
  let k := (!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j
  have h₁ := (contDiff_infty_iff_deriv.mp hρ).2.continuous
  have h₂ := (contDiff_infty_iff_deriv.mp hχ).2.continuous
  have hf : Continuous f := by
    fin_cases i <;> fin_cases j <;> simp [f,symmetricPart] <;> fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgk : Continuous (fun t=>k*g t) := continuous_const.mul hg
  have hp t : logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j=f t+k*g t := by
    rw [logarithmic_decompose]
    change f t+g t*k=f t+k*g t
    ring
  have hn t : logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j=(-1:ℝ)*f t+k*g t := by
    rw [logarithmic_decompose,symmetric_shift]
    change -f t+g t*k=(-1:ℝ)*f t+k*g t
    ring
  have hplus (o : ℝ) :
      reading u v o (fun t=>logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j)=
        reading u v o f+k*reading u v o g := by
    simp_rw [hp]
    rw [reading_add _ _ _ hf hgk,reading_smul]
  have hminus (o : ℝ) :
      reading u v o (fun t=>logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j)=
        -reading u v o f+k*reading u v o g := by
    simp_rw [hn]
    have hf' : Continuous (fun t=>(-1:ℝ)*f t) := continuous_const.mul hf
    rw [reading_add _ _ _ hf' hgk,reading_smul,reading_smul]
    ring
  unfold fourReading
  rw [hplus,hminus,hminus,hplus]
  change _=sumReading u v g*k
  unfold sumReading
  linear_combination reading_balance u v hf

def amplitudeCut (t : ℝ) :=
  Real.smoothTransition (8*t-1)*Real.smoothTransition (7-8*t)

def turnPhase (t : ℝ) := 2*Real.pi*Real.smoothTransition (4*t-3/2)

lemma amplitudeCut_smooth : ContDiff ℝ ∞ amplitudeCut := by
  unfold amplitudeCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma turnPhase_smooth : ContDiff ℝ ∞ turnPhase := by
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma amplitudeCut_one {t : ℝ} (ha : (1/4:ℝ)≤t) (hb : t≤3/4) :
    amplitudeCut t=1 := by
  rw [amplitudeCut,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),mul_one]

lemma amplitudeCut_zero_left {t : ℝ} (h : t≤1/8) : amplitudeCut t=0 := by
  rw [amplitudeCut,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

lemma amplitudeCut_zero_right {t : ℝ} (h : (7/8:ℝ)≤t) : amplitudeCut t=0 := by
  rw [amplitudeCut,Real.smoothTransition.zero_of_nonpos (show 7-8*t≤0 by linarith),mul_zero]

lemma turnPhase_zero {t : ℝ} (h : t≤3/8) : turnPhase t=0 := by
  rw [turnPhase,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

lemma turnPhase_full {t : ℝ} (h : (5/8:ℝ)≤t) : turnPhase t=2*Real.pi := by
  rw [turnPhase,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

lemma turnPhase_deriv_nonneg (t : ℝ) : 0≤deriv turnPhase t := by
  have hm : Monotone turnPhase := by
    intro x y h
    apply mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith))
    positivity
  exact hm.deriv_nonneg

lemma turnPhase_deriv_zero_left {t : ℝ} (h : t<3/8) : deriv turnPhase t=0 := by
  apply ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Iio_mem_nhds h] with x hx
  exact turnPhase_zero hx.le

lemma turnPhase_deriv_zero_right {t : ℝ} (h : (5/8:ℝ)<t) : deriv turnPhase t=0 := by
  apply ((hasDerivAt_const t (2*Real.pi)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds h] with x hx
  exact turnPhase_full hx.le

lemma turnPhase_integral : (∫ t in (0:ℝ)..1,deriv turnPhase t)=2*Real.pi := by
  have hd := (contDiff_infty_iff_deriv.mp turnPhase_smooth).2.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>(turnPhase_smooth.differentiable (by simp) t).hasDerivAt)
    (hd.intervalIntegrable _ _),turnPhase_full (by norm_num),turnPhase_zero (by norm_num),sub_zero]

def turnFactor (u v : ℝ) := sumReading u v (deriv turnPhase)

lemma turnReading_pos {u v o : ℝ} (hu : 0<u) (hv : 0≤v) (ho : 0≤o) :
    0<reading u v o (deriv turnPhase) := by
  have hd := (contDiff_infty_iff_deriv.mp turnPhase_smooth).2.continuous
  have h : (∫ t in (0:ℝ)..1,u*deriv turnPhase t)≤reading u v o (deriv turnPhase) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hd.intervalIntegrable _ _ |>.const_mul _) (reading_integ _ _ _ hd)
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (turnPhase_deriv_nonneg t)
    exact le_add_of_nonneg_right (mul_nonneg hv (add_nonneg ho ht.1))
  rw [intervalIntegral.integral_const_mul,turnPhase_integral] at h
  exact lt_of_lt_of_le (mul_pos hu (mul_pos (by norm_num) Real.pi_pos)) h

lemma turnFactor_pos {u v : ℝ} (hu : 0<u) (hv : 0≤v) : 0<turnFactor u v := by
  unfold turnFactor sumReading
  exact add_pos (add_pos (add_pos (turnReading_pos hu hv (by norm_num))
    (turnReading_pos hu hv (by norm_num))) (turnReading_pos hu hv (by norm_num)))
    (turnReading_pos hu hv (by norm_num))

/-- The exact signed memory of the four compact rotations. -/
theorem compactRotation_memory (u v A σ : ℝ) (i j : Fin 2) :
    fourReading u v (fun t=>A*amplitudeCut t) (fun t=>σ*turnPhase t) i j=
      σ*turnFactor u v*(Real.sinh A)^2*(!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [fourReading_memory u v (contDiff_const.mul amplitudeCut_smooth)
    (contDiff_const.mul turnPhase_smooth)]
  have he (t : ℝ) :
      deriv (fun t=>σ*turnPhase t) t*(Real.sinh (A*amplitudeCut t))^2=
        (σ*(Real.sinh A)^2)*deriv turnPhase t := by
    rw [((turnPhase_smooth.differentiable (by simp) t).hasDerivAt.const_mul σ).deriv]
    by_cases hl : (1/4:ℝ)≤t
    · by_cases hr : t≤3/4
      · rw [amplitudeCut_one hl hr,mul_one]; ring
      · rw [turnPhase_deriv_zero_right (by linarith : (5/8:ℝ)<t)]; ring
    · rw [turnPhase_deriv_zero_left (by linarith : t<3/8)]; ring
  simp_rw [he,sumReading_smul]
  unfold turnFactor
  ring

def poleAmplitude (q C z : ℝ) := Real.arsinh ((1+z)^2*Real.sqrt (q/C))

lemma poleAmplitude_exact {q C : ℝ} (hq : 0<q) (hC : 0<C) (z : ℝ) :
    C*(Real.sinh (poleAmplitude q C z))^2=(1+z)^4*q := by
  rw [poleAmplitude,Real.sinh_arsinh,mul_pow,Real.sq_sqrt (div_nonneg hq.le hC.le)]
  field_simp [hC.ne']
  <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
