/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.TracePolynomials
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Algebra.Order.Floor

/-! # The Diaconis–Shahshahani joint trace limit

The genuine probability law of the first k trace powers of Haar U(N)
converges weakly to independent centered complex normals of variances
1,…,k. The finite-rank mixed polynomial identities control characteristic
functions via a Taylor remainder and the Gaussian even-moment growth
bound. Lévy's convergence theorem then gives joint weak convergence.

See Diaconis–Shahshahani (1994), Theorem 2; Diaconis–Evans (2001), §4.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix InnerProductSpace
open Matrix Finset MeasureTheory Filter Set Topology
open TruthMines.Core.Probability.ComplexGaussian
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

variable {k N : ℕ}

/-- Real Euclidean coordinates of the complex vector: false is real,
true is imaginary. -/
abbrev TraceSpace (k : ℕ) := EuclideanSpace ℝ (Fin k × Bool)

def realify (z : Fin k → ℂ) : TraceSpace k :=
  WithLp.toLp 2 fun p => if p.2 then (z p.1).im else (z p.1).re

theorem continuous_realify : Continuous (realify (k:=k)) := by
  unfold realify
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro ⟨j,b⟩
  cases b <;> simp <;> fun_prop

def linearEval (t : TraceSpace k) (z : Fin k → ℂ) : ℝ :=
  ∑ j, ((z j).re * t (j,false) + (z j).im * t (j,true))

theorem inner_realify (t : TraceSpace k) (z : Fin k → ℂ) :
    ⟪realify z,t⟫_ℝ = linearEval t z := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold linearEval
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_bool]
  simp [realify,mul_comm,add_comm]

def linearPolynomial (t : TraceSpace k) : MvPolynomial (Fin k ⊕ Fin k) ℂ :=
  ∑ j, (MvPolynomial.C ((t (j,false):ℂ)/2) *
      (MvPolynomial.X (.inl j)+MvPolynomial.X (.inr j)) +
    MvPolynomial.C ((t (j,true):ℂ)/(2*Complex.I)) *
      (MvPolynomial.X (.inl j)-MvPolynomial.X (.inr j)))

theorem eval_linearPolynomial (t : TraceSpace k) (z : Fin k → ℂ) :
    evalMixed (linearPolynomial t) z = (linearEval t z : ℂ) := by
  unfold linearPolynomial linearEval evalMixed
  simp only [map_sum,map_add,map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Sum.elim_inl,Sum.elim_inr,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hre : z j + star (z j) = 2 * ((z j).re:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  have him : z j - star (z j) = 2 * Complex.I * ((z j).im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  rw [hre,him]
  field_simp

private theorem continuous_linearEval (t : TraceSpace k) : Continuous (linearEval t) := by
  unfold linearEval; fun_prop

private theorem iteratedDeriv_phase (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => Complex.exp ((x:ℂ)*Complex.I*(s:ℂ))) =
      fun s : ℝ => ((x:ℂ)*Complex.I)^n * Complex.exp ((x:ℂ)*Complex.I*(s:ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    have h0 : HasDerivAt (fun q : ℝ => ((x:ℂ)*Complex.I)*(q:ℂ)) ((x:ℂ)*Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x:=s)).const_mul ((x:ℂ)*Complex.I)
    have h1 := (h0.cexp).const_mul (((x:ℂ)*Complex.I)^n)
    rw [h1.deriv,pow_succ]
    ring

/-- A global real-phase Taylor remainder, without an exponential factor. -/
private theorem phase_remainder (x : ℝ) (n : ℕ) :
    ‖Complex.exp ((x:ℂ)*Complex.I) -
      ∑ j ∈ Finset.range (n+1), (((x:ℂ)*Complex.I)^j / (j.factorial:ℂ))‖
      ≤ |x|^(n+1)/(n.factorial:ℝ) := by
  let f := fun s : ℝ => Complex.exp ((x:ℂ)*Complex.I*(s:ℂ))
  have hfall (j : ℕ) : ContDiff ℝ (j:ℕ) f := by
    change ContDiff ℝ (j:ℕ) (fun s => Complex.exp (((x:ℂ)*Complex.I)*Complex.ofRealCLM s))
    fun_prop
  have hf := hfall (n+1)
  have hD (j : ℕ) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin j f (Icc (0:ℝ) 1) y =
        ((x:ℂ)*Complex.I)^j * f y := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hfall j).contDiffAt hy]
    exact congrFun (iteratedDeriv_phase x j) y
  have hnorm (y : ℝ) : ‖f y‖=1 := by
    unfold f
    rw [show (x:ℂ)*Complex.I*(y:ℂ)=((x*y:ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hC (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : ‖iteratedDerivWithin (n+1) f (Icc (0:ℝ) 1) y‖ ≤ |x|^(n+1) := by
    rw [hD _ _ hy,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,hnorm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h := taylor_mean_remainder_bound (a:=0) (b:=1) (x:=1) (n:=n)
    (by norm_num) hf.contDiffOn (by norm_num) hC
  rw [taylor_within_apply] at h
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  simp_rw [hD _ _ hzero] at h
  simp only [f,Complex.ofReal_zero,Complex.ofReal_one,mul_zero,mul_one,Complex.exp_zero,
    sub_zero,one_pow,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast] at h
  simpa only [div_eq_inv_mul] using h

def phasePolynomial (t : TraceSpace k) (n : ℕ) : MvPolynomial (Fin k ⊕ Fin k) ℂ :=
  ∑ j ∈ Finset.range (n+1), MvPolynomial.C (Complex.I^j/(j.factorial:ℂ)) * (linearPolynomial t)^j

theorem eval_phasePolynomial (t : TraceSpace k) (n : ℕ) (z : Fin k → ℂ) :
    evalMixed (phasePolynomial t n) z =
      ∑ j ∈ Finset.range (n+1), (((linearEval t z:ℝ):ℂ)*Complex.I)^j/(j.factorial:ℂ) := by
  unfold phasePolynomial
  simp only [evalMixed,map_sum,map_mul,map_pow,MvPolynomial.eval_C,mul_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show MvPolynomial.eval _ (linearPolynomial t) = (linearEval t z:ℂ) from eval_linearPolynomial t z]
  ring

private theorem polynomial_remainder (t : TraceSpace k) (n : ℕ) (z : Fin k → ℂ) :
    ‖Complex.exp ((linearEval t z:ℂ)*Complex.I) - evalMixed (phasePolynomial t n) z‖ ≤
      |linearEval t z|^(n+1)/(n.factorial:ℝ) := by
  rw [eval_phasePolynomial]
  exact phase_remainder _ _


/-- A coefficient bound for a fixed real linear projection. -/
private def coefficientBound (t : TraceSpace k) : ℝ :=
  1 + ∑ j, (|t (j,false)| + |t (j,true)|)

private theorem coefficientBound_one (t : TraceSpace k) : 1 ≤ coefficientBound t := by
  unfold coefficientBound
  have h : 0 ≤ ∑ j, (|t (j,false)| + |t (j,true)|) :=
    Finset.sum_nonneg fun i hi => by positivity
  linarith

private theorem linearEval_bound (t : TraceSpace k) (z : Fin k → ℂ) :
    |linearEval t z| ≤ coefficientBound t * ∑ j, ‖z j‖ := by
  unfold linearEval
  calc
    _ ≤ ∑ j, |(z j).re * t (j,false) + (z j).im * t (j,true)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|t (j,false)|+|t (j,true)|)*‖z j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ |(z j).re * t (j,false)| + |(z j).im * t (j,true)| := abs_add_le _ _
        _ ≤ ‖z j‖*|t (j,false)| + ‖z j‖*|t (j,true)| := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _))
        _ = _ := by ring
    _ ≤ ∑ j, coefficientBound t*‖z j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold coefficientBound
      have h := Finset.single_le_sum
        (f:=fun i : Fin k => |t (i,false)|+|t (i,true)|) (fun i hi => by positivity) hj
      linarith
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem coordinate_integrable (j : Fin k) (m : ℕ) :
    Integrable (fun z : Fin k → ℂ => ‖z j‖^(2*m)) (gaussianProduct k) :=
  (measurePreserving_eval (μ:=fun j : Fin k => cGaussian (gaussianVariance j)) j).integrable_comp_of_integrable
    (integrable_radialMoment (gaussianVariance_pos j) m)

private theorem coordinate_moment (j : Fin k) (m : ℕ) :
    (∫ z : Fin k → ℂ, ‖z j‖^(2*m) ∂gaussianProduct k) =
      (m.factorial:ℝ)*(gaussianVariance j)^m := by
  unfold gaussianProduct
  have hp := measurePreserving_eval (μ:=fun j : Fin k => cGaussian (gaussianVariance j)) j
  rw [← radialMoment (gaussianVariance_pos j) m,← hp.map_eq,
    integral_map hp.measurable.aemeasurable (by fun_prop)]

private theorem eval_linearPolynomial_pow (t : TraceSpace k) (m : ℕ) (z : Fin k → ℂ) :
    evalMixed (linearPolynomial t ^ m) z = (linearEval t z:ℂ)^m := by
  change (MvPolynomial.eval _ _) = _
  rw [map_pow,show MvPolynomial.eval _ (linearPolynomial t) = (linearEval t z:ℂ) from eval_linearPolynomial t z]

private theorem norm_linearPolynomial_even (t : TraceSpace k) (m : ℕ) (z : Fin k → ℂ) :
    ‖evalMixed (linearPolynomial t ^ (2*m)) z‖ = |linearEval t z|^(2*m) := by
  rw [eval_linearPolynomial_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]

private theorem real_linearPolynomial_even (t : TraceSpace k) (m : ℕ) (z : Fin k → ℂ) :
    evalMixed (linearPolynomial t ^ (2*m)) z = ((|linearEval t z|^(2*m):ℝ):ℂ) := by
  rw [eval_linearPolynomial_pow,← Complex.ofReal_pow]
  congr 1
  rw [pow_mul,pow_mul,sq_abs]

private theorem gaussian_even_integrable (t : TraceSpace k) (m : ℕ) :
    Integrable (fun z => |linearEval t z|^(2*m)) (gaussianProduct k) := by
  have h := (gaussianProduct_polynomial_integrable (linearPolynomial t ^ (2*m))).norm
  simpa only [norm_linearPolynomial_even] using h

private theorem trace_even_integrable [NeZero N] (t : TraceSpace k) (m : ℕ) :
    Integrable (fun U : UN N => |linearEval t (traceVector U)|^(2*m)) (unHaar N) := by
  have h := (trace_polynomial_integrable (N:=N) (linearPolynomial t ^ (2*m))).norm
  simpa only [norm_linearPolynomial_even] using h

private theorem eventual_even_integral (t : TraceSpace k) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ U : UN (n+1), |linearEval t (traceVector U)|^(2*m) ∂unHaar (n+1)) =
        ∫ z, |linearEval t z|^(2*m) ∂gaussianProduct k := by
  filter_upwards [eventual_trace_polynomial (linearPolynomial t ^ (2*m))] with n h
  simp_rw [real_linearPolynomial_even,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

private def momentBase (t : TraceSpace k) : ℝ :=
  coefficientBound t ^ 2 * ((k+1:ℕ):ℝ)^3

private theorem momentBase_nonneg (t : TraceSpace k) : 0 ≤ momentBase t := by
  unfold momentBase; positivity

private theorem gaussian_even_bound (t : TraceSpace k) (l : ℕ) :
    (∫ z, |linearEval t z|^(2*(l+1)) ∂gaussianProduct k) ≤
      (k:ℝ) * momentBase t ^ (l+1) * ((l+1).factorial:ℝ) := by
  let m := l+1
  let p := 2*m
  let C := coefficientBound t
  let B := ((k+1:ℕ):ℝ)
  have hC : 0 ≤ C := (le_of_lt zero_lt_one).trans (coefficientBound_one t)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hp : 0 < p := by unfold p m; omega
  have hi : Integrable (fun z : Fin k → ℂ => (C^p*B^p)*∑ j, ‖z j‖^p) (gaussianProduct k) := by
    apply Integrable.const_mul
    exact integrable_finsetSum _ (fun j hj => coordinate_integrable j m)
  calc
    _ ≤ ∫ z : Fin k → ℂ, (C^p*B^p)*∑ j, ‖z j‖^p ∂gaussianProduct k := by
      apply integral_mono (gaussian_even_integrable t m) hi
      intro z
      have hsum : (∑ j, ‖z j‖)^p ≤ B^p*∑ j, ‖z j‖^p := by
        obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        have hh := pow_sum_le_card_mul_sum_pow (s:=Finset.univ)
          (f:=fun j : Fin k => ‖z j‖) (fun j hj => norm_nonneg _) q
        change p=q+1 at hq
        rw [← hq] at hh
        simp only [Finset.card_univ,Fintype.card_fin] at hh
        refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity))
        calc
          (k:ℝ)^q ≤ B^q := pow_le_pow_left₀ (by positivity) (by unfold B; push_cast; linarith) _
          _ ≤ B^p := pow_le_pow_right₀ hB (by omega)
      calc
        _ ≤ (C * ∑ j, ‖z j‖)^p := pow_le_pow_left₀ (abs_nonneg _) (linearEval_bound t z) _
        _ = C^p*(∑ j, ‖z j‖)^p := mul_pow _ _ _
        _ ≤ C^p*(B^p*∑ j, ‖z j‖^p) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring
    _ = (C^p*B^p)*∑ j : Fin k, (m.factorial:ℝ)*(gaussianVariance j)^m := by
      rw [integral_const_mul,integral_finsetSum _ (fun j hj => coordinate_integrable j m)]
      simp_rw [coordinate_moment]
    _ ≤ (C^p*B^p)*∑ _ : Fin k, (m.factorial:ℝ)*B^m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (gaussianVariance_pos j).le
      unfold gaussianVariance B
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt j.isLt)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (C^(2*m)*B^(2*m))*((k:ℝ)*((m.factorial:ℝ)*B^m)) = (k:ℝ)*(C^2*B^3)^m*(m.factorial:ℝ)
      rw [pow_mul C,pow_mul B,mul_pow,show (B^3)^m=(B^2)^m*B^m by rw [← mul_pow]; ring]
      ring


private def remainderBound (t : TraceSpace k) (l : ℕ) : ℝ :=
  (∫ z, |linearEval t z|^(2*(l+1)) ∂gaussianProduct k) / ((2*l+1).factorial:ℝ)

private theorem remainderBound_nonneg (t : TraceSpace k) (l : ℕ) :
    0 ≤ remainderBound t l := by
  unfold remainderBound
  exact div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)

private theorem remainderBound_le (t : TraceSpace k) (l : ℕ) :
    remainderBound t l ≤ (k:ℝ)*momentBase t^(l+1)/(l.factorial:ℝ) := by
  have hf : (l+1).factorial*l.factorial ≤ (2*l+1).factorial := by
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add (l+1) l
    rw [show l+1+l=2*l+1 by omega] at hd
    exact Nat.le_of_dvd (Nat.factorial_pos _) hd
  have hfc : ((l+1).factorial:ℝ)*(l.factorial:ℝ) ≤ ((2*l+1).factorial:ℝ) := by exact_mod_cast hf
  have hnon : 0 ≤ (k:ℝ)*momentBase t^(l+1) := by
    exact mul_nonneg (by positivity) (pow_nonneg (momentBase_nonneg t) _)
  have h1 : (0:ℝ) < (l.factorial:ℝ) := by positivity
  have h2 : (0:ℝ) < ((2*l+1).factorial:ℝ) := by positivity
  unfold remainderBound
  calc
    _ ≤ ((k:ℝ)*momentBase t^(l+1)*((l+1).factorial:ℝ))/((2*l+1).factorial:ℝ) :=
      div_le_div_of_nonneg_right (gaussian_even_bound t l) h2.le
    _ ≤ _ := by
      apply (div_le_div_iff₀ h2 h1).2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfc hnon

private theorem tendsto_remainderBound (t : TraceSpace k) :
    Tendsto (remainderBound t) atTop (𝓝 0) := by
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (momentBase t)).const_mul
      ((k:ℝ)*momentBase t)
  have ht' : Tendsto (fun l : ℕ => (k:ℝ)*momentBase t^(l+1)/(l.factorial:ℝ)) atTop (𝓝 0) := by
    convert ht using 1
    · funext l
      rw [pow_succ]
      ring
    · simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (remainderBound_nonneg t) (remainderBound_le t)

private theorem integral_phase_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (v : α → (Fin k → ℂ)) (hv : Measurable v)
    (t : TraceSpace k) (l : ℕ)
    (hpoly : Integrable (fun x => evalMixed (phasePolynomial t (2*l+1)) (v x)) μ)
    (heven : Integrable (fun x => |linearEval t (v x)|^(2*(l+1))) μ) :
    ‖(∫ x, Complex.exp ((linearEval t (v x):ℂ)*Complex.I) ∂μ) -
      ∫ x, evalMixed (phasePolynomial t (2*l+1)) (v x) ∂μ‖ ≤
      (∫ x, |linearEval t (v x)|^(2*(l+1)) ∂μ) / ((2*l+1).factorial:ℝ) := by
  have hExp : Integrable (fun x => Complex.exp ((linearEval t (v x):ℂ)*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_linearEval t)).mul continuous_const)).measurable.comp hv).aestronglyMeasurable
    · exact ae_of_all _ fun x => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  rw [← integral_sub hExp hpoly,← integral_div]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hExp.sub hpoly).norm (heven.div_const _)
  intro x
  have h := polynomial_remainder t (2*l+1) (v x)
  rwa [show 2*l+1+1=2*(l+1) by omega] at h

private theorem tendsto_trace_characteristic_integral (t : TraceSpace k) :
    Tendsto (fun n : ℕ => ∫ U : UN (n+1), Complex.exp ((linearEval t (traceVector U):ℂ)*Complex.I)
      ∂unHaar (n+1)) atTop
      (𝓝 (∫ z, Complex.exp ((linearEval t z:ℂ)*Complex.I) ∂gaussianProduct k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (Metric.tendsto_nhds.mp (tendsto_remainderBound t)) (ε/2) (by positivity)
  obtain ⟨l,hl⟩ := h.exists
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (remainderBound_nonneg t l)] at hl
  filter_upwards [eventual_trace_polynomial (phasePolynomial t (2*l+1)),eventual_even_integral t (l+1)] with n hp he
  rw [dist_eq_norm]
  let A := ∫ U : UN (n+1), Complex.exp ((linearEval t (traceVector U):ℂ)*Complex.I) ∂unHaar (n+1)
  let P := ∫ z, evalMixed (phasePolynomial t (2*l+1)) z ∂gaussianProduct k
  let G := ∫ z, Complex.exp ((linearEval t z:ℂ)*Complex.I) ∂gaussianProduct k
  have hA := integral_phase_error (unHaar (n+1)) traceVector continuous_traceVector.measurable t l
     (trace_polynomial_integrable _) (trace_even_integrable t (l+1))
  rw [hp,he] at hA
  have hG := integral_phase_error (gaussianProduct k) id measurable_id t l
     (gaussianProduct_polynomial_integrable _) (gaussian_even_integrable t (l+1))
  change ‖A-P‖ ≤ remainderBound t l at hA
  change ‖G-P‖ ≤ remainderBound t l at hG
  change ‖A-G‖ < ε
  rw [show A-G=(A-P)-(G-P) by ring]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Actual probability law of the first k traces of Haar U(n+1). The
index n+1 avoids the zero-rank exception without changing the limit. -/
def traceLaw (k n : ℕ) : ProbabilityMeasure (TraceSpace k) :=
  ⟨Measure.map (realify ∘ traceVector) (unHaar (n+1)),
    (Measure.isProbabilityMeasure_map_iff
      (continuous_realify.comp continuous_traceVector).aemeasurable).2 inferInstance⟩

/-- Actual independent complex normal law in the same Euclidean coordinates. -/
def gaussianLaw (k : ℕ) : ProbabilityMeasure (TraceSpace k) :=
  ⟨Measure.map realify (gaussianProduct k),
    (Measure.isProbabilityMeasure_map_iff continuous_realify.aemeasurable).2 inferInstance⟩

theorem charFun_traceLaw (n : ℕ) (t : TraceSpace k) :
    charFun (traceLaw k n : Measure (TraceSpace k)) t =
      ∫ U : UN (n+1), Complex.exp ((linearEval t (traceVector U):ℂ)*Complex.I) ∂unHaar (n+1) := by
  rw [charFun_apply]
  change (∫ x : TraceSpace k, Complex.exp (Complex.ofReal ⟪x,t⟫_ℝ * Complex.I)
    ∂Measure.map (realify ∘ traceVector) (unHaar (n+1))) = _
  rw [integral_map (continuous_realify.comp continuous_traceVector).aemeasurable (by fun_prop)]
  simp_rw [Function.comp_apply,inner_realify]

theorem charFun_gaussianLaw (t : TraceSpace k) :
    charFun (gaussianLaw k : Measure (TraceSpace k)) t =
      ∫ z, Complex.exp ((linearEval t z:ℂ)*Complex.I) ∂gaussianProduct k := by
  rw [charFun_apply]
  change (∫ x : TraceSpace k, Complex.exp (Complex.ofReal ⟪x,t⟫_ℝ * Complex.I)
    ∂Measure.map realify (gaussianProduct k)) = _
  rw [integral_map continuous_realify.aemeasurable (by fun_prop)]
  simp_rw [inner_realify]

/-- **Diaconis–Shahshahani joint limit theorem**. The first k power traces
of actual Haar U(N) converge jointly in distribution, as N tends to
infinity, to independent centered complex normals of variances 1,…,k.
This is weak convergence of actual probability measures, not just convergence
of a collection of moments. -/
theorem traceLaw_tendsto_gaussianLaw (k : ℕ) :
    Tendsto (traceLaw k) atTop (𝓝 (gaussianLaw k)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp_rw [charFun_traceLaw,charFun_gaussianLaw]
  exact tendsto_trace_characteristic_integral t

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
