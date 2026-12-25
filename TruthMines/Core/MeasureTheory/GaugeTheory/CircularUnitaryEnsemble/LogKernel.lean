/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.UniformSpace.Dini

/-! # Logarithmic Coulomb kernel on the unitary circle

The regularized kernel has uniformly controlled Fourier polynomials.
The genuine singular kernel and its Haar Fourier coefficients will be
used in the variational proof of the Gross–Witten–Wadia limit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

theorem un1Entry_injective : Function.Injective un1Entry := by
  intro u v h
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  exact h

private theorem un1_infinite : Infinite (UN 1) := by
  let f : ℝ → UN 1 := fun x => un1Scalar (Circle.exp (Real.arctan x)).norm_coe
  apply Infinite.of_injective f
  intro x y h
  have he := congrArg (Complex.arg ∘ un1Entry) h
  simp only [Function.comp_apply,f,un1Entry_scalar] at he
  change Complex.arg (Circle.exp (Real.arctan x)) =
    Complex.arg (Circle.exp (Real.arctan y)) at he
  rw [Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan x,Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two x,Real.pi_pos]),
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan y,Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two y,Real.pi_pos])] at he
  exact Real.arctan_injective he

instance instUnHaarOneNullSingleton : NullSingletonClass (unHaar 1) := by
  constructor
  intro x
  rw [Measure.haar_singleton]
  by_contra h
  let := un1_infinite
  have hh := (Set.infinite_univ : (Set.univ : Set (UN 1)).Infinite).meas_eq_top
    (μ:=unHaar 1) ⟨_,h,fun z _ => (Measure.haar_singleton (unHaar 1) z).ge⟩
  rw [measure_univ] at hh
  exact ENNReal.one_ne_top hh

/-- The logarithmic interaction for two distinct unitary-circle points.
The value on the diagonal is the native total real logarithm at zero;
all singular-kernel integrations below are over atomless measures. -/
def circleLogKernel (u v : UN 1) : ℝ :=
  Real.log ‖un1Entry u-un1Entry v‖

/-- Radial regularization, for 0 ≤ r < 1. -/
def regularLogKernel (r : ℝ) (u v : UN 1) : ℝ :=
  Real.log ‖1-(r:ℂ)*un1Entry u*star (un1Entry v)‖

theorem measurable_circleLogKernel : Measurable (Function.uncurry circleLogKernel) :=
  Real.measurable_log.comp (continuous_norm.comp
    ((continuous_un1Entry.comp continuous_fst).sub
      (continuous_un1Entry.comp continuous_snd))).measurable

private theorem regularArg_norm (r : ℝ) (hr : 0≤r) (u v : UN 1) :
    ‖(r:ℂ)*un1Entry u*star (un1Entry v)‖=r := by
  simp [un1Entry_norm,hr]

theorem regularLogKernel_arg_ne_zero {r : ℝ} (hr : 0≤r) (hr1 : r<1) (u v : UN 1) :
    1-(r:ℂ)*un1Entry u*star (un1Entry v)≠0 := by
  intro h
  have he : (r:ℂ)*un1Entry u*star (un1Entry v)=1 := by linear_combination -h
  have hn := congrArg norm he
  rw [regularArg_norm r hr,norm_one] at hn
  linarith

theorem continuous_regularLogKernel {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    Continuous (Function.uncurry (regularLogKernel r)) := by
  apply continuous_iff_continuousAt.2
  intro p
  let f : UN 1 × UN 1 → ℝ := fun q =>
    ‖1-(r:ℂ)*un1Entry q.1*star (un1Entry q.2)‖
  have hf : Continuous f := continuous_norm.comp (continuous_const.sub
    ((continuous_const.mul (continuous_un1Entry.comp continuous_fst)).mul
      (continuous_star.comp (continuous_un1Entry.comp continuous_snd))))
  exact (Real.continuousAt_log (norm_ne_zero_iff.mpr
    (regularLogKernel_arg_ne_zero hr hr1 p.1 p.2))).comp
    (f:=f) hf.continuousAt

theorem circleLogKernel_symm (u v : UN 1) : circleLogKernel u v = circleLogKernel v u := by
  unfold circleLogKernel
  rw [norm_sub_rev]

theorem circleLogKernel_le (u v : UN 1) : circleLogKernel u v≤Real.log 2 := by
  by_cases h : un1Entry u=un1Entry v
  · simp [circleLogKernel,h,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have h := norm_sub_le (un1Entry u) (un1Entry v)
  rw [un1Entry_norm,un1Entry_norm] at h
  linarith

theorem regularArg_norm_sq (r : ℝ) (u v : UN 1) :
    ‖1-(r:ℂ)*un1Entry u*star (un1Entry v)‖^2 =
      (1-r)^2+r*‖un1Entry u-un1Entry v‖^2 := by
  have harg : Complex.normSq ((r:ℂ)*un1Entry u*star (un1Entry v))=r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    have h : ‖(r:ℂ)*un1Entry u*star (un1Entry v)‖=|r| := by simp [un1Entry_norm]
    rw [h,sq_abs]
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_sub,harg]
  simp only [Complex.normSq_eq_norm_sq,un1Entry_norm,norm_one,one_pow,
    one_mul,Complex.star_def,Complex.conj_re,Complex.mul_re,Complex.mul_im,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The corrected radial kernel is an everywhere continuous, monotonically
decreasing regularization of the off-diagonal Coulomb kernel as r ↑ 1. -/
theorem regularLogKernel_corrected {r : ℝ} (hr : 0<r) (hr1 : r<1) (u v : UN 1) :
    regularLogKernel r u v-Real.log r/2 =
      Real.log (‖un1Entry u-un1Entry v‖^2+(1-r)^2/r)/2 := by
  have hp := norm_pos_iff.mpr (regularLogKernel_arg_ne_zero hr.le hr1 u v)
  have he : ‖1-(r:ℂ)*un1Entry u*star (un1Entry v)‖^2 =
      r*(‖un1Entry u-un1Entry v‖^2+(1-r)^2/r) := by
    rw [regularArg_norm_sq]
    field_simp
    ring
  have hs : 0<‖un1Entry u-un1Entry v‖^2+(1-r)^2/r := by positivity
  have hl := congrArg Real.log he
  rw [Real.log_pow,Real.log_mul hr.ne' hs.ne'] at hl
  unfold regularLogKernel
  norm_num at hl
  simp only [Complex.star_def] at hl ⊢
  linarith

theorem circleLogKernel_le_regular_corrected {r : ℝ} (hr : 0<r) (hr1 : r<1)
    {u v : UN 1} (huv : u≠v) :
    circleLogKernel u v≤regularLogKernel r u v-Real.log r/2 := by
  rw [regularLogKernel_corrected hr hr1]
  have hp : 0<‖un1Entry u-un1Entry v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => huv (un1Entry_injective h)))
  have h := Real.log_le_log (show 0<‖un1Entry u-un1Entry v‖^2 by positivity)
    (show ‖un1Entry u-un1Entry v‖^2≤
      ‖un1Entry u-un1Entry v‖^2+(1-r)^2/r by
        exact le_add_of_nonneg_right (by positivity))
  rw [Real.log_pow] at h
  unfold circleLogKernel
  norm_num at h
  linarith

/-- Degree-m negative Fourier polynomial of the radial Coulomb kernel. -/
def regularLogPolynomial (r : ℝ) (m : ℕ) (u v : UN 1) : ℝ :=
  -∑ k ∈ Finset.range m, r^(k+1)/(k+1:ℕ) *
    ((un1Entry u)^(k+1)*star ((un1Entry v)^(k+1))).re

private theorem logTaylor_negative (r : ℝ) (m : ℕ) (u v : UN 1) :
    (Complex.logTaylor (m+1) (-(r:ℂ)*un1Entry u*star (un1Entry v))).re =
      regularLogPolynomial r m u v := by
  rw [Complex.logTaylor,Finset.sum_range_succ']
  simp only [Nat.cast_zero,div_zero,add_zero,Complex.re_sum,regularLogPolynomial,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (-1:ℂ)^(k+1+1)*(-(r:ℂ)*un1Entry u*star (un1Entry v))^(k+1) =
      -((r:ℂ)^(k+1)*un1Entry u^(k+1)*star (un1Entry v^(k+1))) := by
    rw [show -(r:ℂ)*un1Entry u*star (un1Entry v) =
      -((r:ℂ)*un1Entry u*star (un1Entry v)) by ring,
      pow_succ (-1:ℂ),neg_pow]
    have hh : (-1:ℂ)^(k+1)*(-1)^(k+1)=1 := by rw [← mul_pow]; norm_num
    calc _ = -((r:ℂ)*un1Entry u*star (un1Entry v))^(k+1) := by
          linear_combination (-((r:ℂ)*un1Entry u*star (un1Entry v))^(k+1))*hh
      _ = _ := by simp only [mul_pow,star_pow]
  rw [hs]
  rw [show -((r:ℂ)^(k+1)*un1Entry u^(k+1)*star (un1Entry v^(k+1))) / (↑(k+1):ℂ) =
      (-(r^(k+1)/(k+1:ℕ):ℝ):ℂ) *
        (un1Entry u^(k+1)*star (un1Entry v^(k+1))) by push_cast; ring]
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_mul]

theorem regularLogPolynomial_error {r : ℝ} (hr : 0≤r) (hr1 : r<1)
    (m : ℕ) (u v : UN 1) :
    |regularLogKernel r u v-regularLogPolynomial r m u v|≤
      r^(m+1)*(1-r)⁻¹/(m+1) := by
  let z := -(r:ℂ)*un1Entry u*star (un1Entry v)
  have hz : ‖z‖=r := by
    dsimp [z]
    simp [un1Entry_norm,hr]
  have h := Complex.norm_log_sub_logTaylor_le m (z:=z) (by rw [hz]; exact hr1)
  rw [hz] at h
  have he := (Complex.abs_re_le_norm (Complex.log (1+z)-Complex.logTaylor (m+1) z)).trans h
  rw [Complex.sub_re,Complex.log_re,logTaylor_negative] at he
  simpa [regularLogKernel,z,sub_eq_add_neg,neg_mul] using he

theorem continuous_regularLogPolynomial (r : ℝ) (m : ℕ) :
    Continuous (Function.uncurry (regularLogPolynomial r m)) := by
  unfold Function.uncurry regularLogPolynomial
  apply Continuous.neg
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (Complex.continuous_re.comp
    (((continuous_un1Entry.comp continuous_fst).pow _).mul
      (continuous_star.comp ((continuous_un1Entry.comp continuous_snd).pow _))))


theorem polynomial_error_tendsto {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    Tendsto (fun m : ℕ => r^(m+1)*(1-r)⁻¹/(m+1)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
  have h' : Tendsto (fun m : ℕ => r^(m+1)*(1-r)⁻¹) atTop (𝓝 0) := by
    simp_rw [pow_succ]
    simpa using (h.mul_const r).mul_const (1-r)⁻¹
  apply squeeze_zero (fun _ => by positivity) (fun m => ?_) h'
  apply div_le_self (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) m]

private theorem continuous_regularLogKernel_left {r : ℝ} (hr : 0≤r) (hr1 : r<1)
    (u : UN 1) : Continuous (regularLogKernel r u) :=
  (continuous_regularLogKernel hr hr1).comp (continuous_const.prodMk continuous_id)

private theorem continuous_regularLogPolynomial_left (r : ℝ) (m : ℕ) (u : UN 1) :
    Continuous (regularLogPolynomial r m u) :=
  (continuous_regularLogPolynomial r m).comp (continuous_const.prodMk continuous_id)

theorem integral_regularLogPolynomial_tendsto (μ : Measure (UN 1)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0≤r) (hr1 : r<1) (u : UN 1) {f : UN 1 → ℝ} (hf : Continuous f)
    (hb : ∀ v, ‖f v‖≤1) :
    Tendsto (fun m : ℕ => ∫ v, regularLogPolynomial r m u v*f v ∂μ) atTop
      (𝓝 (∫ v, regularLogKernel r u v*f v ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (polynomial_error_tendsto hr hr1)
  have hi : Integrable (fun v => regularLogKernel r u v*f v) μ :=
    ((continuous_regularLogKernel_left hr hr1 u).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hip : Integrable (fun v => regularLogPolynomial r m u v*f v) μ :=
    ((continuous_regularLogPolynomial_left r m u).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hip hi]
  have hh := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun v => regularLogPolynomial r m u v*f v-regularLogKernel r u v*f v)
    (C:=r^(m+1)*(1-r)⁻¹/(m+1)) (ae_of_all _ (fun v => ?_))
  · simpa [measureReal_def] using hh
  rw [← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _)).trans
    (by rw [mul_one]; exact regularLogPolynomial_error hr hr1 m u v)

private theorem integral_real_mixed (a b : ℕ) (c : ℂ) :
    (∫ v : UN 1, (c*(un1Entry v^a*star (un1Entry v^b))).re ∂unHaar 1) =
      (c*(if a=b then 1 else 0)).re := by
  have hc : Continuous (fun v : UN 1 => c*(un1Entry v^a*star (un1Entry v^b))) :=
    continuous_const.mul ((continuous_un1Entry.pow _).mul
      (continuous_star.comp (continuous_un1Entry.pow _)))
  have hi := hc.integrable_of_hasCompactSupport (μ:=unHaar 1) (HasCompactSupport.of_compactSpace _)
  change (∫ v : UN 1, RCLike.re (c*(un1Entry v^a*star (un1Entry v^b))) ∂unHaar 1) = _
  rw [integral_re hi,integral_const_mul]
  simp_rw [star_pow]
  rw [integral_un1Entry_mixed]
  rfl

private theorem integral_real_harmonic (a : ℕ) (ha : 0<a) (u : UN 1) :
    (∫ v : UN 1, (un1Entry u^a*star (un1Entry v^a)).re ∂unHaar 1)=0 := by
  have h := integral_real_mixed 0 a (un1Entry u^a)
  simpa [ha.ne,Ne.symm ha.ne] using h

theorem integral_regularLogPolynomial (r : ℝ) (m : ℕ) (u : UN 1) :
    (∫ v, regularLogPolynomial r m u v ∂unHaar 1)=0 := by
  unfold regularLogPolynomial
  rw [integral_neg,integral_finsetSum]
  · simp_rw [integral_const_mul,integral_real_harmonic _ (Nat.succ_pos _) u,mul_zero]
    simp
  intro k _
  exact (continuous_const.mul (Complex.continuous_re.comp
    (continuous_const.mul (continuous_star.comp (continuous_un1Entry.pow _))))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_regularLogKernel {r : ℝ} (hr : 0≤r) (hr1 : r<1) (u : UN 1) :
    (∫ v, regularLogKernel r u v ∂unHaar 1)=0 := by
  have h := integral_regularLogPolynomial_tendsto (unHaar 1) hr hr1 u
    (f:=fun _ => 1) continuous_const (by simp)
  simp_rw [mul_one,integral_regularLogPolynomial] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem norm_real_harmonic_le (j : ℕ) (v : UN 1) :
    ‖(un1Entry v^j).re‖≤1 := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (by simp [un1Entry_norm])

private theorem integral_real_harmonic_product (a j : ℕ) (ha : 0<a) (u : UN 1) :
    (∫ v : UN 1, (un1Entry u^a*star (un1Entry v^a)).re*(un1Entry v^j).re ∂unHaar 1) =
      if a=j then (un1Entry u^a).re/2 else 0 := by
  have he (v : UN 1) :
      (un1Entry u^a*star (un1Entry v^a)).re*(un1Entry v^j).re =
        ((un1Entry u^a*(un1Entry v^j*star (un1Entry v^a))).re+
          (un1Entry u^a*(un1Entry v^0*star (un1Entry v^(a+j)))).re)/2 := by
    simp only [pow_zero,pow_add,star_mul,one_mul,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  simp_rw [he,div_eq_mul_inv,integral_mul_const]
  have hi (b c : ℕ) : Integrable (fun v : UN 1 =>
      (un1Entry u^a*(un1Entry v^b*star (un1Entry v^c))).re) (unHaar 1) :=
    (Complex.continuous_re.comp (continuous_const.mul ((continuous_un1Entry.pow _).mul
      (continuous_star.comp (continuous_un1Entry.pow _))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hi j a) (hi 0 (a+j)),integral_real_mixed,integral_real_mixed]
  have hne : 0≠a+j := by omega
  rw [ite_eq_right hne]
  by_cases h : a=j
  · simp [h]
  · simp [h,Ne.symm h]

private theorem integral_regularLogPolynomial_harmonic (r : ℝ) (m j : ℕ)
    (hj : 0<j) (hm : j≤m) (u : UN 1) :
    (∫ v, regularLogPolynomial r m u v*(un1Entry v^j).re ∂unHaar 1) =
      -(r^j/j * (un1Entry u^j).re/2) := by
  simp only [regularLogPolynomial,neg_mul,Finset.sum_mul,integral_neg]
  rw [integral_finsetSum]
  · simp_rw [mul_assoc,integral_const_mul,integral_real_harmonic_product _ _ (Nat.succ_pos _) u]
    rw [Finset.sum_eq_single (j-1)]
    · have h : (j-1).succ=j := by omega
      have h' : j-1+1=j := by omega
      simp only [h,h',ite_true]
      ring
    · intro k hk hne
      have h : k+1≠j := by omega
      simp [h]
    · intro h
      exfalso
      apply h
      exact Finset.mem_range.mpr (by omega)
  intro k _
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
    (continuous_star.comp (continuous_un1Entry.pow _))))).mul
      (Complex.continuous_re.comp (continuous_un1Entry.pow _))

/-- Exact cosine Fourier coefficient of the regularized interaction. -/
theorem integral_regularLogKernel_harmonic {r : ℝ} (hr : 0≤r) (hr1 : r<1)
    (j : ℕ) (hj : 0<j) (u : UN 1) :
    (∫ v, regularLogKernel r u v*(un1Entry v^j).re ∂unHaar 1) =
      -(r^j/j * (un1Entry u^j).re/2) := by
  have h := integral_regularLogPolynomial_tendsto (unHaar 1) hr hr1 u
    (Complex.continuous_re.comp (continuous_un1Entry.pow j)) (norm_real_harmonic_le j)
  have he : (fun m : ℕ => ∫ v, regularLogPolynomial r m u v*(un1Entry v^j).re ∂unHaar 1)
      =ᶠ[atTop] fun _ => -(r^j/j*(un1Entry u^j).re/2) := by
    filter_upwards [eventually_ge_atTop j] with m hm
    exact integral_regularLogPolynomial_harmonic r m j hj hm u
  exact tendsto_nhds_unique (h.congr' he) tendsto_const_nhds

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
