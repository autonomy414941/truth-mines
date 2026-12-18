module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular modes and Bessel bound for sparse polynomials

Elementary Fourier modes on `[0, 2π]`, Descartes' rule of signs along a ray
for unwrapped argument variation of a sparse polynomial, and the resulting
finite Bessel bound for angular power sums.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.MahlerMeasure.LogKernel

open Real Polynomial Finset MeasureTheory intervalIntegral
open scoped Classical ComplexConjugate

def turn (t : ℝ) : ℂ := Complex.exp (↑t * Complex.I)
def mode (n : ℕ) (t : ℝ) : ℂ := conj (turn t ^ n)
private def saw (z : ℂ) (t : ℝ) : ℂ := ↑(-(z * turn t)).arg

@[fun_prop] lemma turn_cont : Continuous turn := by unfold turn; fun_prop

@[fun_prop] lemma mode_cont (n : ℕ) : Continuous (mode n) := by unfold mode; fun_prop

private lemma turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  rw [turn, turn, turn, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma norm_turn (s : ℝ) : ‖turn s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma turn_zero : turn 0 = 1 := by simp [turn]

private lemma turn_period : turn (2 * π) = 1 := by
  simpa only [turn, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

private lemma mode_exp (n : ℕ) (t : ℝ) : mode n t =
    Complex.exp ((t : ℂ) * (-(n : ℂ) * Complex.I)) := by
  rw [mode, turn, ← Complex.exp_nat_mul, ← Complex.exp_conj, map_mul, map_mul,
    map_natCast, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

private lemma mode_hasDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (mode n) (mode n t * (-(n : ℂ) * Complex.I)) t := by
  simp_rw [funext (mode_exp n)]
  simpa only [id_eq, Complex.ofReal_one, one_mul] using
    ((hasDerivAt_id' t).ofReal_comp.mul_const (-(n : ℂ) * Complex.I)).cexp

private lemma conj_mode_hasDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ conj (mode n x)) (conj (mode n t) * (n * Complex.I)) t := by
  simp only [mode, starRingEnd_self_apply, turn, ← Complex.exp_nat_mul]
  convert! (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_mul
    (n : ℂ)).cexp using 1
  simp

private lemma periodic_derivative (f : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hd : ∀ t, HasDerivAt f (f t * c) t) (he : f (2 * π) = f 0) :
    ∫ t in (0 : ℝ)..(2 * π), f t = 0 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have h := integral_eq_sub_of_hasDerivAt (f := f) (f' := fun t ↦ f t * c)
    (a := 0) (b := 2 * π) (fun t _ ↦ hd t) ((hf.mul continuous_const).intervalIntegrable _ _)
  rw [he, sub_self, intervalIntegral.integral_mul_const] at h
  exact (mul_eq_zero.mp h).resolve_right hc

lemma mode_orthogonal (n m : ℕ) :
    ∫ t in (0 : ℝ)..(2 * π), mode n t * conj (mode m t) =
      if n = m then (↑(2 * π) : ℂ) else 0 := by
  split_ifs with h
  · subst m
    have he (t : ℝ) : mode n t * conj (mode n t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mode, Complex.norm_conj, norm_pow,
        norm_turn, one_pow, one_pow, Complex.ofReal_one]
    simp only [he, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · have hc : (((m : ℂ) - n) * Complex.I) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) Complex.I_ne_zero
    apply periodic_derivative _ _ hc
    · intro t
      convert! (mode_hasDeriv n t).mul (conj_mode_hasDeriv m t) using 1
      ring
    · rw [mode, mode, mode, mode, turn_zero, turn_period]

private lemma mode_integral {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * π), mode n t = 0 := by
  apply periodic_derivative (mode n) _ (mul_ne_zero
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) Complex.I_ne_zero) (mode_hasDeriv n)
  rw [mode, mode, turn_zero, turn_period]

private lemma saw_base {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * π)) :
    saw 1 t = ↑(t - π) := by
  have he : -(1 * turn t) = turn (t - π) := by
    rw [sub_eq_add_neg, turn_add]
    have he : turn (-π) = -1 := by
      rw [turn, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
    simp [he]
  rw [saw, he, turn, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma saw_base_integral {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * π), saw 1 t * mode n t = (↑(2 * π) : ℂ) * Complex.I / n := by
  let f := fun t : ℝ ↦ (↑(t - π) : ℂ) * mode n t
  have he : (∫ t in (0 : ℝ)..(2 * π), saw 1 t * mode n t) = ∫ t in (0 : ℝ)..(2 * π), f t := by
    apply integral_congr_uIoo
    rw [Set.uIoo_of_lt two_pi_pos]
    intro t ht
    simp only [f, saw_base ht]
  rw [he]
  have hc : Continuous f := by unfold f; fun_prop
  let c := -(n : ℂ) * Complex.I
  have hd (t : ℝ) : HasDerivAt f (mode n t + f t * c) t := by
    convert! (((hasDerivAt_id' t).sub_const π).ofReal_comp.mul (mode_hasDeriv n t)) using 1
    simp [f, c, mul_assoc]
  have hi := integral_eq_sub_of_hasDerivAt (f := f) (f' := fun t ↦ mode n t + f t * c)
    (a := 0) (b := 2 * π) (fun t _ ↦ hd t)
    (((mode_cont n).add (hc.mul continuous_const)).intervalIntegrable _ _)
  rw [integral_add ((mode_cont n).intervalIntegrable _ _)
    ((hc.intervalIntegrable _ _).mul_const c), mode_integral hn, zero_add,
    intervalIntegral.integral_mul_const] at hi
  apply mul_right_cancel₀ (show c ≠ 0 from mul_ne_zero
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) Complex.I_ne_zero)
  rw [hi]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [f, c, mode, turn_period, turn_zero, one_pow, map_one, mul_one, Complex.ofReal_sub,
    Complex.ofReal_zero]
  field_simp
  linear_combination ↑(2 * π) * Complex.I_sq

private lemma saw_integrable (z : ℂ) : IntervalIntegrable (saw z) volume 0 (2 * π) := by
  apply (intervalIntegrable_const (c := π)).mono_fun
  · unfold saw
    exact (Complex.measurable_ofReal.comp
      (Complex.measurable_arg.comp (show Measurable fun t ↦ -(z * turn t) by fun_prop))).aestronglyMeasurable
  · filter_upwards with t
    rw [saw, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact Complex.abs_arg_le_pi _

private lemma phase_turn {z : ℂ} (hz : z ≠ 0) : phase z = turn z.arg := by
  rw [phase, div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

private lemma saw_integral {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * π), saw z t * mode n t =
      phase z ^ n * ((↑(2 * π) : ℂ) * Complex.I / n) := by
  let g := fun t ↦ saw 1 t * mode n t
  have hper : Function.Periodic g (2 * π) := by
    intro t
    simp [g, saw, mode, turn_add, turn_period]
  have he (t : ℝ) : saw z t * mode n t = phase z ^ n * g (z.arg + t) := by
    have hs : saw z t = saw 1 (z.arg + t) := by
      rw [saw, saw, turn_add, one_mul,
        ← Complex.arg_real_mul (-(turn z.arg * turn t)) (norm_pos_iff.mpr hz),
        mul_neg, ← mul_assoc,
        show (‖z‖ : ℂ) * turn z.arg = z from Complex.norm_mul_exp_arg_mul_I z]
    rw [hs, phase_turn hz]
    have hu : turn z.arg ^ n * conj (turn z.arg ^ n) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_turn, one_pow, one_pow,
        Complex.ofReal_one]
    unfold g
    rw [mode, mode, turn_add, mul_pow, map_mul]
    linear_combination -saw 1 (z.arg + t) * conj (turn t ^ n) * hu
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_comp_add_left, add_zero,
    hper.intervalIntegral_add_eq _ 0, zero_add]
  unfold g
  rw [saw_base_integral hn]

private lemma signVariations_le (Q : ℝ[X]) : Q.signVariations ≤ #Q.support := by
  induction hn : #Q.support using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases h : Q = 0
    · simp [h]
    have he := (card_support_eraseLead_add_one h).trans hn
    exact Q.signVariations_le_eraseLead_succ.trans
      ((Nat.add_le_add_right (ih _ (by omega : #Q.eraseLead.support < n) _ rfl) 1).trans he.le)

private def realPart (P : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, monomial i (P.coeff i).re

private lemma coeff_realPart (P : ℂ[X]) (i : ℕ) :
    (realPart P).coeff i = (P.coeff i).re := by
  rw [realPart, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Complex.zero_re]

private lemma realPart_support (P : ℂ[X]) : (realPart P).support ⊆ P.support := by
  intro i hi
  rw [mem_support_iff, coeff_realPart] at hi
  exact mem_support_iff.mpr fun h ↦ hi (by rw [h, Complex.zero_re])

private lemma eval_realPart (P : ℂ[X]) (x : ℝ) :
    (realPart P).eval x = (P.eval (x : ℂ)).re := by
  rw [realPart, eval_finsetSum]
  conv_rhs => rw [P.as_sum_support]
  simp only [eval_finsetSum, eval_monomial, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal]

private lemma realPart_ne_zero {P : ℂ[X]} (hm : P.Monic) : realPart P ≠ 0 := by
  intro h
  have he := coeff_realPart P P.natDegree
  rw [h, coeff_zero, hm.coeff_natDegree, Complex.one_re] at he
  exact zero_ne_one he

private lemma count_crossings (Q : ℝ[X]) (hQ : Q ≠ 0) (k : ℕ) (hk : #Q.support ≤ k)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Set.Icc 0 1)) (h0 : F 0 = 0)
    (hz : ∀ t ∈ Set.Ioo 0 1, cos (F t) = 0 → Q.eval ((1 - t) / t) = 0) :
    |F 1| ≤ (k + 1 : ℝ) * π := by
  by_contra! h
  have hlevel (i : ℕ) (hi : i ∈ range (k + 1)) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, |F t| = π / 2 + i * π := by
    have hle : (i : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hlt : π / 2 + i * π < |F 1| := by nlinarith [Real.pi_pos]
    have hg : |F 0| < π / 2 + i * π := by rw [h0, abs_zero]; positivity
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Icc zero_le_one hc.abs
      (show π / 2 + i * π ∈ Set.Icc |F 0| |F 1| from ⟨hg.le, hlt.le⟩)
    change |F t| = _ at he
    refine ⟨t, ⟨lt_of_le_of_ne ht ?_, lt_of_le_of_ne ht' ?_⟩, he⟩
    · rintro rfl
      exact hg.ne he
    · rintro rfl
      exact hlt.ne he.symm
  choose! t ht he using hlevel
  let R := (Q.roots.filter fun x ↦ 0 < x).toFinset
  have hR : #R ≤ k := by
    have hb := Q.roots_countP_pos_le_signVariations
    rw [Multiset.countP_eq_card_filter] at hb
    exact (Multiset.toFinset_card_le _).trans (hb.trans ((signVariations_le _).trans hk))
  have hin : #(range (k + 1)) ≤ #R := by
    refine card_le_card_of_injOn (fun i ↦ (1 - t i) / t i) (fun i hi ↦ ?_) ?_
    · have hcos : cos (F (t i)) = 0 := by
        rw [← cos_abs, he i hi, cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨(mem_roots hQ).mpr (hz _ (ht i hi) hcos),
          div_pos (sub_pos.mpr (ht i hi).2) (ht i hi).1⟩)
    · intro i hi j hj hij
      have hh := (div_eq_div_iff (ht i hi).1.ne' (ht j hj).1.ne').mp hij
      have heq : t i = t j := by linarith
      have ha := he i hi
      rw [heq, he j hj] at ha
      exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ Real.pi_ne_zero
        (add_left_cancel ha.symm))
  rw [card_range] at hin
  omega

variable {ι : Type*}

private lemma rotated_product (s : Finset ι) (f : ι → ℂ) (z : ℂ) :
    (∏ x ∈ s, (X - C (f x))).scaleRoots z = ∏ x ∈ s, (X - C (f x * z)) := by
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, ih]

private lemma prod_re_zero (s : Finset ι) (g : ι → ℂ)
    (h : cos (∑ x ∈ s, (g x).arg) = 0) : (∏ x ∈ s, g x).re = 0 := by
  have he : (↑(∏ x ∈ s, ‖g x‖) : ℂ) *
      Complex.exp (↑(∑ x ∈ s, (g x).arg) * Complex.I) = ∏ x ∈ s, g x := by
    rw [Complex.ofReal_prod, Complex.ofReal_sum, sum_mul, Complex.exp_sum,
      ← prod_mul_distrib]
    exact prod_congr rfl fun x _ ↦ Complex.norm_mul_exp_arg_mul_I _
  rw [← he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h, mul_zero]

private def segment (w : ℂ) (t : ℝ) : ℂ := ↑(1 - t) - t * w

private lemma arg_segment {w : ℂ} (hw : w.im ≠ 0) :
    ContinuousOn (fun t ↦ (segment w t).arg) (Set.Icc 0 1) := by
  intro t _
  have hm : segment w t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases ht : t = 0
    · simp [segment, ht]
    · right
      simp [segment, ht, hw]
  exact (Complex.continuousAt_arg hm).comp_continuousWithinAt
    (by unfold segment; fun_prop)

private lemma segment_zeros (s : Finset ι) (g : ι → ℂ) {t : ℝ} (ht : 0 < t)
    (hz : cos (∑ x ∈ s, (segment (g x) t).arg) = 0) :
    (realPart (∏ x ∈ s, (X - C (g x)))).eval ((1 - t) / t) = 0 := by
  have hprod : ∏ x ∈ s, segment (g x) t = (↑(t ^ #s) : ℂ) *
      ∏ x ∈ s, (↑((1 - t) / t) - g x) := by
    rw [Complex.ofReal_pow, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [mul_sub, Complex.ofReal_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
    rfl
  have he := prod_re_zero s (fun x ↦ segment (g x) t) hz
  rw [hprod, Complex.re_ofReal_mul] at he
  rw [eval_realPart, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht.ne')

private theorem sum_arg_le (s : Finset ι) (f : ι → ℂ) (z : ℂ) (k : ℕ)
    (hk : #(∏ x ∈ s, (X - C (f x))).support ≤ k)
    (h : ∀ x ∈ s, (f x * z).im ≠ 0) :
    |∑ x ∈ s, (-(f x * z)).arg| ≤ (k + 1 : ℝ) * π := by
  let Q : ℂ[X] := ∏ x ∈ s, (X - C (f x * z))
  have hQ : #(realPart Q).support ≤ k := by
    apply (card_le_card (realPart_support Q)).trans
    unfold Q
    rw [← rotated_product]
    exact (card_le_card (support_scaleRoots_le _ _)).trans hk
  let F := fun t ↦ ∑ x ∈ s, (segment (f x * z) t).arg
  have hc : ContinuousOn F (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun i hi ↦ arg_segment (h i hi)
  have he := count_crossings (realPart Q) (realPart_ne_zero (monic_prod_X_sub_C _ _)) k hQ F hc
    (by simp [F, segment]) (fun t ht ↦ segment_zeros s (fun x ↦ f x * z) ht.1)
  simpa only [F, segment, sub_self, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub]
    using he

private def test (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ S, conj (c n) * mode n t

@[fun_prop] private lemma test_cont (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (test S c) := by unfold test; fun_prop

private lemma mode_test (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) (hn : n ∈ S) :
    ∫ t in (0 : ℝ)..(2 * π), mode n t * conj (test S c t) = c n * ↑(2 * π) := by
  have he (t : ℝ) : mode n t * conj (test S c t) =
      ∑ m ∈ S, c m * (mode n t * conj (mode m t)) := by
    simp only [test, map_sum, map_mul, starRingEnd_self_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul, mode_orthogonal]
  simp [mul_ite, hn]

private lemma test_sq (S : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(2 * π), ‖test S c t‖ ^ 2 = (2 * π) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  have he (t : ℝ) : (↑(‖test S c t‖ ^ 2) : ℂ) =
      ∑ n ∈ S, conj (c n) * (mode n t * conj (test S c t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_lhs => lhs; rw [test]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun n _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [intervalIntegral.integral_const_mul, mode_test S c n hn, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_comm]

private lemma finite_bessel (S : Finset ℕ) (c : ℕ → ℂ) (g : ℝ → ℂ) (B : ℝ)
    (hg : IntervalIntegrable g volume 0 (2 * π))
    (hB : ∀ᵐ t : ℝ, ‖g t‖ ≤ B)
    (hc : ∀ n ∈ S, ∫ t in (0 : ℝ)..(2 * π), g t * mode n t = c n * (↑(2 * π) * Complex.I)) :
    ∑ n ∈ S, ‖c n‖ ^ 2 ≤ B ^ 2 := by
  have he (t : ℝ) : test S c t * g t =
      ∑ n ∈ S, conj (c n) * (g t * mode n t) := by
    rw [test, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hi : ∫ t in (0 : ℝ)..(2 * π), test S c t * g t =
      (↑(∑ n ∈ S, ‖c n‖ ^ 2) : ℂ) * (↑(2 * π) * Complex.I) := by
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum
        (fun n _ ↦ (hg.mul_continuousOn (mode_cont n).continuousOn).const_mul _),
      Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral.integral_const_mul, hc n hn, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hl : ∀ᵐ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (2 * π) →
      ‖test S c t * g t‖ ≤ (‖test S c t‖ ^ 2 + B ^ 2) / 2 := by
    filter_upwards [hB] with t ht _
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (test S c t)),
      sq_nonneg (‖test S c t‖ - B)]
  have h := intervalIntegral.norm_integral_le_of_norm_le two_pi_pos.le hl
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hi, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos two_pi_pos, abs_of_nonneg (by positivity),
    intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    test_sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ two_pi_pos
  linarith

private lemma regular_ray {z : ℂ} (hz : z ≠ 0) : ∀ᵐ t : ℝ, (z * turn t).im ≠ 0 := by
  have he (t : ℝ) : (z * turn t).im = ‖z‖ * sin (z.arg + t) := by
    have hh : z * turn t = (‖z‖ : ℂ) * turn (z.arg + t) := by
      rw [turn_add, ← mul_assoc, show (‖z‖ : ℂ) * turn z.arg = z from
        Complex.norm_mul_exp_arg_mul_I z]
    rw [hh, Complex.im_ofReal_mul, turn, Complex.exp_ofReal_mul_I_im]
  have hm : ∀ᵐ t : ℝ, ∀ n : ℤ, t ≠ n * π - z.arg :=
    ae_all_iff.mpr fun _ ↦ Measure.ae_ne _ _
  filter_upwards [hm] with t ht
  rw [he]
  apply mul_ne_zero (norm_ne_zero_iff.mpr hz)
  intro hzero
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hzero
  exact ht n (by linarith)

/-- Bessel bound for the angular power sums of a `k`-sparse monic polynomial. -/
theorem sparse_bessel {s : Finset ι} {f : ι → ℂ} (hf : ∀ x ∈ s, f x ≠ 0) {k : ℕ}
    (hk : #(∏ x ∈ s, (X - C (f x))).support ≤ k) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) :
    ∑ n ∈ S, ‖moment s (phase ∘ f) n / (n : ℂ)‖ ^ 2 ≤ ((k + 1 : ℝ) * π) ^ 2 := by
  let g := fun t ↦ ∑ x ∈ s, saw (f x) t
  refine finite_bessel S _ g _ ?_ ?_ ?_
  · convert! IntervalIntegrable.sum s
      (f := fun x ↦ saw (f x)) (fun x _ ↦ saw_integrable (f x)) using 1
    funext t
    exact (Finset.sum_apply _ _ _).symm
  · have hm : ∀ᵐ t : ℝ, ∀ x ∈ s, (f x * turn t).im ≠ 0 :=
      (ae_ball_iff s.countable_toSet).mpr fun x hx ↦ regular_ray (hf x hx)
    filter_upwards [hm] with t ht
    dsimp [g, saw]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact sum_arg_le s f _ k hk ht
  · intro n hn
    simp only [g, sum_mul, moment, Function.comp_apply, sum_div]
    rw [intervalIntegral.integral_finsetSum
      (fun x _ ↦ (saw_integrable _).mul_continuousOn (mode_cont n).continuousOn)]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [saw_integral (hf x hx) (hS n hn)]
    ring

end TruthMines.Core.NumberTheory.MahlerMeasure.LogKernel
