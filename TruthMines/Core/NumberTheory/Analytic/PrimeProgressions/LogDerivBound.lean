module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The logarithmic derivative of a Dirichlet `L`-function near the critical line

For `1 / 2 + δ ≤ Re s ≤ 2` the logarithmic derivative of `poleFreeLFunction χ` is at most
`60 (1 + log N + log (|Im s| + 2)) / δ²` (`norm_logDeriv_poleFreeLFunction_le`), uniformly in the
Dirichlet character `χ` modulo `N`.

The proof bounds `poleFreeLFunction χ` polynomially in `N` and `|s|` by partial summation, bounds it
from below on `Re s = 2`, and applies the Borel–Carathéodory theorem to its logarithm on a disc of
radius `3 / 2` centred on that line. The logarithm exists because there are no zeros with
`Re s > 1 / 2` (`poleFreeLFunction_ne_zero`).

## References

* H. Davenport, *Multiplicative Number Theory*, §§19, 20.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, §§3.9, 14.2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology DirichletCharacter MeasureTheory Set Metric Asymptotics

/-! ## Growth in the half-plane `Re s > 0` -/

/-- Partial sums of an `N`-periodic function stay within `2 N` of their mean value. -/
private theorem norm_sum_sub_mean_le {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (m : ℕ) : ‖∑ k ∈ Finset.Icc 1 m, f k - (∑ a, f a) / N * m‖ ≤ 2 * N := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrange : ∑ k ∈ Finset.range N, f k = ∑ a, f a := by
    refine Finset.sum_bij' (fun k _ => (k : ZMod N)) (fun a _ => a.val)
      (fun _ _ => Finset.mem_univ _) (fun a _ => Finset.mem_range.mpr a.val_lt)
      (fun k hk => ?_) (fun a _ => ?_) (fun _ _ => rfl)
    · exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
    · exact ZMod.natCast_zmod_val a
  let S : ℕ → ℂ := fun m => ∑ k ∈ Finset.range (m + 1), f k
  have hstep (m : ℕ) : S (m + N) = S m + ∑ a, f a := by
    induction m with
    | zero =>
      simp only [S, zero_add, Finset.sum_range_succ, hrange, Finset.sum_range_zero]
      simp [add_comm]
    | succ m ih =>
      have h1 : S (m + 1 + N) = S (m + N) + f ((m + N + 1 : ℕ) : ZMod N) := by
        rw [show m + 1 + N = m + N + 1 by ring]; exact Finset.sum_range_succ _ _
      have h2 : S (m + 1) = S m + f ((m + 1 : ℕ) : ZMod N) := Finset.sum_range_succ _ _
      rw [h1, h2, ih]
      push_cast
      rw [ZMod.natCast_self, add_zero]
      ring
  have hper (q r : ℕ) : S (r + q * N) = S r + q * ∑ a, f a := by
    induction q with
    | zero => simp
    | succ q ih => rw [show r + (q + 1) * N = r + q * N + N by ring, hstep, ih]; push_cast; ring
  have hmean : ‖(∑ a, f a) / N‖ ≤ 1 := by
    rw [norm_div, div_le_one (by simpa using NeZero.pos N)]
    refine (norm_sum_le_of_le _ fun a _ => hf a).trans ?_
    simp
  have hI : ∑ k ∈ Finset.Icc 1 m, f k = S m - f 0 := by
    have : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by ext; simp; omega
    simp only [S]
    rw [this, Finset.sum_insert (by simp)]
    simp
  have hm : m % N + m / N * N = m := Nat.mod_add_div' m N
  have hSr : S (m % N) - f 0 = ∑ k ∈ Finset.Icc 1 (m % N), f k := by
    have : Finset.range (m % N + 1) = insert 0 (Finset.Icc 1 (m % N)) := by ext; simp; omega
    simp only [S]
    rw [this, Finset.sum_insert (by simp)]
    simp
  have hmc : (m : ℂ) = (m % N : ℕ) + (m / N : ℕ) * N := by exact_mod_cast hm.symm
  have key : ∑ k ∈ Finset.Icc 1 m, f k - (∑ a, f a) / N * m =
      ∑ k ∈ Finset.Icc 1 (m % N), f k - (∑ a, f a) / N * (m % N : ℕ) := by
    rw [hI, ← hSr]
    conv_lhs => rw [← hm]
    rw [hper]
    push_cast
    field_simp
    ring
  have hr : ((m % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt m (NeZero.pos N)).le
  rw [key]
  calc _ ≤ ‖∑ k ∈ Finset.Icc 1 (m % N), f k‖ + ‖(∑ a, f a) / N * (m % N : ℕ)‖ := norm_sub_le _ _
    _ ≤ (m % N : ℕ) + 1 * (m % N : ℕ) := by
        gcongr
        · exact (norm_sum_le_of_le (Finset.Icc 1 (m % N)) fun a _ => hf a).trans (by simp)
        · rw [norm_mul, Complex.norm_natCast]
          gcongr
    _ ≤ 2 * N := by linarith

/-- **Continuation by partial summation.** If `∑_{k ≤ m} f k = c m + O(B)`, then `(s - 1) L(f, s)`
continues to a function on `Re s > 0` that is explicitly bounded there. The function `H` below is
the Mellin transform of the remainder in the partial sums. -/
private theorem exists_continuation_of_partialSums (f : ℕ → ℂ) (c : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ m : ℕ, ‖∑ k ∈ Finset.Icc 1 m, f k - c * m‖ ≤ B) (hc : ‖c‖ ≤ 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → ‖H s‖ ≤ (B + 1) / s.re) ∧
      ∀ s : ℂ, 1 < s.re → LSeries f s = c * s / (s - 1) + s * H s := by
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t
  have hgB (t : ℝ) : ‖g t‖ ≤ B + 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht]
      have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans (mem_Ioi.mp ht).le
      have h1 : ‖c * (⌊t⌋₊ : ℂ) - c * t‖ ≤ 1 := by
        rw [← mul_sub, norm_mul]
        have : ‖((⌊t⌋₊ : ℂ) - t)‖ ≤ 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_le]
          constructor <;> linarith [Nat.floor_le ht0, Nat.lt_floor_add_one t]
        nlinarith [norm_nonneg c, norm_nonneg ((⌊t⌋₊ : ℂ) - t)]
      calc _ = ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * ⌊t⌋₊) + (c * (⌊t⌋₊ : ℂ) - c * t)‖ := by ring_nf
        _ ≤ B + 1 := (norm_add_le _ _).trans (add_le_add (hf _) h1)
    · simp only [g, indicator_of_notMem ht, norm_zero]; positivity
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_Ioi
    exact ((measurable_from_nat (f := fun m => ∑ k ∈ Finset.Icc 1 m, f k)).comp
      Nat.measurable_floor).sub (by fun_prop)
  have hgl : LocallyIntegrableOn g (Ioi 0) :=
    ((locallyIntegrable_const (B + 1)).mono hgm.aestronglyMeasurable
      (Eventually.of_forall fun t => (hgB t).trans (le_abs_self _))).locallyIntegrableOn _
  have hgtop : g =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    simp only [neg_zero, Real.rpow_zero]
    exact IsBigO.of_bound (B + 1) (Eventually.of_forall fun t => by simpa using hgB t)
  have hgbot (b : ℝ) : g =O[𝓝[>] 0] fun t : ℝ => t ^ (-b) := by
    refine EventuallyEq.trans_isBigO (f₂ := 0) ?_ (isBigO_zero _ _)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    simp [g, not_lt.mpr (mem_Iio.mp ht).le]
  have hconv (s : ℂ) (hs : 0 < s.re) : MellinConvergent g (-s) :=
    mellinConvergent_of_isBigO_rpow (b := -s.re - 1) hgl hgtop (by simpa using hs) (hgbot _)
      (by simp)
  have hind (s : ℂ) : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • g t) = (Ioi (1 : ℝ)).indicator
      fun t => (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht, smul_eq_mul]
    · simp only [g, indicator_of_notMem ht, smul_zero]
  have hsub : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)
  have hH (s : ℂ) : mellin g (-s) = ∫ t : ℝ in Ioi 1,
      (t : ℂ) ^ (-s - 1) * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t) := by
    rw [mellin, hind, setIntegral_indicator measurableSet_Ioi, hsub]
  refine ⟨fun s => mellin g (-s), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) (b := -s.re - 1) hgl hgtop
      (by simpa using hs) (hgbot _) (by simp)
    exact (h.comp s differentiableAt_id.neg).differentiableWithinAt
  · have hint : IntegrableOn (fun t : ℝ => (B + 1) * t ^ (-s.re - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    have hval : ∫ t : ℝ in Ioi 1, (B + 1) * t ^ (-s.re - 1) = (B + 1) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos]
      simp [div_eq_mul_inv]
    rw [← hval]
    dsimp only
    rw [hH]
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    have h1 := hgB t
    simp only [g, indicator_of_mem ht] at h1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, mul_comm]
    simp only [sub_re, neg_re, one_re]
    gcongr
  · have hs0 : 0 < s.re := by linarith
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
    have hO :
        (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      refine IsBigO.of_bound (B + 1) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]
      calc _ = ‖(∑ k ∈ Finset.Icc 1 n, f k - c * n) + c * n‖ := by ring_nf
        _ ≤ B + 1 * n := by
            refine (norm_add_le _ _).trans (add_le_add (hf n) ?_)
            rw [norm_mul, Complex.norm_natCast]
            gcongr
        _ ≤ (B + 1) * n := by nlinarith
    have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) *
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k - c * t)) (Ioi 1) := by
      have h := hconv s hs0
      rw [MellinConvergent, hind] at h
      have h' := h.mono_set (Ioi_subset_Ioi zero_le_one : Ioi (1 : ℝ) ⊆ Ioi 0)
      exact h'.congr_fun (fun t ht => indicator_of_mem ht _) measurableSet_Ioi
    have hre : (-s).re < -1 := by simpa using hs
    have hC : IntegrableOn (fun t : ℝ => c * (t : ℂ) ^ (-s)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul c
    have hsplit : ∫ t : ℝ in Ioi 1, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) =
        mellin g (-s) + c / (s - 1) := by
      have hval : ∫ t : ℝ in Ioi 1, c * (t : ℂ) ^ (-s) = c / (s - 1) := by
        rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
        have : -s + 1 ≠ 0 := by
          intro h; apply hs1; linear_combination -h
        simp only [ofReal_one, one_cpow]
        field_simp
        ring
      rw [hH, ← hval, ← integral_add hA hC]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_pos.trans ht).ne'
      rw [show -(s + 1) = -s - 1 by ring, Complex.cpow_sub _ _ ht0, Complex.cpow_one]
      field_simp
      ring
    rw [LSeries_eq_mul_integral f zero_le_one hs (hsum s hs) hO, hsplit]
    field_simp
    ring

/-- `|(s - 1) L(s, χ)|` for trivial `χ`, and `|L(s, χ)|` otherwise, is at most `6 N (|s| + 1)²` for
`Re s ≥ 1 / 2`. -/
private theorem norm_poleFreeLFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) : ‖poleFreeLFunction χ s‖ ≤ 6 * N * (‖s‖ + 1) ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  let c : ℂ := (∑ a, χ a) / N
  have hc : ‖c‖ ≤ 1 := by
    simp only [c]
    rw [norm_div, Complex.norm_natCast, div_le_one (by linarith)]
    exact (norm_sum_le_of_le _ fun a _ => χ.norm_le_one a).trans (by simp)
  obtain ⟨H, hHd, hHb, hHs⟩ := exists_continuation_of_partialSums (fun n => χ n) c (2 * N)
    (by positivity) (norm_sum_sub_mean_le χ χ.norm_le_one) hc
    fun s hs => LSeriesSummable_of_one_lt_re χ hs
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hev : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have hsU : s ∈ U := show 0 < s.re by linarith
  have hHs' : ‖H s‖ ≤ 6 * N := by
    refine (hHb s hsU).trans ?_
    rw [div_le_iff₀ hsU]
    nlinarith
  have hL := (differentiable_poleFreeLFunction χ).differentiableOn.analyticOnNhd hU
  have hHa := hHd.analyticOnNhd hU
  have hns := norm_nonneg s
  by_cases hχ : χ = 1
  · have heq : EqOn (poleFreeLFunction χ) (fun z => c * z + (z - 1) * (z * H z)) U := by
      refine hL.eqOn_of_preconnected_of_eventuallyEq ?_ hUc h2 ?_
      · exact (analyticOnNhd_const.mul analyticOnNhd_id).add
          ((analyticOnNhd_id.sub analyticOnNhd_const).mul (analyticOnNhd_id.mul hHa))
      · filter_upwards [hev] with z hz
        have hz1 : z ≠ 1 := by rintro rfl; simp at hz
        have hz2 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        have := hHs z hz
        rw [poleFreeLFunction, ite_eq_left hχ, LFunctionTrivChar₁, Function.update_of_ne hz1,
          LFunctionTrivChar, ← hχ, LFunction_eq_LSeries χ hz, this]
        field_simp
    rw [heq hsU]
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
    calc ‖c * s + (s - 1) * (s * H s)‖ ≤ ‖c‖ * ‖s‖ + ‖s - 1‖ * (‖s‖ * ‖H s‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ 1 * ‖s‖ + (‖s‖ + 1) * (‖s‖ * (6 * N)) := by gcongr
      _ ≤ 6 * N * (‖s‖ + 1) ^ 2 := by nlinarith [mul_nonneg hns hns]
  · have hc0 : c = 0 := by simp only [c]; rw [χ.sum_eq_zero_of_ne_one hχ, zero_div]
    have heq : EqOn (poleFreeLFunction χ) (fun z => z * H z) U := by
      refine hL.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_id.mul hHa) hUc h2 ?_
      filter_upwards [hev] with z hz
      rw [poleFreeLFunction, ite_eq_right hχ, LFunction_eq_LSeries χ hz, hHs z hz, hc0]
      simp
    rw [heq hsU, norm_mul]
    calc ‖s‖ * ‖H s‖ ≤ ‖s‖ * (6 * N) := by gcongr
      _ ≤ 6 * N * (‖s‖ + 1) ^ 2 := by nlinarith [mul_nonneg hns hns]

/-- `|(s - 1) L(s, χ)|` for trivial `χ`, and `|L(s, χ)|` otherwise, is at least `1 / 2` on the line
`Re s = 2`. -/
private theorem half_le_norm_poleFreeLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s.re = 2) : 1 / 2 ≤ ‖poleFreeLFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hL : 1 / 2 ≤ ‖LFunction χ s‖ := by
    have hmul := LSeries.mul_mu_eq_one χ hs1
    have hmu :
        ‖LSeries ((fun n : ℕ => χ n) * fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 2 := by
      have hterm (n : ℕ) : ‖LSeries.term ((fun n : ℕ => χ n) *
          fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, hs, Real.rpow_ofNat, Pi.mul_apply, norm_mul]
          gcongr
          have h1 := χ.norm_le_one n
          have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          nlinarith [norm_nonneg (χ n), norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
      refine (tsum_of_norm_bounded hasSum_zeta_two hterm).trans ?_
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [← LFunction_eq_LSeries χ hs1] at hmul
    have := congrArg norm hmul
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (LFunction χ s)]
  unfold poleFreeLFunction
  split_ifs with hχ
  · have hs' : s ≠ 1 := by rintro rfl; simp at hs1
    rw [LFunctionTrivChar₁, Function.update_of_ne hs', norm_mul]
    have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.re_le_norm (s - 1)
      simp only [sub_re, one_re, hs] at this
      linarith
    subst hχ
    exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  · exact hL

/-! ## Borel–Carathéodory -/

/-- If `f` has no zero in a disc and `|f| ≤ eᴹ |f(centre)|` there, then `f' / f` is `O(M R / δ²)` at
distance `δ` from the boundary. -/
private theorem norm_logDeriv_le_of_norm_le {f : ℂ → ℂ} {c z : ℂ} {R M δ : ℝ} (hM : 0 < M)
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ w ∈ ball c R, f w ≠ 0)
    (hb : ∀ w ∈ ball c R, ‖f w‖ ≤ Real.exp M * ‖f c‖) (hz : ‖z - c‖ ≤ R - δ) :
    ‖logDeriv f z‖ ≤ 8 * M * R / δ ^ 2 := by
  have hR : 0 < R := by linarith [norm_nonneg (z - c)]
  have hcm : c ∈ ball c R := mem_ball_self hR
  have hld : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hg0, hg⟩ := hld.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g (ball c R) := fun w hw =>
    (hg w hw).differentiableAt.differentiableWithinAt
  have hfg (w : ℂ) (hw : w ∈ ball c R) : f w = f c * exp (g w) := by
    have hd (u : ℂ) (hu : u ∈ ball c R) : HasDerivAt (fun u => f u * exp (-g u)) 0 u := by
      have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.mul (hg u hu).neg.cexp
      convert h1 using 1
      rw [logDeriv_apply]
      field_simp [hne u hu]
      ring
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) hw hcm
    simp only [hg0, neg_zero, exp_zero, mul_one] at hconst
    rw [← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ M := by
    have h1 := hb w hw
    have hfc : 0 < ‖f c‖ := norm_pos_iff.mpr (hne c hcm)
    rw [hfg w hw, norm_mul, norm_exp, mul_comm] at h1
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h1 hfc)
  have hbc (w : ℂ) (hw : ‖w - c‖ ≤ R - δ / 2) : ‖g w‖ ≤ 4 * M * R / δ := by
    have hw' : w - c ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hmaps : MapsTo (fun u => c + u) (ball 0 R) (ball c R) := fun u hu => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
    have h := borelCaratheodory_zero (f := fun u => g (c + u)) hM
      (hgd.comp (by fun_prop) hmaps) (fun u hu => hre _ (hmaps hu)) hR hw' (by simpa using hg0)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by linarith) hδ]
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hw), mul_nonneg hM.le (norm_nonneg (w - c)),
      mul_pos hM hδ, mul_pos hM hR, mul_nonneg (mul_nonneg hM.le hδ.le) (sub_nonneg.mpr hw),
      mul_nonneg (mul_nonneg hM.le hR.le) (sub_nonneg.mpr hw)]
  have hsub : closedBall z (δ / 2) ⊆ ball c R := fun w hw => by
    rw [mem_closedBall_iff_norm] at hw
    rw [mem_ball_iff_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub w z c]
  have hzm : z ∈ ball c R := hsub (mem_closedBall_self (by positivity))
  rw [← (hg z hzm).deriv]
  have h := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 4 * M * R / δ) (half_pos hδ)
    (hgd.diffContOnCl_ball hsub) fun w hw => hbc w ?_
  · refine h.trans (le_of_eq ?_)
    field_simp
    ring
  · rw [mem_sphere_iff_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub w z c]

/-- **The logarithmic derivative near the critical line.** For every Dirichlet character `χ` modulo
`N` and `1 / 2 + δ ≤ Re s ≤ 2`, the logarithmic derivative of the pole-free `L`-function of `χ` is
at most `60 (1 + log N + log (|Im s| + 2)) / δ²`. The proof uses that there are no zeros with
`Re s > 1 / 2`. -/
theorem norm_logDeriv_poleFreeLFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {δ : ℝ}
    (hδ : 0 < δ) {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖logDeriv (poleFreeLFunction χ) s‖ ≤
      60 * (1 + Real.log N + Real.log (|s.im| + 2)) / δ ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  set T : ℝ := |s.im| + 2 with hT
  have hT2 : 2 ≤ T := by linarith [abs_nonneg s.im]
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let c : ℂ := 2 + s.im * I
  have hcre : c.re = 2 := by simp [c]
  have hball (w : ℂ) (hw : w ∈ ball c (3 / 2)) : 1 / 2 < w.re ∧ ‖w‖ + 1 ≤ 3 * T := by
    rw [mem_ball_iff_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - c)).trans_lt hw
    rw [sub_re, hcre, abs_lt] at h1
    have h2 : ‖c‖ ≤ 2 + |s.im| := (norm_add_le _ _).trans (by simp)
    have h3 := norm_le_norm_add_norm_sub' w c
    exact ⟨by linarith, by linarith⟩
  have hlog : Real.exp (5 + Real.log N + 2 * Real.log T) = Real.exp 5 * N * T ^ 2 := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith), two_mul, Real.exp_add,
      Real.exp_log (by linarith), sq]
  have h5 : (108 : ℝ) ≤ Real.exp 5 := by
    have := Real.exp_one_gt_d9
    calc (108 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h := norm_logDeriv_le_of_norm_le (f := poleFreeLFunction χ) (c := c) (z := s) (R := 3 / 2)
    (M := 5 + Real.log N + 2 * Real.log T) (by positivity) hδ
    (differentiable_poleFreeLFunction χ).differentiableOn
    (fun w hw => poleFreeLFunction_ne_zero χ (hball w hw).1) (fun w hw => ?_) ?_
  · refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith
  · obtain ⟨hw1, hw2⟩ := hball w hw
    have hhalf := half_le_norm_poleFreeLFunction χ hcre
    calc ‖poleFreeLFunction χ w‖ ≤ 6 * N * (‖w‖ + 1) ^ 2 := norm_poleFreeLFunction_le χ hw1.le
      _ ≤ 6 * N * (3 * T) ^ 2 := by gcongr
      _ = 108 * N * T ^ 2 * (1 / 2) := by ring
      _ ≤ Real.exp 5 * N * T ^ 2 * ‖poleFreeLFunction χ c‖ := by gcongr
      _ = _ := by rw [hlog]
  · have : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith

end TruthMines.Core.NumberTheory.Analytic
