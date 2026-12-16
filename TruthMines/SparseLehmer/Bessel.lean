module

public import TruthMines.SparseLehmer.Modes
public import TruthMines.SparseLehmer.Arguments
public import TruthMines.SparseLehmer.Energy

/-!
# Bessel bound for angular power sums of sparse polynomials

For `k` terms, the squared magnitudes of the pure angular moments divided
by their indices have sum at most `((k+1)π)²`. It suffices to do the
finite Bessel calculation, which we give directly on the interval.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseLehmer

open Real Polynomial Finset MeasureTheory
open scoped ComplexConjugate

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

variable {ι : Type*}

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

end TruthMines.SparseLehmer
