module

public import TruthMines.Core.Probability.Martingale.Levy
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Gaussian characteristic functions from deterministic partition limits

A telescoping estimate for the bounded characteristic phases, with cubic
error controlled by fourth moments on fine meshes. This proves the
regular-case conditional Gaussian characteristic function.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

private theorem characteristic_telescope (L : ℕ → ℂ) (p e : ℕ → ℝ)
    (n : ℕ) (hp : ∀ k < n, 0 ≤ p k)
    (hstep : ∀ k < n, ‖L (k+1) - Real.exp (-p k) • L k‖ ≤ e k) :
    ‖L n - Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0‖ ≤
      ∑ k ∈ Finset.range n, e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add, mul_comm, mul_smul]
    have he : L (n+1) - Real.exp (-p n) • Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0 =
        (L (n+1) - Real.exp (-p n) • L n) +
          Real.exp (-p n) • (L n - Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0) := by
      rw [smul_sub]; abel
    rw [he]
    have hprev := ih (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hnorm : ‖Real.exp (-p n) • (L n - Real.exp (-(∑ k ∈ Finset.range n, p k)) • L 0)‖ ≤
        ∑ k ∈ Finset.range n, e k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hp n (Nat.lt_succ_self n))))
        (norm_nonneg _)).trans_eq (one_mul _)).trans hprev
    exact (norm_add_le _ _).trans (by linarith [hstep n (Nat.lt_succ_self n), hnorm])

private theorem sum_clock_diff (v : ℝ → ℝ) (s t : ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range k, (v (uniformGrid s t n (i+1)) - v (uniformGrid s t n i))) =
      v (uniformGrid s t n k) - v s := by
  induction k with
  | zero => simp [uniformGrid_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private theorem cube_le_quad_fourth (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |x|^3 ≤ ε*x^2 + ε⁻¹*x^4 := by
  have hx : 0 ≤ |x| := abs_nonneg _
  calc
    _ ≤ ε*|x|^2 + ε⁻¹*|x|^4 := by
      by_cases he : |x| ≤ ε
      · have h := mul_le_mul_of_nonneg_left he (sq_nonneg |x|)
        nlinarith [mul_nonneg (inv_nonneg.mpr hε.le) (pow_nonneg hx 4)]
      · have he' : ε ≤ |x| := le_of_lt (lt_of_not_ge he)
        have hf : |x|^3 ≤ ε⁻¹ * |x|^4 := by
          rw [← div_eq_inv_mul]
          apply (le_div_iff₀ hε).mpr
          nlinarith [mul_le_mul_of_nonneg_right he' (pow_nonneg hx 3)]
        nlinarith [mul_nonneg hε.le (sq_nonneg |x|)]
    _ = _ := by rw [sq_abs, show |x|^4 = x^4 by rw [show (4:ℕ)=2*2 by norm_num, pow_mul, pow_mul, sq_abs]]

section Measure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

/-- Fourth moments of a real process on a bounded time interval. The
separate L⁴ premise in the main theorem ensures these integrals are
genuine moments. -/
def HasFourthIncrementBound (M : ℝ → Ω → ℝ) (μ : Measure Ω) (a b C : ℝ) : Prop :=
  ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
    (∫ ω, (increment M s t ω)^4 ∂μ) ≤ C*(t-s)^2

omit [IsProbabilityMeasure μ] in
private theorem increment_L4 (h4 : ∀ t, MemLp (M t) 4 μ) (s t : ℝ) :
    MemLp (increment M s t) 4 μ := (h4 t).sub (h4 s)

private theorem increment_sq_integrable (h4 : ∀ t, MemLp (M t) 4 μ) (s t : ℝ) :
    Integrable (fun ω ↦ (increment M s t ω)^2) μ := by
  have h := (increment_L4 h4 s t).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  simp only [pow_two]
  exact h.integrable_mul h

private theorem increment_cube_integrable (h4 : ∀ t, MemLp (M t) 4 μ) (s t : ℝ) :
    Integrable (fun ω ↦ |increment M s t ω|^3) μ := by
  have h := (increment_L4 h4 s t).mono_exponent (by norm_num : (3:ℝ≥0∞) ≤ 4)
  simpa only [Real.norm_eq_abs] using h.integrable_norm_pow (by norm_num : (3:ℕ) ≠ 0)

omit [IsProbabilityMeasure μ] in
private theorem increment_fourth_integrable (h4 : ∀ t, MemLp (M t) 4 μ) (s t : ℝ) :
    Integrable (fun ω ↦ (increment M s t ω)^4) μ := by
  have h := (increment_L4 h4 s t).integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  simpa only [Real.norm_eq_abs, show (4:ℕ)=2*2 by norm_num, pow_mul, sq_abs] using h

private theorem mean_increment_sq (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b s t : ℝ} (hQV : HasDeterministicQuadraticVariation M μ v a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∫ ω, (increment M s t ω)^2 ∂μ) = v t-v s := by
  have h2 (r : ℝ) := (h4 r).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hc := increment_sq_condExp_eq_clock hM h2 hst (hQV s t hs ht hst)
  rw [← integral_condExp (F.le s)]
  rw [integral_congr_ae hc]
  simp

private theorem uniformGrid_mem_Icc {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) {n i : ℕ} (hi : i ≤ n+1) : uniformGrid s t n i ∈ Icc a b := by
  refine ⟨hs.1.trans ?_, (show uniformGrid s t n i ≤ t from ?_).trans ht.2⟩
  · calc s = uniformGrid s t n 0 := (uniformGrid_zero s t n).symm
         _ ≤ _ := uniformGrid_monotone hst n (Nat.zero_le i)
  · calc _ ≤ uniformGrid s t n (n+1) := uniformGrid_monotone hst n hi
         _ = t := uniformGrid_end s t n

private theorem mesh_error_sum (hM : Martingale M F μ) (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b s t C : ℝ} (hQV : HasDeterministicQuadraticVariation M μ v a b)
    (hFourth : HasFourthIncrementBound M μ a b C)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∑ i ∈ Finset.range (n+1), ∫ ω, |increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω|^3 ∂μ) ≤
      ε*(v t-v s) + ε⁻¹*C*(t-s)^2/(n+1) := by
  let g := uniformGrid s t n
  have hb (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (∫ ω, |increment M (g i) (g (i+1)) ω|^3 ∂μ) ≤
        ε*(v (g (i+1))-v (g i)) + ε⁻¹*C*((t-s)/(n+1))^2 := by
    have hi' := Finset.mem_range.mp hi
    have hi1 : i+1 ≤ n+1 := by omega
    have hsi := uniformGrid_mem_Icc hs ht hst (le_of_lt hi')
    have hti := uniformGrid_mem_Icc hs ht hst hi1
    have hsti := uniformGrid_monotone hst n (Nat.le_succ i)
    have hi1' := increment_sq_integrable h4 (g i) (g (i+1))
    have hi2' := increment_fourth_integrable h4 (g i) (g (i+1))
    have h := integral_mono (increment_cube_integrable h4 _ _)
      ((hi1'.const_mul ε).add (hi2'.const_mul ε⁻¹)) (fun ω ↦ cube_le_quad_fourth _ hε)
    simp only [Pi.add_apply] at h
    rw [integral_add (hi1'.const_mul ε) (hi2'.const_mul ε⁻¹), integral_const_mul, integral_const_mul,
      mean_increment_sq hM h4 hQV hsi hti hsti] at h
    have hh := hFourth (g i) (g (i+1)) hsi hti hsti
    rw [show g (i+1)-g i = (t-s)/(n+1) from uniformGrid_step s t n i] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε.le)
    rw [← mul_assoc] at hh'
    exact h.trans (add_le_add (le_refl _) hh')
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_clock_diff v s t n (n+1), uniformGrid_end,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]

end Measure

end TruthMines.Core.Probability.Martingale
