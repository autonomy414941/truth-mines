module

public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.MinorArcs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The singular integral of the ternary Goldbach problem

Let `T(β) = ∑_{n ≤ N} e(β n)`. The integral of `T(β)³ e(-β N)` over a full period counts the ordered
triples of positive integers with sum `N`, of which there are `(N - 1)(N - 2) / 2`. Since
`|T(β)| ≤ 1 / (2 |β|)` for `|β| ≤ 1 / 2`, the range `|β| ≤ δ` with `0 < δ ≤ 1 / 2` already gives
`N² / 2` up to `1 / (8 δ²) + 3 N / 2` (`norm_integral_linearExpSum_cube_sub_le`). The comparison of
the two ranges is proved for every power `T(β)ᵏ` with `k ≥ 2`
(`norm_integral_linearExpSum_pow_sub_le`), and the binary problem uses it too.

## References

* H. Davenport, *Multiplicative Number Theory*, §26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The additive character `e` has period `1`. -/
theorem fourierChar_add_intCast (x : ℝ) (k : ℤ) : (𝐞 (x + k) : ℂ) = 𝐞 x := by
  have h : (𝐞 (k : ℝ) : ℂ) = 1 := by
    rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [AddChar.map_add_eq_mul, Circle.coe_mul, h, mul_one]

/-- The exponential sum over integers `T(β) = ∑_{n ≤ N} e(β n)`. -/
noncomputable def linearExpSum (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc 0 N, (𝐞 (β * n) : ℂ)

theorem continuous_linearExpSum (N : ℕ) : Continuous (linearExpSum N) := by
  unfold linearExpSum
  fun_prop

theorem norm_linearExpSum_le (N : ℕ) (β : ℝ) : ‖linearExpSum N β‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp

theorem norm_linearExpSum_le_inv (N : ℕ) {β : ℝ} (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖linearExpSum N β‖ ≤ 1 / (2 * |β|) := by
  have h1 : ‖(β : UnitAddCircle)‖ = |β| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hβ')
  have h2 := norm_sum_fourierChar_le β 0 N
  refine h2.trans ?_
  rw [← h1]
  exact recipBound_le_inv _ (by rw [h1]; exact abs_pos.2 hβ)

/-- Sums over ordered triples with sum `N`, as double sums. -/
theorem sum_piAntidiag_three {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, F (x 0) (x 1) (x 2) =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1 - a), F a b (N - a - b) := by
  rw [sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨x 0, x 1⟩) (fun p ↦ ![p.1, p.2, N - p.1 - p.2]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_piAntidiag, Fin.sum_univ_three] at hx
    simp only [mem_sigma, mem_range]
    omega
  · rintro ⟨a, b⟩ hp
    simp only [mem_sigma, mem_range] at hp
    rw [mem_piAntidiag, Fin.sum_univ_three]
    refine ⟨?_, fun i _ ↦ mem_univ i⟩
    simp only [Matrix.cons_val]
    omega
  · intro x hx
    rw [mem_piAntidiag, Fin.sum_univ_three] at hx
    ext i
    fin_cases i
    · rfl
    · rfl
    · change N - x 0 - x 1 = x 2
      omega
  · rintro ⟨a, b⟩ _
    rfl
  · intro x hx
    rw [mem_piAntidiag, Fin.sum_univ_three] at hx
    have h1 : N - x 0 - x 1 = x 2 := by omega
    simp only [h1]

/-- The number of ordered triples of positive integers with sum `N`. -/
private theorem sum_piAntidiag_pos {N : ℕ} (hN : 0 < N) :
    ∑ x ∈ Finset.piAntidiag (univ : Finset (Fin 3)) N, ∏ i, (if x i = 0 then (0 : ℂ) else 1) =
      ((N : ℂ) - 1) * (N - 2) / 2 := by
  have h1 := sum_piAntidiag_three N fun a b c ↦ (if a = 0 then (0 : ℂ) else 1) *
    (if b = 0 then 0 else 1) * (if c = 0 then 0 else 1)
  simp only [Fin.prod_univ_three]
  rw [h1]
  have h2 : ∀ a ∈ range (N + 1), ∑ b ∈ range (N + 1 - a), (if a = 0 then (0 : ℂ) else 1) *
      (if b = 0 then 0 else 1) * (if N - a - b = 0 then 0 else 1) =
        if a ∈ Ico 1 N then ((N : ℂ) - 1 - a) else 0 := by
    intro a ha
    rw [mem_range] at ha
    split_ifs with h0 h3 h3
    · rw [mem_Ico] at h3
      omega
    · simp
    · rw [mem_Ico] at h3
      have h4 : ∀ b ∈ range (N + 1 - a), (1 : ℂ) * (if b = 0 then 0 else 1) *
          (if N - a - b = 0 then 0 else 1) = if b ∈ Ico 1 (N - a) then 1 else 0 := by
        intro b hb
        rw [mem_range] at hb
        by_cases hb0 : b = 0
        · simp [hb0]
        · by_cases hb1 : N - a - b = 0
          · rw [ite_eq_left hb1, mul_zero, ite_eq_right]
            rw [mem_Ico]
            omega
          · rw [ite_eq_right hb0, ite_eq_right hb1, ite_eq_left (mem_Ico.2 (by omega))]
            norm_num
      rw [sum_congr rfl h4, sum_ite_mem, inter_eq_right.2 fun b hb ↦ by
        rw [mem_Ico] at hb
        rw [mem_range]
        omega, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    · have h4 : N = a := by
        rw [mem_Ico] at h3
        omega
      subst h4
      simp
  rw [sum_congr rfl h2, sum_ite_mem, inter_eq_right.2 fun b hb ↦ by
    rw [mem_Ico] at hb
    rw [mem_range]
    omega]
  clear h1 h2
  have h5 : ∀ m : ℕ, ∑ a ∈ Ico 1 (m + 1), ((m : ℂ) - a) = (m : ℂ) * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Ico_succ_top (by omega)]
      have h6 : ∑ a ∈ Ico 1 (m + 1), (((m + 1 : ℕ) : ℂ) - a) =
          ∑ a ∈ Ico 1 (m + 1), ((m : ℂ) - a) + m := by
        rw [show ((m : ℕ) : ℂ) = ∑ _a ∈ Ico 1 (m + 1), (1 : ℂ) by simp, ← sum_add_distrib]
        refine sum_congr rfl fun a _ ↦ ?_
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        push_cast
        ring
      rw [h6, ih]
      push_cast
      ring
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h7 := h5 m
  push_cast
  rw [add_sub_cancel_right, h7]
  ring

theorem linearExpSum_eq_sum_ite (N : ℕ) (β : ℝ) : linearExpSum N β =
    ∑ m ∈ Ioc 0 N, (if m = 0 then (0 : ℂ) else 1) * (𝐞 (β * m) : ℂ) := by
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_Ioc] at hm
  rw [ite_eq_right (by omega), one_mul]

private theorem integral_pow_tail_le (N k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {g : ℝ → ℂ} (hg : ∀ β, ‖g β‖ ≤ ‖linearExpSum N β‖ ^ (k + 2)) {s : ℝ} (hs : |s| = 1) :
    ‖∫ β in δ..1 / 2, g (s * β)‖ ≤ 1 / (2 ^ (k + 2) * (k + 1) * δ ^ (k + 1)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := by
    rw [Set.uIcc_of_le hδ', Set.mem_Icc]
    intro h
    linarith [h.1]
  have hint : IntervalIntegrable (fun β : ℝ ↦ (1 / 2) ^ (k + 2) * β ^ (-(k + 2 : ℕ) : ℤ))
      volume δ (1 / 2) := (intervalIntegral.intervalIntegrable_zpow (.inr h0)).const_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le hδ'
    (Filter.Eventually.of_forall fun β hβ ↦ ?_) hint).trans ?_
  · rw [Set.mem_Ioc] at hβ
    have hβ0 : 0 < β := hδ.trans hβ.1
    have h1 : |s * β| = β := by rw [abs_mul, hs, one_mul, abs_of_pos hβ0]
    have h2 : s * β ≠ 0 := by
      rw [← abs_pos, h1]
      exact hβ0
    refine (hg _).trans ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_linearExpSum_le_inv N h2 (by rw [h1]; exact hβ.2)) (k + 2)).trans (le_of_eq ?_))
    rw [h1, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
    congr 1
    field_simp
  · rw [intervalIntegral.integral_const_mul, integral_zpow (.inr ⟨by omega, h0⟩)]
    have h1 : (-(k + 2 : ℕ) : ℤ) + 1 = -(k + 1 : ℕ) := by
      push_cast
      ring
    have h2 : ((-(k + 2 : ℕ) : ℤ) : ℝ) + 1 = -(k + 1) := by
      push_cast
      ring
    rw [h1, h2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_neg, ← neg_div, neg_sub]
    have h3 : 0 < (((1 : ℝ) / 2) ^ (k + 1))⁻¹ := by positivity
    calc (1 / 2 : ℝ) ^ (k + 2) * (((δ ^ (k + 1))⁻¹ - ((1 / 2) ^ (k + 1))⁻¹) / (k + 1))
        ≤ (1 / 2 : ℝ) ^ (k + 2) * ((δ ^ (k + 1))⁻¹ / (k + 1)) := by
          gcongr
          linarith
      _ = _ := by
          rw [one_div_pow]
          field_simp

/-- For `0 < δ ≤ 1 / 2` and an exponent `k + 2 ≥ 2`, the integral of `T(β)^(k + 2) e(-β n)` over a
full period differs from the one over `|β| ≤ δ` by at most `1 / (2^(k + 1) (k + 1) δ^(k + 1))`. -/
theorem norm_integral_linearExpSum_pow_sub_le (N n k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, linearExpSum N β ^ (k + 2) * (𝐞 (-(β * n)) : ℂ)) -
        ∫ β in (0 : ℝ)..1, linearExpSum N β ^ (k + 2) * (𝐞 (-(β * n)) : ℂ)‖ ≤
      1 / (2 ^ (k + 1) * (k + 1) * δ ^ (k + 1)) := by
  set g : ℝ → ℂ := fun β ↦ linearExpSum N β ^ (k + 2) * (𝐞 (-(β * n)) : ℂ) with hgdef
  have hgc : Continuous g := by
    have := continuous_linearExpSum N
    fun_prop
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := hgc.intervalIntegrable a b
  have hgn : ∀ β, ‖g β‖ ≤ ‖linearExpSum N β‖ ^ (k + 2) := fun β ↦ by
    rw [hgdef]
    dsimp only
    rw [norm_mul, Circle.norm_coe, mul_one, norm_pow]
  have hper : Function.Periodic g 1 := by
    have h1 : ∀ (β : ℝ) (k : ℤ), (𝐞 ((β + 1) * k) : ℂ) = 𝐞 (β * k) := fun β k ↦ by
      rw [add_mul, one_mul, fourierChar_add_intCast]
    intro β
    simp only [hgdef, linearExpSum]
    have h3 := h1 β (-(n : ℤ))
    push_cast at h3
    rw [← mul_neg, ← mul_neg, h3]
    congr 2
    refine sum_congr rfl fun m _ ↦ ?_
    exact_mod_cast h1 β m
  have hfull : ∫ β in (0 : ℝ)..1, g β = ∫ β in (-(1 / 2) : ℝ)..1 / 2, g β := by
    have h1 := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
    exact h1.symm
  have hsplit : (∫ β in (-δ)..δ, g β) - ∫ β in (-(1 / 2) : ℝ)..1 / 2, g β =
      -((∫ β in δ..1 / 2, g (-1 * β)) + ∫ β in δ..1 / 2, g (1 * β)) := by
    have h1 : ∫ β in δ..1 / 2, g (-1 * β) = ∫ β in (-(1 / 2) : ℝ)..(-δ), g β := by
      simp only [neg_one_mul]
      exact intervalIntegral.integral_comp_neg g
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hgi (-(1 / 2)) (-δ)) (hgi (-δ) δ)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hgi (-(1 / 2)) δ) (hgi δ (1 / 2))
    simp only [one_mul]
    rw [h1, ← h3, ← h2]
    ring
  rw [hfull, hsplit, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add
    (integral_pow_tail_le N k hδ hδ' hgn (s := -1) (by simp))
    (integral_pow_tail_le N k hδ hδ' hgn (s := 1) (by simp))).trans (le_of_eq ?_))
  field_simp
  ring

/-- **The singular integral.** The range `|β| ≤ δ` of the integral of `T(β)³ e(-β N)` gives the main
term `N² / 2`. -/
theorem norm_integral_linearExpSum_cube_sub_le {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, linearExpSum N β ^ 3 * (𝐞 (-(β * N)) : ℂ)) - (N : ℂ) ^ 2 / 2‖ ≤
      1 / (8 * δ ^ 2) + 3 * N / 2 := by
  have hfull : ∫ β in (0 : ℝ)..1, linearExpSum N β ^ 3 * (𝐞 (-(β * N)) : ℂ) =
      ((N : ℂ) - 1) * (N - 2) / 2 := by
    rw [← sum_piAntidiag_pos hN,
      ← integral_sum_mul_fourierChar_pow (c := fun m ↦ if m = 0 then 0 else 1) (by simp) 3 le_rfl]
    simp only [linearExpSum_eq_sum_ite]
  have h1 := norm_integral_linearExpSum_pow_sub_le N N 1 hδ hδ'
  norm_num only [hfull] at h1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : ‖((N : ℂ) - 1) * (N - 2) / 2 - (N : ℂ) ^ 2 / 2‖ ≤ 3 * N / 2 := by
    have h4 : ((N : ℂ) - 1) * (N - 2) / 2 - (N : ℂ) ^ 2 / 2 = ((1 - 3 * N / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h4, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h3)

end TruthMines.Core.NumberTheory.Analytic
