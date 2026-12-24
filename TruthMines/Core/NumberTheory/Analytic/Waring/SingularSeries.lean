module

public import TruthMines.Core.NumberTheory.Analytic.Waring.MajorArcApproximation
public import TruthMines.Core.NumberTheory.Analytic.Waring.WeylInequality
public import Mathlib.Analysis.PSeries

/-!
# The Waring singular series

The standard reduced-residue coefficients are absolutely summable as
soon as s exceeds 2^k. The estimate is uniform in the integer target
and controls truncation by a fixed power of the denominator cutoff.
-/

@[expose] public section

open Finset Complex Polynomial
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- The ordinary Waring singular series coefficient of denominator q. -/
noncomputable def waringCoefficient (k s n q : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a : ℕ ↦ a.Coprime q),
    (waringCompleteSum k q a / (q : ℂ)) ^ s * (𝐞 (-(a : ℝ) * n / q) : ℂ)

/-- Its absolutely convergent series (as proved below). -/
noncomputable def waringSingularSeries (k s n : ℕ) : ℂ :=
  ∑' q, waringCoefficient k s n q

private theorem norm_complete_normalized {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (a : ℤ), 0 < q → IsCoprime a (q : ℤ) →
      ‖waringCompleteSum k q a / (q : ℂ)‖ ≤ C *
        (q : ℝ) ^ (ε - 1 / ((2 ^ (k - 1) : ℕ) : ℝ)) := by
  obtain ⟨D, hD, hweyl⟩ := weyl_inequality k hk ε hε
  let κ : ℝ := 1 / ((2 ^ (k - 1) : ℕ) : ℝ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨D * 3 ^ κ, by positivity, ?_⟩
  intro q a hq ha
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let α : ℝ := a / q
  have hdegree : (C α * X ^ k : ℝ[X]).natDegree ≤ k :=
    natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
  have hcoeff : (C α * X ^ k : ℝ[X]).coeff k = α := by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  have happrox : |(C α * X ^ k : ℝ[X]).coeff k - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 := by
    rw [hcoeff]; dsimp [α]; simp
  have hterm : 1 / (q : ℝ) + 1 / (q : ℝ) + (q : ℝ) / (q : ℝ)^k ≤ 3 / (q : ℝ) := by
    have hp : (q : ℝ)^2 ≤ (q : ℝ)^k := pow_le_pow_right₀ hq1 hk
    have h : (q : ℝ) / (q : ℝ)^k ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hq0, one_mul]
      simpa [sq] using hp
    exact (add_le_add_right h _).trans_eq (by ring)
  have hb : ‖waringCompleteSum k q a‖ ≤ D * (q : ℝ) ^ (1 + ε) * (3 / (q : ℝ)) ^ κ := by
    exact (hweyl (C α * X ^ k) q q a hdegree hq hq ha happrox).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hterm hκ.le) (by positivity))
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖waringCompleteSum k q a‖ / q ≤ (D * (q : ℝ) ^ (1 + ε) * (3 / (q : ℝ))^κ) / q :=
      div_le_div_of_nonneg_right hb hq0.le
    _ = _ := by
      rw [Real.rpow_add hq0, Real.rpow_one, Real.div_rpow (by norm_num) hq0.le,
        Real.rpow_sub hq0]
      field_simp
      rfl

theorem waring_coefficient_majorant (k s : ℕ) (hk : 2 ≤ k)
    (hs : 2^k + 1 ≤ s) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n q : ℕ,
      ‖waringCoefficient k s n q‖ ≤ C * (q : ℝ) ^ (-1 - δ - δ) := by
  let κ : ℝ := 1 / ((2 ^ (k - 1) : ℕ) : ℝ)
  let δ : ℝ := κ / 4
  let ε : ℝ := κ / (4 * s)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs0 : 0 < s := (Nat.succ_pos (2^k)).trans_le hs
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨D,hD,hbound⟩ := norm_complete_normalized hk hε
  refine ⟨δ,D^s,hδ,by positivity,?_⟩
  intro n q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [waringCoefficient]
    positivity
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hsk : (2 : ℝ) + κ ≤ (s : ℝ)*κ := by
    have he : 2^k = 2 * 2^(k-1) := by
      conv_lhs => rw [show k = (k-1)+1 by omega,pow_succ,mul_comm]
    have hsr : (2 : ℝ) * ↑(2^(k-1) : ℕ) + 1 ≤ s := by
      exact_mod_cast (by simpa only [he] using hs : 2 * 2^(k-1)+1 ≤ s)
    unfold κ
    field_simp
    exact hsr
  have heps : (s : ℝ)*ε = κ/4 := by
    dsimp [ε]; field_simp
  have hExp : 1 + (ε - κ) * (s : ℝ) ≤ -1 - δ - δ := by
    dsimp [δ]
    nlinarith
  unfold waringCoefficient
  calc
    _ ≤ ∑ a ∈ (range q).filter (fun a : ℕ ↦ a.Coprime q),
        ‖(waringCompleteSum k q a / (q : ℂ)) ^ s * (𝐞 (-(a : ℝ)*n/q) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ (range q).filter (fun a : ℕ ↦ a.Coprime q),
        (D * (q : ℝ) ^ (ε - κ))^s := by
      refine sum_le_sum fun a ha ↦ ?_
      have hcop : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2
      rw [norm_mul, Circle.norm_coe, mul_one, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound q a hq hcop) _
    _ ≤ (q : ℝ) * (D * (q : ℝ)^(ε-κ))^s := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_filter_le (range q) (fun a : ℕ ↦ a.Coprime q)).trans_eq (card_range q)
    _ = D^s * (q : ℝ) ^ (1 + (ε - κ) * (s : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hq0.le, Real.rpow_add hq0, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hExp) (by positivity)

/-- Uniform absolute convergence of the Waring singular series. -/
theorem summable_norm_waringCoefficient {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k + 1 ≤ s) (n : ℕ) :
    Summable (fun q ↦ ‖waringCoefficient k s n q‖) := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := waring_coefficient_majorant k s hk hs
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound n)
    ((Real.summable_nat_rpow.mpr (by linarith : -1 - δ - δ < -1)).mul_left C)

/-- Truncation of the actual series costs a uniform power saving, and the
absolute mass and truncated series are uniformly bounded. -/
theorem waring_singular_series_truncation {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k + 1 ≤ s) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n Q : ℕ, 0 < Q →
      ‖waringSingularSeries k s n - ∑ q ∈ Ioc 0 Q, waringCoefficient k s n q‖ ≤
        C / (Q : ℝ)^δ ∧
      ‖∑ q ∈ Ioc 0 Q, waringCoefficient k s n q‖ ≤ C := by
  obtain ⟨δ,D,hδ,hD,hbound⟩ := waring_coefficient_majorant k s hk hs
  have hi : Summable (fun q : ℕ ↦ D * (q : ℝ)^(-1-δ)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -1-δ < -1)).mul_left D
  let C := ∑' q : ℕ, D * (q : ℝ)^(-1-δ)
  have hC : 0 < C := hi.tsum_pos (fun _ ↦ by positivity) 1 (by simpa)
  have hmajor (n q : ℕ) : ‖waringCoefficient k s n q‖ * (q : ℝ)^δ ≤ D * (q : ℝ)^(-1-δ) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [waringCoefficient]; positivity
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
    calc
      _ ≤ D * (q : ℝ)^(-1-δ-δ) * (q : ℝ)^δ :=
        mul_le_mul_of_nonneg_right (hbound n q) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hq0]; congr 2; ring
  refine ⟨δ,C,hδ,hC,fun n Q hQ ↦ ⟨?_,?_⟩⟩
  · have hQr : 0 < (Q : ℝ)^δ := by positivity
    have hf := (summable_norm_waringCoefficient hk hs n).of_norm
    rw [waringSingularSeries, ← hf.sum_add_tsum_compl (s := Ioc 0 Q), add_sub_cancel_left,
      tsum_subtype ((Ioc 0 Q : Finset ℕ) : Set ℕ)ᶜ]
    refine tsum_of_norm_bounded (hi.hasSum.div_const ((Q : ℝ)^δ)) fun q ↦ ?_
    by_cases hq : q ∈ Ioc 0 Q
    · rw [Set.indicator_of_notMem (by simpa using hq), norm_zero]; positivity
    · rw [Set.indicator_of_mem (by simpa using hq), le_div_iff₀ hQr]
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp [waringCoefficient]; positivity
      have hQq : Q ≤ q := by rw [mem_Ioc] at hq; omega
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQq) hδ.le) (norm_nonneg _)).trans
        (hmajor n q)
  · calc
      _ ≤ ∑ q ∈ Ioc 0 Q, ‖waringCoefficient k s n q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Ioc 0 Q, D * (q : ℝ)^(-1-δ) := by
        refine sum_le_sum fun q hq ↦ ?_
        have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (mem_Ioc.mp hq).1
        exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow hq1 hδ.le)).trans
          (hmajor n q)
      _ ≤ C := hi.sum_le_tsum _ (fun _ _ ↦ by positivity)

end TruthMines.Core.NumberTheory.Analytic
