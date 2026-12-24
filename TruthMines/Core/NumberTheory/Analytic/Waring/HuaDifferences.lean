module

public import TruthMines.Core.NumberTheory.Analytic.Waring.WeylDifferencing

/-!
# Integral positive differences of a power

For Hua's argument the last Weyl correlation is an integer polynomial
whose value is positive, is strictly increasing in the remaining variable,
and is divisible by the product of the shifts. This is proved directly
from the coefficients of Mathlib's Taylor translation, without an
external bound or a second model of polynomial differences.
-/

@[expose] public section

open Finset Polynomial Complex
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

private theorem coeff_weylForwardDiff_sum (p : ℤ[X]) (h : ℤ) (d : ℕ) :
    (weylForwardDiff h p).coeff d =
      ∑ i ∈ range p.natDegree,
        (((i + 1 + d).choose d : ℕ) : ℤ) * p.coeff (i + 1 + d) * h ^ (i + 1) := by
  rw [weylForwardDiff, coeff_sub, taylor_coeff,
    eval_eq_sum_range' (n := p.natDegree + 1)
      (lt_of_le_of_lt ((natDegree_hasseDeriv_le p d).trans (Nat.sub_le _ _)) (Nat.lt_succ_self _)) h,
    sum_range_succ']
  simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    mul_one, add_sub_cancel_right]

private theorem coeff_weylForwardDiff_nonneg (p : ℤ[X]) {h : ℤ} (hh : 0 ≤ h)
    (hp : ∀ i, 0 ≤ p.coeff i) (d : ℕ) : 0 ≤ (weylForwardDiff h p).coeff d := by
  rw [coeff_weylForwardDiff_sum]
  exact sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (by positivity) (hp _)) (pow_nonneg hh _)

private theorem C_dvd_weylForwardDiff (p : ℤ[X]) (h : ℤ) : C h ∣ weylForwardDiff h p := by
  rw [C_dvd_iff_dvd_coeff]
  intro d
  rw [coeff_weylForwardDiff_sum]
  apply dvd_sum
  intro i _
  refine ⟨(((i + 1 + d).choose d : ℕ) : ℤ) * p.coeff (i + 1 + d) * h ^ i, ?_⟩
  rw [pow_succ]
  ring

private theorem weylForwardDiff_C_mul {R : Type*} [CommRing R] (h a : R) (p : R[X]) :
    weylForwardDiff h (C a * p) = C a * weylForwardDiff h p := by
  simp [weylForwardDiff, taylor_mul, mul_sub]

private theorem C_prod_dvd_weylIteratedDiff {r : ℕ} (h : Fin r → ℤ) (p : ℤ[X]) :
    C (∏ i, h i) ∣ weylIteratedDiff h p := by
  induction r with
  | zero => simp [weylIteratedDiff]
  | succ r ih =>
    obtain ⟨Q, hQ⟩ := ih (Fin.init h)
    obtain ⟨S, hS⟩ := C_dvd_weylForwardDiff Q (h (Fin.last r))
    rw [weylIteratedDiff, hQ, weylForwardDiff_C_mul, hS, Fin.prod_univ_castSucc, map_mul]
    exact ⟨S, by simp only [Fin.init, mul_assoc]⟩

private theorem coeff_weylIteratedDiff_nonneg {r : ℕ} (h : Fin r → ℤ)
    (hh : ∀ i, 0 ≤ h i) (p : ℤ[X]) (hp : ∀ i, 0 ≤ p.coeff i) :
    ∀ d, 0 ≤ (weylIteratedDiff h p).coeff d := by
  induction r with
  | zero => exact hp
  | succ r ih =>
    intro d
    rw [weylIteratedDiff]
    exact coeff_weylForwardDiff_nonneg _ (hh _) (ih (Fin.init h) (fun i ↦ hh i.castSucc)) d

private theorem map_weylIteratedDiff_int {r : ℕ} (h : Fin r → ℤ) (p : ℤ[X]) :
    (weylIteratedDiff h p).map (Int.castRingHom ℝ) =
      weylIteratedDiff (fun i ↦ (h i : ℝ)) (p.map (Int.castRingHom ℝ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [weylIteratedDiff, weylIteratedDiff, weylForwardDiff, weylForwardDiff, Polynomial.map_sub,
      Polynomial.map_taylor, ih]
    rfl

private theorem weylIteratedDiff_C_mul {R : Type*} [CommRing R] {r : ℕ}
    (h : Fin r → R) (a : R) (p : R[X]) :
    weylIteratedDiff h (C a * p) = C a * weylIteratedDiff h p := by
  induction r with
  | zero => rfl
  | succ r ih => rw [weylIteratedDiff, weylIteratedDiff, ih, weylForwardDiff_C_mul]

/-- The unweighted sum of kth powers, in the same native polynomial
phase-sum interface as Weyl's inequality. -/
noncomputable def waringExpSum (k N : ℕ) (α : ℝ) : ℂ :=
  polynomialPhaseSum (C α * X ^ k) N

theorem waringExpSum_eq (k N : ℕ) (α : ℝ) :
    waringExpSum k N α = ∑ n : Fin N, (𝐞 (α * (((n.val : ℝ) + 1) ^ k)) : ℂ) := by
  unfold waringExpSum polynomialPhaseSum
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  exact (Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (𝐞 (α * (((n : ℝ) + 1) ^ k)) : ℂ)) N).symm

/-- The integer-valued iterated difference of the kth power at n+1. -/
noncomputable def huaDifferenceValue {r N : ℕ} (k : ℕ) (h : Fin r → Fin N) (n : ℕ) : ℤ :=
  (weylIteratedDiff (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)).eval ((n : ℤ) + 1)

theorem weylShiftPhase_power_eq {r N : ℕ} (k L : ℕ) (α : ℝ) (h : Fin r → Fin N) :
    weylShiftPhase (C α * X ^ k) L h =
      ∑ n ∈ range (weylShiftLength L h), (𝐞 (α * (huaDifferenceValue k h n : ℝ)) : ℂ) := by
  unfold weylShiftPhase polynomialPhaseSum
  rw [weylIteratedDiff_C_mul]
  apply sum_congr rfl
  intro n _
  rw [eval_mul, eval_C]
  have he := map_weylIteratedDiff_int (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)
  simp only [Polynomial.map_pow, Polynomial.map_X, Int.cast_add, Int.cast_natCast, Int.cast_one] at he
  rw [← he, huaDifferenceValue]
  have hv := Polynomial.eval_map_apply (p := weylIteratedDiff
    (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)) (Int.castRingHom ℝ) ((n : ℤ) + 1)
  simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_natCast, Int.cast_one] at hv
  exact congrArg (fun t : ℝ ↦ (𝐞 (α * t) : ℂ)) hv

private theorem hua_poly_degree_positive {r N : ℕ} {k : ℕ} (hrk : r < k) (h : Fin r → Fin N) :
    let q := weylIteratedDiff (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)
    q.natDegree ≤ k - r ∧ (∀ i, 0 ≤ q.coeff i) ∧ 0 < q.coeff (k - r) := by
  let H (i : Fin r) : ℤ := ((h i).val : ℤ) + 1
  have hH (i : Fin r) : 0 < H i := by unfold H; positivity
  have hdk : k - r + r = k := Nat.sub_add_cancel hrk.le
  have hp : (X ^ k : ℤ[X]).natDegree ≤ k - r + r := by rw [hdk, natDegree_X_pow]
  obtain ⟨hdeg, hcoeff⟩ := weylIteratedDiff_degree_coeff H (X ^ k) (k - r) hp
  have hnn := coeff_weylIteratedDiff_nonneg H (fun i ↦ (hH i).le) (X ^ k)
    (fun i ↦ by rw [coeff_X_pow]; split_ifs <;> positivity)
  have hpos : 0 < (k.factorial : ℤ) * ∏ i, H i :=
    mul_pos (by exact_mod_cast Nat.factorial_pos k) (Finset.prod_pos fun i _ ↦ hH i)
  rw [hdk, coeff_X_pow, ite_eq_left rfl, mul_one] at hcoeff
  have hleft' : 0 < ((k - r).factorial : ℤ) * (weylIteratedDiff H (X ^ k)).coeff (k - r) := by
    rw [hcoeff]
    exact hpos
  rcases mul_pos_iff.mp hleft' with h₁ | h₂
  · exact ⟨hdeg, hnn, h₁.2⟩
  · exact (not_lt_of_ge (Nat.cast_nonneg _ : (0 : ℤ) ≤ (k - r).factorial) h₂.1).elim

/-- Positive differences of order strictly less than the power's degree
have positive values on the positive integers. -/
theorem huaDifferenceValue_pos {r N k : ℕ} (hrk : r < k) (h : Fin r → Fin N) (n : ℕ) :
    0 < huaDifferenceValue k h n := by
  let q := weylIteratedDiff (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)
  obtain ⟨hd, hnn, hpos⟩ := hua_poly_degree_positive hrk h
  change q.natDegree ≤ k - r at hd
  change 0 < q.coeff (k - r) at hpos
  change ∀ i, 0 ≤ q.coeff i at hnn
  change 0 < q.eval ((n : ℤ) + 1)
  rw [eval_eq_sum_range' (n := k - r + 1) (by omega)]
  refine (mul_pos hpos (pow_pos (show (0 : ℤ) < (n : ℤ) + 1 by positivity) (k - r))).trans_le ?_
  exact single_le_sum (fun i _ ↦ mul_nonneg (hnn i) (by positivity))
    (mem_range.mpr (Nat.lt_succ_self _))

theorem huaDifferenceValue_strictMono {r N k : ℕ} (hrk : r < k) (h : Fin r → Fin N) :
    StrictMono (huaDifferenceValue k h) := by
  intro n m hnm
  let q := weylIteratedDiff (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)
  obtain ⟨hd, hnn, hpos⟩ := hua_poly_degree_positive hrk h
  change q.natDegree ≤ k - r at hd
  change 0 < q.coeff (k - r) at hpos
  change ∀ i, 0 ≤ q.coeff i at hnn
  change q.eval ((n : ℤ) + 1) < q.eval ((m : ℤ) + 1)
  have hq : q.natDegree < k - r + 1 := by omega
  rw [eval_eq_sum_range' hq, eval_eq_sum_range' hq]
  apply sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show n + 1 ≤ m + 1 by omega)) i) (hnn i)
  · refine ⟨k - r, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by exact_mod_cast
      (show n + 1 < m + 1 by omega)) (by positivity) (by omega : k - r ≠ 0)) hpos

theorem huaDifferenceValue_dvd {r N : ℕ} (k : ℕ) (h : Fin r → Fin N) (n : ℕ) :
    (∏ i : Fin r, (((h i).val : ℤ) + 1)) ∣ huaDifferenceValue k h n := by
  obtain ⟨q, hq⟩ := C_prod_dvd_weylIteratedDiff (fun i ↦ ((h i).val : ℤ) + 1) (X ^ k)
  unfold huaDifferenceValue
  rw [hq, eval_mul, eval_C]
  exact ⟨q.eval ((n : ℤ) + 1), rfl⟩

end TruthMines.Core.NumberTheory.Analytic
