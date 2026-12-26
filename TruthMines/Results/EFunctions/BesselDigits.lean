module

public import TruthMines.Results.EFunctions.Bessel
public import TruthMines.Results.EFunctions.Applications

/-! # Superlinear digit complexity of the modified Bessel value I₀(2) -/

public section
noncomputable section

namespace TruthMines.EFunctions.Bessel

open Finset Filter MahlerPeriods.Digits
open scoped Nat

private lemma scaled_sum (n : ℕ) :
    ∃ k : ℤ, (k : ℝ) = (n ! : ℝ)^2 * ∑ i ∈ range (n+1), term i := by
  have h (i : ℕ) (hi : i < n+1) : ∃ k : ℤ, (k : ℝ) = (n ! : ℝ)^2 * term i := by
    obtain ⟨d,hd⟩ := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ hi)
    refine ⟨(d : ℤ)^2,?_⟩
    rw [term,hd]
    push_cast
    field_simp
  choose! k hk using h
  refine ⟨∑ i ∈ range (n+1), k i,?_⟩
  rw [Int.cast_sum,mul_sum]
  exact sum_congr rfl fun i hi => hk _ (mem_range.mp hi)

private lemma tail_bound (n : ℕ) :
    (↑((n+1)!) : ℝ)^2 * ∑' i, term (i+(n+1)) ≤ ∑' i, term i := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) ((summable.comp_injective
    (add_left_injective (n+1))).mul_left _) summable
  have h : (i ! : ℝ) * (↑((n+1)!) : ℝ) ≤ (↑((i+(n+1))!) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add i (n+1))
  rw [term,term]
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem irrational : Irrational (∑' i, term i) := by
  rintro ⟨q,hq⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((q.den:ℝ) * ∑' i, term i)
  obtain ⟨k,hk⟩ := scaled_sum n
  let T := ∑' i, term (i+(n+1))
  have hp : 0 < T := (summable.comp_injective (add_left_injective (n+1))).tsum_pos
    (fun _ => (term_pos _).le) 0 (term_pos _)
  have he : (((q.num * (n ! : ℤ)^2 - q.den*k : ℤ) : ℝ)) = q.den * (n ! : ℝ)^2 * T := by
    have hq' := (summable.sum_add_tsum_nat_add (n+1)).trans hq.symm
    rw [Rat.cast_def] at hq'
    have h := (eq_div_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℝ) ≠ 0)).mp hq'
    push_cast
    rw [← h,hk]
    unfold T
    ring
  have hd : 0 < q.den := q.den_pos
  have hl : (1:ℝ) ≤ q.den * (n ! : ℝ)^2 * T := by
    rw [← he]
    have h : (0 : ℤ) < q.num * (n ! : ℤ)^2 - q.den*k := by
      have hh : (0:ℝ) < (((q.num * (n ! : ℤ)^2 - q.den*k : ℤ) : ℝ)) := by
        rw [he]; positivity
      exact_mod_cast hh
    exact_mod_cast Int.add_one_le_of_lt h
  have hb : (↑((n+1)!) : ℝ)^2 * T ≤ ∑' i, term i := tail_bound n
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow] at hb
  have h₁ := ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q.den)).trans_lt hn)
  have h₂ := mul_le_mul_of_nonneg_left hl (sq_nonneg ((n : ℝ)+1))
  nlinarith

/-- The factor count of the expansion of ∑ 1/(n!)² divided by the
block length tends to infinity for every integer base at least two. -/
theorem digit_growth {b : ℕ} (hb : 1 < b) :
    Tendsto (fun m : ℕ => (complexity b (∑' n, 1 / ((n ! : ℝ)^2)) m : ℝ) / m)
      atTop atTop := by
  apply EFunctions.complexity_growth hb irrational
  have h : value series ∈ eExtension := IntermediateField.subset_adjoin _ _ ⟨_,isEFunction,rfl⟩
  rw [value_eq] at h
  exact isAlgebraic_algebraMap (⟨_,h⟩ : eExtension)

end TruthMines.EFunctions.Bessel
