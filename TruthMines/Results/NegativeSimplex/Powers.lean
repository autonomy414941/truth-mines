module

public import TruthMines.Results.NegativeSimplex.Pair

/-!
# Positive coefficients of the exponential Gram form
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Type*} [Fintype κ]

open Finset

def powerForm (s : Finset E) (a : E → ℝ) (n : ℕ) :=
  ∑ x ∈ s, ∑ y ∈ s, a x * a y * ⟪x,y⟫ ^ n

def expForm (s : Finset E) (a : E → ℝ) (r : ℝ) :=
  ∑ x ∈ s, ∑ y ∈ s, a x * a y * exp (r * ⟪x,y⟫)

theorem power_zero (s : Finset E) (a : E → ℝ) :
    powerForm s a 0 = (∑ x ∈ s, a x)^2 := by
  simp only [powerForm, pow_zero, mul_one, sq, sum_mul_sum]

theorem power_succ (b : OrthonormalBasis κ ℝ E) (s : Finset E) (a : E → ℝ) (n : ℕ) :
    powerForm s a (n+1) = ∑ i, powerForm s (fun x => a x * ⟪b i,x⟫) n := by
  unfold powerForm
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [pow_succ, ← mul_assoc, ← b.sum_inner_mul_inner x y, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) x]
  ring

theorem power_nonneg [FiniteDimensional ℝ E] (s : Finset E) (a : E → ℝ) (n : ℕ) :
    0 ≤ powerForm s a n := by
  induction n generalizing a with
  | zero => rw [power_zero]; positivity
  | succ n ih =>
    rw [power_succ (stdOrthonormalBasis ℝ E)]
    exact sum_nonneg fun _ _ => ih _

theorem exp_form_series (s : Finset E) (a : E → ℝ) (r : ℝ) :
    HasSum (fun n : ℕ => r^n * powerForm s a n / n.factorial) (expForm s a r) := by
  have hw (x y : E) : HasSum
      (fun n : ℕ => a x * a y * ((r * ⟪x,y⟫)^n / n.factorial))
      (a x * a y * exp (r * ⟪x,y⟫)) := by
    rw [exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (r * ⟪x,y⟫)).mul_left (a x * a y)
  apply (hasSum_sum (s := s) (fun x _ => hasSum_sum (s := s) fun y _ => hw x y)).congr_fun
  intro n
  simp only [powerForm, mul_sum, sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_pow]; ring

theorem exp_form_bound [FiniteDimensional ℝ E] (s : Finset E) (a : E → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let δ := expForm s a (-t) - (powerForm s a 0 - t * powerForm s a 1 + t^2/2 * powerForm s a 2);
    δ ≤ t^4 * expForm s a 1 := by
  have h := (hasSum_nat_add_iff' 3).mpr (exp_form_series s a (-t))
  have hv := (hasSum_nat_add_iff' 3).mpr (exp_form_series s a 1)
  have hc : 0 ≤ ∑ n ∈ Finset.range 3, (1:ℝ)^n * powerForm s a n / n.factorial :=
    sum_nonneg fun n _ => div_nonneg
      (mul_nonneg (by positivity) (power_nonneg ..)) (by positivity)
  have htail (n : ℕ) : (-t)^(n+3) ≤ t^4 := by
    cases n with
    | zero => simp only [zero_add]; nlinarith [pow_nonneg ht 3, pow_nonneg ht 4]
    | succ k =>
      apply (le_abs_self _).trans
      rw [abs_pow, abs_neg, abs_of_nonneg ht]
      exact pow_le_pow_of_le_one ht ht' (by omega)
  have hhi := hasSum_le (fun n => by
    simp only [one_pow, one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (htail n) (power_nonneg ..)) (by positivity))
      h (hv.mul_left (t^4))
  have hh : (∑ n ∈ Finset.range 3, (-t)^n * powerForm s a n / n.factorial) =
      powerForm s a 0 - t*powerForm s a 1 + t^2/2 * powerForm s a 2 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
    ring
  rw [hh] at hhi
  exact le_trans hhi (mul_le_mul_of_nonneg_left (sub_le_self _ hc) (by positivity))
