module

public import TruthMines.Results.LocalDegeneracy.Shearer

/-!
# Two elementary estimates for products
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

private theorem lower {x : V → ℚ} (S : Finset V)
    (bounds : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1-x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    have h := bounds i (mem_insert_self _ _)
    have hs (j) (hj : j ∈ S) := bounds j (mem_insert_of_mem hj)
    have aux := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h.2)
    rw [prod_insert hn, sum_insert hn]
    nlinarith only [aux, mul_nonneg h.1 (sum_nonneg fun j hj => (hs j hj).1)]

/-- If the sum is at most R/2 then the product of the increments is at most 2^R.
Scale the sum into a single block and then use Bernoulli's inequality. -/
theorem grow {R : ℕ} (hR : 0 < R) (S : Finset V) (w : V → ℚ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (cap : 2 * ∑ i ∈ S, w i ≤ (R : ℚ)) :
    ∏ i ∈ S, (1+w i) ≤ 2^R := by
  have pos : 0 < (R : ℚ) := by exact_mod_cast hR
  let x (i) := w i / R
  have nn (i) (hi : i ∈ S) : 0 ≤ x i := div_nonneg (hw i hi) pos.le
  have sum : ∑ i ∈ S, x i ≤ 1/2 := by
    unfold x
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ pos]
    linarith
  have small (i) (hi : i ∈ S) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨nn i hi, (single_le_sum nn hi).trans (by linarith)⟩
  have half : 1/2 ≤ ∏ i ∈ S, (1-x i) := (show 1/2 ≤ 1 - ∑ i ∈ S, x i by linarith).trans
    (lower S small)
  have both : (∏ i ∈ S, (1-x i)) * ∏ i ∈ S, (1+x i) ≤ 1 := by
    rw [← prod_mul_distrib]
    refine prod_le_one₀ (fun i hi => mul_nonneg (sub_nonneg.mpr (small i hi).2)
      (by linarith [nn i hi])) ?_
    intro i _
    nlinarith [sq_nonneg (x i)]
  have np : 0 ≤ ∏ i ∈ S, (1+x i) := prod_nonneg fun i hi => by linarith [nn i hi]
  have block : ∏ i ∈ S, (1+x i) ≤ 2 :=
    by nlinarith only [both, mul_le_mul_of_nonneg_right half np]
  refine le_trans ?_ (pow_le_pow_left₀ np block R)
  rw [← prod_pow]
  refine prod_le_prod₀ (fun i hi => by linarith [hw i hi]) ?_
  intro i hi
  have le := one_add_mul_le_pow (by linarith [nn i hi] : -2 ≤ x i) R
  rwa [show (R : ℚ)*x i = w i from mul_div_cancel₀ _ pos.ne'] at le

theorem shrink {n : ℕ} (pos : 0 < n) (S : Finset V) (w : V → ℚ)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ (n : ℚ)*w i ≤ 1/2) (small : ∑ i ∈ S, w i ≤ 1) :
    1 ≤ 2^(4*n) * ∏ i ∈ S, (1-(n : ℚ)*w i) := by
  have sum : 2 * ∑ i ∈ S, (2*n:ℚ)*w i ≤ ((4*n : ℕ) : ℚ) := by
    rw [← mul_sum]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℚ) n)]
  have bound := grow (by positivity) S (fun i => (2*n:ℚ)*w i)
    (fun i hi => mul_nonneg (by positivity) (hw i hi).1) sum
  have nn (i) (hi : i ∈ S) : 0 ≤ 1-(n:ℚ)*w i := by linarith [(hw i hi).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (prod_nonneg nn))
  rw [← prod_mul_distrib]
  apply one_le_prod₀
  intro i hi
  have a : 0 ≤ (n:ℚ)*w i := mul_nonneg (by positivity) (hw i hi).1
  nlinarith only [mul_nonneg a (sub_nonneg.mpr (hw i hi).2)]

end TruthMines.Results.LocalDegeneracy
