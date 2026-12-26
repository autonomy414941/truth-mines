module

public import TruthMines.Results.FractionalDP.Rates

/-!
# Charging internal edges in the earlier neighborhood
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

namespace Rates

variable {t d : ℕ} {A : Rates t d} {w : V → ℝ} {B P : Finset V} {G : SimpleGraph V} {x y : V}

/-- Credit for the influence of decisions already made inside B.
Here P is the set of processed vertices. -/
def credit (G : SimpleGraph V) (B P : Finset V) (w : V → ℝ) : ℝ :=
  ∑ i ∈ B ∩ P, w i * mass G B w i

theorem Good.mass_nn (h : A.Good w) (i : V) : 0 ≤ mass G B w i :=
  sum_nonneg fun j _ => h.nn j

theorem Good.mass_le (h : A.Good w) (i : V) :
    mass G B w i ≤ ∑ j ∈ B, w j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => h.nn j

private theorem row_le (h : A.Good w) (hs : ∑ i ∈ B, w i ≤ 2*A.L) (i : V) :
    w i * mass G B w i ≤ A.a * w i + A.b * excess G t A.c B w i ^ t := by
  by_cases sm : mass G B w i ≤ A.a
  · have hn := mul_nonneg A.large_nn
      (pow_nonneg (le_max_left 0 (mass G B w i - t*(2*A.c))) t)
    unfold excess
    nlinarith [mul_le_mul_of_nonneg_left sm (h.nn i)]
  have he : A.a/2 ≤ excess G t A.c B w i :=
    le_trans (by linarith [A.discount]) (le_max_right _ _)
  have ha := A.small_pos
  calc
    _ ≤ 2*A.c * (2*A.L) := mul_le_mul (h.ub i) ((h.mass_le i).trans hs)
      (h.mass_nn i) (mul_nonneg (by norm_num) A.cap_pos.le)
    _ ≤ A.b * (A.a/2)^t := A.large
    _ ≤ A.b * excess G t A.c B w i ^ t := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he t) A.large_nn
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg ha.le (h.nn i))

theorem credit_bound (sparse : Sparse G t B) (h : A.Good w)
    (hs : ∑ i ∈ B, w i ≤ 2*A.L) :
    2 * credit G B P w ≤ A.δ * A.L := by
  apply le_trans _ A.budget
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold credit
  apply (sum_le_sum fun i (_ : i ∈ B ∩ P) => row_le (G := G) h hs i).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ => h.nn i).trans hs)
      A.small_pos.le
  · exact mul_le_mul_of_nonneg_left
      ((tuple_bound sparse h.nn A.cap_pos.le h.ub inter_subset_left).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun i _ => h.nn i) hs t) (by positivity)))
      A.large_nn

/-- Linear discount with the credit for internal edges restored. -/
def balance (A : Rates t d) (G : SimpleGraph V) (B P : Finset V) (w : V → ℝ) : ℝ :=
  (1-A.δ)*A.L - (∑ i ∈ B, w i) + 2 * credit G B P w

theorem balance_le (sparse : Sparse G t B) (h : A.Good w)
    (hs : ∑ i ∈ B, w i ≤ 2*A.L) :
    A.balance G B P w ≤ A.L - ∑ i ∈ B, w i := by
  unfold balance
  linarith [credit_bound (P := P) sparse h hs]

/-- A score in [0,w y] for the still undecided vertex y. -/
def score (A : Rates t d) (G : SimpleGraph V) (B P : Finset V) (w : V → ℝ) (y : V) :=
  if ∑ i ∈ B, w i ≤ A.L then
    w y * max 0 (A.balance G B P w) / A.L
  else 0

theorem score_nn (h : A.Good w) : 0 ≤ A.score G B P w y := by
  unfold score
  split
  · exact div_nonneg (mul_nonneg (h.nn y) (le_max_left _ _)) A.log_pos.le
  exact le_rfl

theorem score_le (sparse : Sparse G t B) (h : A.Good w) :
    A.score G B P w y ≤ w y := by
  unfold score
  split
  next hs =>
    rw [div_le_iff₀ A.log_pos]
    refine mul_le_mul_of_nonneg_left (max_le A.log_pos.le ?_) (h.nn y)
    apply le_trans (balance_le sparse h (hs.trans (by linarith [A.log_pos])))
    exact sub_le_self _ (sum_nonneg fun i _ => h.nn i)
  exact h.nn y

theorem score_floor (sparse : Sparse G t B) (h : A.Good w)
    (hs : ∑ i ∈ B, w i ≤ 2*A.L) :
    w y * A.balance G B P w / A.L ≤ A.score G B P w y := by
  unfold score
  split
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (h.nn y)) A.log_pos.le
  next h' =>
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (h.nn y)
        (le_trans (balance_le sparse h hs) (by linarith))) A.log_pos.le

end Rates

end TruthMines.Results.FractionalDP
