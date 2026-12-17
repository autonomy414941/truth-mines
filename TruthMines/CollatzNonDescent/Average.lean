module

public import TruthMines.CollatzNonDescent.Prices

/-!
# Average distance in a list of words

The empirical means give a product of subprobabilities by
`cosh t ≤ exp (t²/2)`. Its average log weight computes the average
Hamming distance exactly. The words may occur with multiplicity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Real
open scoped Classical

variable {α : Type} {b : ℕ}

private def fieldCost (t : Fin b → ℝ) (u : Word b) :=
  ∑ i, (t i * spin (u i) - (t i)^2/2 - log 2)

private theorem field_sum (t : Fin b → ℝ) :
    ∑ u, exp (fieldCost t u) ≤ 1 := by
  refine tensor_weight (fun i x ↦ t i * spin x - (t i)^2/2 - log 2) ?_
  intro i
  simp only [Fintype.sum_bool,spin,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg,
    exp_sub,exp_log (by norm_num : (0:ℝ) < 2),← add_div]
  have h := cosh_le_exp_half_sq (t i)
  rw [cosh_eq] at h
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ (exp_pos _)]
  linarith

private theorem field_list (S : Finset α) (B : α → Word b) (t : Fin b → ℝ)
    (M : ℝ) (h : ∀ u, ((S.filter fun x ↦ B x = u).card : ℝ) ≤ exp M) :
    ∑ x ∈ S, exp (fieldCost t (B x)) ≤ exp M := by
  rw [← sum_fiberwise S B]
  refine le_trans ?_ (mul_le_of_le_one_left (exp_pos M).le (field_sum t))
  rw [sum_mul]
  refine sum_le_sum fun u _ ↦ ?_
  simp_rw [mul_comm (exp (fieldCost t u))]
  convert sum_le_card_nsmul _ _ _ (fun x hx ↦
    le_of_eq (congrArg (fun v ↦ exp (fieldCost t v)) (mem_filter.mp hx).2)) |>.trans
    (show (S.filter fun x ↦ B x = u).card • exp (fieldCost t u) ≤ exp M * exp (fieldCost t u)
      by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (h u) (exp_pos _).le) using 1

private theorem field_identity (S : Finset α) (B : α → Word b)
    (t : Fin b → ℝ) (ht : ∀ i, ∑ x ∈ S, spin (B x i) = S.card * t i) :
    (S.card : ℝ) * ∑ x ∈ S, fieldCost t (B x) +
      (∑ x ∈ S, ∑ y ∈ S, gap (B x) (B y)) =
      (S.card : ℝ)^2 * ((1/2 - log 2)*b) := by
  unfold fieldCost gap
  rw [sum_comm]
  conv_lhs =>
    rhs
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm (f := fun x i ↦ ∑ y ∈ S, (1-spin (B x i)*spin (B y i))/2),
    mul_sum,← sum_add_distrib]
  have eq (i : Fin b) :
      (S.card : ℝ) * (∑ x ∈ S, (t i * spin (B x i) - (t i)^2/2 - log 2)) +
        (∑ x ∈ S, ∑ y ∈ S, (1 - spin (B x i)*spin (B y i))/2) =
        (S.card : ℝ)^2 * (1/2 - log 2) := by
    simp only [div_eq_mul_inv,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,ht]
    ring
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem average_gap (S : Finset α) (B : α → Word b) (M : ℝ)
    (h : ∀ u, ((S.filter fun x ↦ B x = u).card : ℝ) ≤ exp M) :
    (S.card : ℝ)^2 * (log S.card - M + (1/2 - log 2)*b) ≤
      ∑ x ∈ S, ∑ y ∈ S, gap (B x) (B y) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let t (i : Fin b) := (∑ x ∈ S, spin (B x i)) / S.card
  have ht (i : Fin b) : ∑ x ∈ S, spin (B x i) = S.card * t i :=
    (mul_div_cancel₀ _ hn.ne').symm
  have hc := log_cost S _ M (field_list S B t M h)
  linarith only [mul_le_mul_of_nonneg_left hc hn.le, field_identity S B t ht]

end TruthMines.CollatzNonDescent
