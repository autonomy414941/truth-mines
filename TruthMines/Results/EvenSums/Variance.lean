module

public import TruthMines.Results.EvenSums.Pairs

/-!
# A sharp mean square bound on the remaining coordinates
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.EvenSums

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b s : ℕ}

theorem weighted_signed_sq (hs : 2 ≤ s) (f : A → Word a) (w : A → ℝ) :
    ∑ u ∈ hits s f, (∑ i, sign i.1 * w (u i))^2 ≤
      ∑ i, ∑ u ∈ hits s f, (w (u i))^2 := by
  let c := correlation s f w
  have hh (i j : Slots s) :
      ∑ u ∈ hits s f, (sign i.1 * w (u i)) * (sign j.1 * w (u j)) ≤
      sign i.1 * sign j.1 * c + if i = j then ∑ u ∈ hits s f, (w (u i))^2 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [mul_mul_mul_comm (sign i.1) _ (sign i.1), sign_sq, one_mul, ite_true, sq]
      exact le_add_of_nonneg_left (correlation_nonneg _ _ _)
    · rw [ite_eq_right h, add_zero]
      exact off_diagonal hs h f w
  have he (u : Tuple s A) : (∑ i, sign i.1 * w (u i))^2 =
      ∑ i, ∑ j, (sign i.1 * w (u i)) * (sign j.1 * w (u j)) := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  refine (sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ hh i j))).trans ?_
  simp [sum_add_distrib, ← sum_mul, ← mul_sum, sign_sum]

theorem signed_sq (hs : 2 ≤ s) (f : A → Word a) (w : A → ℝ)
    (hw : ∀ x, w x * w x = 1) :
    ∑ u ∈ hits s f, (∑ i, sign i.1 * w (u i))^2 ≤ (2*s:ℕ) * energy s f := by
  simpa only [sq, hw, sum_const, nsmul_eq_mul, card_univ, card_slots, mul_one, energy] using
    weighted_signed_sq hs f w

omit [Fintype A] in
theorem signed_row (g : A → Word b) (u : Tuple s A) (k : Fin b) :
    (∑ i, sign i.1 * sign (g (u i) k)) = 2 * (((delta g u k).val : ℝ) - s) := by
  have h (d : Bool) : (∑ j, sign (g (u (d,j)) k)) = 2 * row g u d k - (s:ℝ) := by
    have e (b : Bool) : sign b = 2 * (b.toNat : ℝ) - 1 := by cases b <;> norm_num [sign]
    simp_rw [e, sum_sub_distrib, ← mul_sum]
    simp [row]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_sum, h, delta_val]
  norm_num [sign]
  ring

def cost (z : Fin b → Grid s) : ℝ := ∑ k, ((z k).val - (s:ℝ))^2

theorem cost_bound (hs : 2 ≤ s) (f : A → Word a) (g : A → Word b) :
    ∑ u ∈ hits s f, cost (delta g u) ≤ (b:ℝ)*s/2 * energy s f := by
  have hk (k : Fin b) :
      ∑ u ∈ hits s f, (((delta g u k).val:ℝ) - s)^2 ≤ (s:ℝ)/2 * energy s f := by
    have h := signed_sq hs f (fun x ↦ sign (g x k)) (fun _ ↦ sign_sq _)
    simp_rw [signed_row, mul_pow, ← mul_sum] at h
    push_cast at h
    linarith
  unfold cost
  rw [sum_comm]
  refine (sum_le_sum (fun k _ ↦ hk k)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end TruthMines.Results.EvenSums
