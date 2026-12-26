module

import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
public import TruthMines.Results.OddCycleCapacity.Pattern
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Indexed families and the binary weights used to estimate their cost.
Each input letter will have total weight 1/2. Cost and marker probabilities
are multiplied by two, so they are normalized for these families. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.OddCycleCapacity

structure Family (k d : ℕ) where
  I : Type
  [finite : Fintype I]
  pat : I → Pattern k d

attribute [instance] Family.finite

namespace Family
variable {k d e : ℕ}

def mass (A : Family k d) : ℝ := ∑ i, (A.pat i).weight

def cost (A : Family k d) : ℝ := 2 * ∑ i, (A.pat i).weight * (A.pat i).fixed

def prob (A : Family k d) (P : Pattern k d → Prop) : ℝ :=
  2 * ∑ i, if P (A.pat i) then (A.pat i).weight else 0

theorem prob_nonneg (A : Family k d) (P : Pattern k d → Prop) : 0 ≤ A.prob P := by
  refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => ?_)
  split
  · exact (A.pat i).weight_pos.le
  · exact le_rfl

abbrev pure (p : Pattern k d) : Family k d where
  I := Unit
  pat _ := p

@[simp] theorem mass_pure (p : Pattern k d) : (pure p).mass = p.weight := by simp [mass, pure]
@[simp] theorem cost_pure (p : Pattern k d) : (pure p).cost = 2 * (p.weight * p.fixed) := by
  simp [cost, pure]

abbrev two (A : Fin 2 → Family k d) : Family k d where
  I := Σ b, (A b).I
  pat i := (A i.1).pat i.2

@[simp] theorem mass_two (A : Fin 2 → Family k d) :
    (two A).mass = (A 0).mass + (A 1).mass := by
  simp [mass, two, Fintype.sum_sigma, Fin.sum_univ_two]

@[simp] theorem cost_two (A : Fin 2 → Family k d) :
    (two A).cost = (A 0).cost + (A 1).cost := by
  simp [cost, two, Fintype.sum_sigma, Fin.sum_univ_two, mul_add]

@[simp] theorem prob_two (A : Fin 2 → Family k d) (P : Pattern k d → Prop) :
    (two A).prob P = (A 0).prob P + (A 1).prob P := by
  simp [prob, two, Fintype.sum_sigma, Fin.sum_univ_two, mul_add]

/-- The second family may depend on the first pattern. -/
abbrev bind (A : Family k d) (B : Pattern k d → Family k e) : Family k (d+e) where
  I := Σ i, (B (A.pat i)).I
  pat i := (A.pat i.1).cat ((B (A.pat i.1)).pat i.2)

abbrev prod (A : Family k d) (B : Family k e) : Family k (d+e) := A.bind fun _ => B

theorem mass_bind (A : Family k d) (B : Pattern k d → Family k e) :
    (A.bind B).mass = ∑ i, (A.pat i).weight * (B (A.pat i)).mass := by
  simp [mass, bind, Fintype.sum_sigma, mul_sum]

theorem mass_bind_half (A : Family k d) (B : Pattern k d → Family k e)
    (ha : A.mass = 1/2) (hb : ∀ i, (B (A.pat i)).mass = 1/2) :
    (A.bind B).mass = 1/4 := by
  rw [mass_bind]
  simp_rw [hb, ← sum_mul]
  change A.mass * _ = _
  rw [ha]
  norm_num

@[simp] theorem mass_prod (A : Family k d) (B : Family k e) :
    (A.prod B).mass = A.mass * B.mass := by rw [prod, mass_bind, ← sum_mul]; rfl

theorem cost_bind (A : Family k d) (B : Pattern k d → Family k e) :
    (A.bind B).cost = ∑ i, (A.pat i).weight *
      (2 * (A.pat i).fixed * (B (A.pat i)).mass + (B (A.pat i)).cost) := by
  simp only [cost, bind, Fintype.sum_sigma, Pattern.weight_cat, Pattern.fixed_cat,
    Nat.cast_add, mass, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

@[simp] theorem cost_prod (A : Family k d) (B : Family k e) :
    (A.prod B).cost = A.cost * B.mass + A.mass * B.cost := by
  rw [prod, cost_bind]
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  have eq : (∑ i, (A.pat i).weight * 2 * (A.pat i).fixed) = A.cost := by
    unfold cost
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq]
  rfl

/-- Discount the second cost by D on the marked part of the first family. -/
theorem cost_bind_le (A : Family k d) (B : Pattern k d → Family k e)
    (P : Pattern k d → Prop) (C D : ℝ)
    (ha : A.mass = 1/2) (hb : ∀ i, (B (A.pat i)).mass = 1/2)
    (hc : ∀ i, (B (A.pat i)).cost ≤ C - if P (A.pat i) then D else 0) :
    (A.bind B).cost ≤ (A.cost + C - A.prob P * D) / 2 := by
  rw [cost_bind]
  calc
    _ ≤ ∑ i, ((A.pat i).weight * (A.pat i).fixed + (A.pat i).weight * C -
          (if P (A.pat i) then (A.pat i).weight else 0) * D) := by
      apply sum_le_sum
      intro i _
      rw [hb]
      have h := mul_le_mul_of_nonneg_left (hc i) (A.pat i).weight_pos.le
      split_ifs at * <;> linarith
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
      unfold cost prob
      unfold mass at ha
      rw [ha]
      ring

abbrev mark (A : Family k d) (h l : Prop) : Family k d where
  I := A.I
  pat i := { A.pat i with high := (A.pat i).high ∨ h, low := (A.pat i).low ∨ l }

@[simp] theorem mass_mark (A : Family k d) (h l : Prop) : (A.mark h l).mass = A.mass := rfl
@[simp] theorem cost_mark (A : Family k d) (h l : Prop) : (A.mark h l).cost = A.cost := rfl


private theorem marked_prob (A : Family k d) (B : Family k e)
    (P : Pattern k d → Prop) (h : Prop) :
    (2 * ∑ i : Σ _ : A.I, B.I, @ite ℝ (P (A.pat i.1) ∨ h) (Classical.propDecidable _)
      ((A.pat i.1).cat (B.pat i.2)).weight 0) =
      (if h then 2 * A.mass else A.prob P) * B.mass := by
  by_cases hh : h
  · simp only [Fintype.sum_sigma, hh, or_true, ite_true, Pattern.weight_cat, mass,
      ← mul_sum, ← sum_mul, mul_assoc]
  · simp only [Fintype.sum_sigma, hh, or_false, ite_false, Pattern.weight_cat, prob, mass]
    rw [mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_sum]

theorem prob_high (A : Family k d) (B : Family k e) (h l : Prop) :
    ((A.prod B).mark h l).prob Pattern.high =
      (if h then 2 * A.mass else A.prob Pattern.high) * B.mass :=
  marked_prob A B Pattern.high h

theorem prob_low (A : Family k d) (B : Family k e) (h l : Prop) :
    ((A.prod B).mark h l).prob Pattern.low =
      (if l then 2 * A.mass else A.prob Pattern.low) * B.mass :=
  marked_prob A B Pattern.low l

end Family
end TruthMines.Results.OddCycleCapacity
