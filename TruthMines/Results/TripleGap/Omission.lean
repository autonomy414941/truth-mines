module

public import TruthMines.Results.TripleGap.Column

/-!
# A single slot with few extreme triple counts in weighted mean
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b : ℕ}

def beta := r/(3+4*r)

theorem beta_pos : 0 < beta := by unfold beta; have := r_pos; positivity

theorem extreme_bound (f : A → Word a) (g : A → Word b) (k : Fin b) :
    ∑ j, ∑ u ∈ hits 2 f, (extreme (digit j g u k).val : ℝ) * value g u ≤
      4 * (beta * Q f g) := by
  let T (u : Quad A) := ∏ i, parity (g (u i) k)
  have he (u : Quad A) :
      2 * ∑ j, (extreme (digit j g u k).val : ℝ) * value g u =
        value g u - T u * value g u := by
    by_cases h : value g u = 0
    · simp [h]
    rw [← sum_mul, ← mul_assoc, extremes g u k h, sub_mul, one_mul]
  have hh := parity_bound f g k
  have hc : 0 < 3+4*r := by have := r_pos; positivity
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) hc)
  rw [sum_comm, mul_comm 2 (3+4*r), mul_assoc, mul_assoc (3+4*r) 2,
    show (3+4*r) * (2 * (4 * (beta * Q f g))) = 8 * r * Q f g by
      unfold beta; field_simp; ring]
  rw [mul_sum (a := 2)]
  simp_rw [he, sum_sub_distrib]
  change (3+4*r) * (Q f g - ∑ u ∈ hits 2 f, (∏ i, parity (g (u i) k)) * value g u) ≤ _
  linarith

def countExt (z : Fin b → Count 2) := ∑ k, (extreme (z k).val : ℝ)

theorem omission (f : A → Word a) (g : A → Word b) :
    ∃ j, ∑ u ∈ hits 2 f, countExt (digit j g u) * value g u ≤ (b:ℝ) * beta * Q f g := by
  by_contra! h
  have hi := sum_lt_sum_of_nonempty (univ_nonempty (α := I)) (fun j _ ↦ h j)
  have he (j : I) : ∑ u ∈ hits 2 f, countExt (digit j g u) * value g u =
      ∑ k, ∑ u ∈ hits 2 f, (extreme (digit j g u k).val : ℝ) * value g u := by
    simp only [countExt, sum_mul]
    rw [sum_comm]
  simp_rw [he] at hi
  rw [sum_comm, sum_const, card_univ, card_slots, nsmul_eq_mul] at hi
  have hh := sum_le_sum (s := univ) (fun k _ ↦ extreme_bound f g k)
  rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hh
  push_cast at hi
  linarith

end TruthMines.Results.TripleGap
