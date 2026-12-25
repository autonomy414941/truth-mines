module

public import TruthMines.Results.RandomTranslateCoverage.Replacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward reoptimization

The blocks are listed with the last block first. For each assignment on
the later blocks, W is the weight left by those blocks and v is their total
number of incidences divided by N.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace TruthMines.Results.RandomTranslateCoverage

variable {N : ℕ} [NeZero N]
variable (rep : Finset (ZMod N) → Finset (ZMod N))

/-- The union of the blocks processed so far in forward order. -/
def rows : List (Finset (ZMod N)) → Finset (ZMod N)
  | [] => ∅
  | Q :: qs => rows qs ∪ Q

/-- All the sets of rows are disjoint, and the margin in the deletion
estimate is large enough at each cut. -/
def SmallBlocks (T : ℕ) (g a ρ : ℝ) : List (Finset (ZMod N)) → Prop
  | [] => True
  | Q :: qs =>
    Disjoint (rows qs) Q ∧
    g + Q.card + ((rows qs).card : ℝ) * (Q.card * (T : ℝ) / N) ≤ a * ρ ∧
    SmallBlocks T g a ρ qs

/-- Simultaneous events (5), (6), and (7). Each possible assignment of a
representative is included before the optimizing shifts are chosen. -/
def BlockEstimates (T : ℕ) (g ξ χ η : ℝ) :
    List (Finset (ZMod N)) → (ZMod N → ℝ) → ℝ → Prop
  | [], W, v => Real.exp (-v) - η ≤ (∑ x, W x) / N
  | Q :: qs, W, v =>
    (∀ B : Finset (ZMod N), B.card ≤ T → PrivateSurplus W (rows qs) B g →
      hitMean (residual W (rows qs) B) Q B ≤
        hitMean (residual W (rows qs) B) Q (rep B) + ξ) ∧
    (∀ B : Finset (ZMod N), B.card ≤ T → excess Q (rep B) ≤ χ) ∧
    (∀ B : Finset (ZMod N), B.card ≤ T →
      BlockEstimates T g ξ χ η qs (residual W Q (rep B))
        (v + (Q.card : ℝ) * (rep B).card / N))

omit [NeZero N] in
private lemma step_exponent (P Q B : Finset (ZMod N)) (hd : Disjoint P Q)
    (hrep : (rep B).card = B.card) (v a : ℝ) :
    v + (Q.card : ℝ) * (rep B).card / N + (P.card + a) * B.card / N =
       v + ((P ∪ Q).card + a) * B.card / N := by
  rw [hrep, card_union_of_disjoint hd, Nat.cast_add]
  ring

/-- On the simultaneous replacement and concentration events, all shifts
satisfy the coverage lower bound with accumulated additive errors. -/
theorem backward_bound {T : ℕ} {a ρ g ξ χ η cap : ℝ}
    (hrep : ∀ B : Finset (ZMod N), B.card ≤ T → (rep B).card = B.card)
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hs : 0 ≤ ξ + χ) (hη : 0 ≤ η)
    (qs : List (Finset (ZMod N))) (hsize : SmallBlocks T g a ρ qs)
    (W : ZMod N → ℝ) (v : ℝ) (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hcap : v + ((rows qs).card + a) * T / N ≤ cap)
    (hest : BlockEstimates rep T g ξ χ η qs W v)
    (B : Finset (ZMod N)) (hB : B.card ≤ T) :
    1 - Real.exp cap * (η + qs.length * (ξ + χ)) ≤
      Real.exp v * penalty W (rows qs) a ρ B := by
  induction qs generalizing W v B with
  | nil =>
    simp only [rows, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    rw [BlockEstimates] at hest
    simp only [rows, card_empty, Nat.cast_zero, zero_add] at hcap
    have hv : v ≤ cap := le_trans (le_add_of_nonneg_right (by positivity)) hcap
    have hl : Real.exp (-v) - η ≤ loss W ∅ B + ρ := by
      apply hest.trans
      simpa [loss, residual] using le_add_of_nonneg_right (a := (∑ x, W x) / N) hρ
    have hpen : loss W ∅ B + ρ ≤ penalty W ∅ a ρ B := by
      apply le_mul_of_one_le_left (add_nonneg (loss_nonneg W ∅ B hW) hρ)
      exact Real.one_le_exp_iff.mpr (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (hl.trans hpen) (Real.exp_pos v).le
    rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hv) hη) 1) hmul
  | cons Q qs ih =>
    rw [SmallBlocks] at hsize
    obtain ⟨hd, hgap, hsmall⟩ := hsize
    rw [BlockEstimates] at hest
    obtain ⟨htest, hcollision, hnext⟩ := hest
    rw [rows] at hcap ⊢
    obtain ⟨S, hS, hmin⟩ := penalty_min W (rows qs ∪ Q) a ρ T
    have hpriv := penalty_prefix_surplus W (rows qs) Q S hW hd hS ha hρ hgap hmin
    have hm := replace_block W (rows qs) Q S (rep S) hW (htest S hS hpriv) (hcollision S hS)
    have hsub : v + (Q.card : ℝ) * (rep S).card / N + ((rows qs).card + a) * T / N ≤ cap := by
      rw [hrep S hS]
      rw [card_union_of_disjoint hd, Nat.cast_add] at hcap
      have hh : (Q.card : ℝ) * S.card / N ≤ (Q.card : ℝ) * T / N := by gcongr
      have he : ((rows qs).card + (Q.card : ℝ) + a) * T / N =
          Q.card * (T : ℝ) / N + ((rows qs).card + a) * T / N := by ring
      rw [he] at hcap
      linarith only [hcap, hh]
    have hi := ih hsmall _ _ (residual_bound W Q (rep S) hW) hsub (hnext S hS) S hS
    have hc : v + ((rows qs ∪ Q).card + a) * S.card / N ≤ cap := by
      apply le_trans _ hcap
      gcongr
    have hcomp := mul_le_mul_of_nonneg_left (hmin B hB) (Real.exp_pos v).le
    unfold penalty at hi hcomp
    rw [← mul_assoc, ← Real.exp_add, step_exponent rep _ _ _ hd (hrep S hS)] at hi
    rw [← mul_assoc, ← Real.exp_add] at hcomp
    apply le_trans _ hcomp
    have herr := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) hs
    have hstep := mul_le_mul_of_nonneg_left hm
      (Real.exp_pos (v + ((rows qs ∪ Q).card + a) * S.card / N)).le
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end TruthMines.Results.RandomTranslateCoverage
