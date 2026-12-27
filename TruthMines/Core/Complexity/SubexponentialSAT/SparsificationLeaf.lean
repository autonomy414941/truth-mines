module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Positivity

/-! Weighted leaf counting for IPZ sparsification. The three branches
have weights (1,z,z)/(1+2z). Their total is one; every root-to-leaf
weight is bounded below by the uniform depth/rare-choice budgets. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical Topology
open Finset Filter Real

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def wordWeight (z : ℝ) (p : List FlowerBranch) : ℝ :=
  z ^ rareCount p / (1 + 2 * z) ^ p.length

lemma wordWeight_cons (z : ℝ) (hz : 0 < z) (b : FlowerBranch) (p : List FlowerBranch) :
    wordWeight z (b :: p) =
      wordWeight z p * (if b = .heart then 1 else z) / (1 + 2 * z) := by
  have hd : (1 + 2 * z) ≠ 0 := by positivity
  cases b <;> simp only [wordWeight, rareCount_cons, List.length_cons, ite_true,
    ite_false, pow_succ, pow_add, pow_zero, mul_one, reduceCtorEq] <;>
      field_simp

omit [Fintype X] in
theorem Tree.weight_sum_one {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (z : ℝ) (hz : 0 < z) :
    (T.leaves.map (fun l => wordWeight z l.1)).sum = 1 := by
  induction T with
  | leaf f h => simp [Tree.leaves, wordWeight, rareCount]
  | branch w hw heart petals both hh hp hb =>
      simp only [Tree.leaves, List.map_append, List.map_map, List.sum_append]
      simp only [Function.comp_def, wordWeight_cons z hz, ite_true, ite_false, reduceCtorEq]
      have hs (l : List (List FlowerBranch × ClauseFamily X)) (c : ℝ) :
          (l.map (fun t => wordWeight z t.1 * c / (1 + 2 * z))).sum =
          (l.map (fun t => wordWeight z t.1)).sum * c / (1 + 2 * z) := by
        induction l with
        | nil => simp
        | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            ring
      simp only [hs, hh, hp, hb]
      have hd : (1 + 2 * z) ≠ 0 := by positivity
      field_simp
      ring

private theorem pow_antitone_le_one (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : z ^ b ≤ z ^ a := by
  calc
    _ = z ^ a * z ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ z ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz h1) (by positivity)
    _ = _ := mul_one _

private theorem weight_lower (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (D : ℕ) (R : ℝ) (p : List FlowerBranch)
    (hd : p.length ≤ D) (hr : (rareCount p : ℝ) ≤ R) :
    z ^ R / (1 + 2 * z) ^ D ≤ wordWeight z p := by
  unfold wordWeight
  have hnum : z ^ R ≤ z ^ rareCount p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hz hz1 hr
  have hden : (1 + 2 * z) ^ p.length ≤ (1 + 2 * z) ^ D :=
    pow_le_pow_right₀ (by linarith) hd
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hz.le _) (by positivity) hden |>.trans
    (div_le_div_of_nonneg_right hnum (by positivity))

omit [Fintype X] in
/-- Count leaves without any appeal to a binomial-entropy
approximation, or to a nonconstructive choice of a favorable branch. -/
theorem Tree.card_le_weighted {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (D : ℕ) (R : ℝ) (h : ∀ l ∈ T.leaves,
      l.1.length ≤ D ∧ (rareCount l.1 : ℝ) ≤ R) :
    (T.leaves.length : ℝ) ≤ (1 + 2 * z) ^ D / z ^ R := by
  have hi (l : List (List FlowerBranch × ClauseFamily X))
      (hl : ∀ v ∈ l, v.1.length ≤ D ∧ (rareCount v.1 : ℝ) ≤ R) :
      (l.length : ℝ) * (z ^ R / (1 + 2 * z) ^ D) ≤
        (l.map (fun v => wordWeight z v.1)).sum := by
    induction l with
    | nil => simp
    | cons v vs ih =>
        have hv := hl v List.mem_cons_self
        have hh := weight_lower z hz hz1 D R v.1 hv.1 hv.2
        have hi := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          List.map_cons, List.sum_cons]
        linarith
  have hs := hi T.leaves h
  rw [T.weight_sum_one z hz] at hs
  have hp := Real.rpow_pos_of_pos hz R
  have hd : 0 < (1 + 2 * z) ^ D := by positivity
  apply (le_div_iff₀ hp).mpr
  rw [← mul_div_assoc, div_le_iff₀ hd, one_mul] at hs
  exact hs

/-- Every leaf of the original tree meets the introduction and rare
branch budgets at width k, with no assumptions on the initial clause
occurrence counts. -/
theorem Tree.initial_leaf_budget {a k : ℕ} (ha : 1 < a) (F : ClauseFamily X)
    (hw : ∀ p ∈ F, p.card ≤ k) (hn : ∀ p ∈ F, p.Nonempty)
    (T : Tree (thresholdFor a) (prune F)) :
    ∀ l ∈ T.leaves, l.1.length ≤ introBudget a k * Fintype.card X ∧
      (rareCount l.1 : ℝ) ≤ (k : ℝ) * Fintype.card X / a := by
  intro l hl
  obtain ⟨A, hA, _⟩ := T.history_of_leaf ha (history_initial _ F k hw hn) hl
  have hd := hA.depth_budget
  have hr := hA.rare_budget (Nat.zero_lt_of_lt ha)
  simp only [Nat.zero_add] at hd hr
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hr'
  exact ⟨hd, hr'⟩

/-- Bound the number of leaves by the product exponential, expressed
using a concrete, positive tuning parameter z. -/
theorem Tree.initial_card_le_exp {a k : ℕ} (ha : 1 < a) (F : ClauseFamily X)
    (hw : ∀ p ∈ F, p.card ≤ k) (hn : ∀ p ∈ F, p.Nonempty)
    (T : Tree (thresholdFor a) (prune F)) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    (T.leaves.length : ℝ) ≤ Real.exp (Fintype.card X *
      (2 * z * introBudget a k + (k : ℝ) / a * (-Real.log z))) := by
  have h := T.card_le_weighted z hz hz1 _ _ (T.initial_leaf_budget ha F hw hn)
  refine h.trans ?_
  calc
    _ ≤ (Real.exp (2 * z)) ^ (introBudget a k * Fintype.card X) /
        z ^ ((k : ℝ) * Fintype.card X / a) := by
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * z)]) _)
        (Real.rpow_nonneg hz.le _)
    _ = _ := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hz, ← Real.exp_sub]
      congr 1
      push_cast
      ring

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

