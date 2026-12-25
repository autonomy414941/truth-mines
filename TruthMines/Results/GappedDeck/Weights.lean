module

public import TruthMines.Results.GappedDeck.Model

/-!
# Truncated polynomial weights and their boundary corrections
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

variable {f g : ℕ → ℝ} {c : ℝ}

lemma dot_congr (h : ∀ i ≤ N, f i = g i) : dot N d f = dot N d g := by
  exact sum_congr rfl fun i hi => by rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma dot_add (N : ℕ) (d f g : ℕ → ℝ) :
    dot N d (fun i => f i + g i) = dot N d f + dot N d g := by
  simp only [dot,mul_add,sum_add_distrib]

lemma dot_sub (N : ℕ) (d f g : ℕ → ℝ) :
    dot N d (fun i => f i - g i) = dot N d f - dot N d g := by
  simp only [dot,mul_sub,sum_sub_distrib]

lemma dot_smul (N : ℕ) (d : ℕ → ℝ) (c : ℝ) (f : ℕ → ℝ) :
    dot N d (fun i => c * f i) = c * dot N d f := by
  rw [dot,dot,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def spike (a i : ℕ) : ℝ := if i = a then 1 else 0

lemma dot_spike (d : ℕ → ℝ) (ha : a ≤ N) : dot N d (spike a) = d a := by
  simp [dot,spike,mul_ite,Nat.lt_succ_of_le ha]

@[simp] lemma count_zero (i : ℕ) : count 0 i = 1 := by simp [count]

lemma count_one (i : ℕ) : count 1 i = i - 1 + spike 0 i := by
  cases i with
  | zero => simp [count,spike]
  | succ i => simp [count,spike]

/-- Factorials clear the denominators at each degree. -/
def basis (j : ℕ) : ℝ[X] := (descPochhammer ℝ j).comp (X - C (j:ℝ))

lemma basis_eval (j i : ℕ) : (basis j).eval (i:ℝ) = (descPochhammer ℝ j).eval (i - (j:ℝ)) := by
  rw [basis,eval_comp,eval_sub,eval_X,eval_C]

lemma basis_count (h : j ≤ i) :
    (basis j).eval (i:ℝ) = (j.factorial:ℝ) * count j i := by
  rw [basis_eval,← Nat.cast_sub h,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,count]

lemma count_two (i : ℕ) :
    count 2 i = ((i:ℝ)-2)*(i-3)/2 - 3*spike 0 i - spike 1 i := by
  rcases i with _|(_|i)
  · norm_num [count,spike]
  · norm_num [count,spike]
  have h := basis_count (show 2 ≤ i+2 by omega)
  rw [basis_eval,show (2:ℕ) = 1+1 by rfl,descPochhammer_succ_eval,
    descPochhammer_one,eval_X] at h
  norm_num [Nat.factorial] at h
  simp only [spike,show i+2 ≠ 0 by omega,show i+2 ≠ 1 by omega,ite_false]
  push_cast
  linarith

end

end TruthMines.Results.GappedDeck
