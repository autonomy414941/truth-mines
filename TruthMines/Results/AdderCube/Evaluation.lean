module

public import TruthMines.Results.AdderCube.Operator
public import TruthMines.Results.AdderSquare.Phase

/-!
# Evaluation at independent three-point variables
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

abbrev Draws (n : ℕ) := Fin n → Fin 3

variable {α : Type} [Fintype α] {n : ℕ}

def evaluate (B : Fin 3 → α → ℂ) (f : (Fin n → α) → ℝ) (w : Draws n) : ℂ :=
  ∑ u, (f u : ℂ) * ∏ j, B (w j) (u j)

theorem evaluate_cons (B : Fin 3 → α → ℂ) (f : (Fin (n+1) → α) → ℝ)
    (b : Fin 3) (w : Draws n) :
    evaluate B f (Fin.cons b w) =
      ∑ u : Fin n → α, (∑ k, B b k * (f (Fin.cons k u) : ℂ)) * ∏ j, B (w j) (u j) := by
  rw [evaluate, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)),
    Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (f (Fin.cons k u):ℂ) * (B b k * ∏ j, B (w j) (u j)) = _
  ring

namespace Sample

variable (s : Sample)

def prob : Fin 3 → ℝ := ![1-s.beta, s.beta/2, s.beta/2]

theorem prob_nonneg (k : Fin 3) : 0 ≤ s.prob k := by
  have := s.nonneg
  fin_cases k <;> norm_num [prob, s.le] <;> positivity

theorem prob_total : ∑ k, s.prob k = 1 := by
  norm_num [Fin.sum_univ_succ, prob]

def draws (n : ℕ) : Law (Draws n) where
  w w := ∏ j, s.prob (w j)
  nonneg w := prod_nonneg fun _ _ ↦ s.prob_nonneg _
  total := by
    change ∑ w : Fin n → Fin 3, ∏ j, (fun _ : Fin n ↦ s.prob) j (w j) = 1
    rw [← Fintype.prod_sum (fun _ : Fin n ↦ s.prob)]
    simp [s.prob_total]

theorem draws_cons (f : Draws (n+1) → ℝ) :
    (s.draws (n+1)).mean f = (s.draws n).mean (fun w ↦
      (1-s.beta)*f (Fin.cons 0 w) + s.beta*((f (Fin.cons 1 w)+f (Fin.cons 2 w))/2)) := by
  rw [Law.mean, BinaryAdder.sum_cons, sum_comm, Law.mean]
  apply sum_congr rfl
  intro w _
  simp only [draws, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num [prob]
  ring

def u (k : Fin 3) : ℂ :=
  if k = 0 then 0 else if k = 1 then (s.r:ℂ)*Complex.I else -(s.r:ℂ)*Complex.I

def bit (k : Fin 3) (x : Bool) : ℂ := if x then 1+s.u k else 1-s.u k

def phase (k : Fin 3) (d : Fin 4) : ℂ :=
  s.bit k false ^ (3-d.val) * s.bit k true ^ d.val

theorem bit_mean (x : Bool) : ∑ k, (s.prob k:ℂ)*s.bit k x = 1 := by
  cases x <;> norm_num [Fin.sum_univ_succ, prob, bit, u] <;> ring

end Sample

end TruthMines.Results.AdderCube
