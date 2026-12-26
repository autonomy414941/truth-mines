module

public import TruthMines.Results.UserGap.Cube
public import Mathlib.Analysis.Convex.Deriv

/-!
# Strict finite differences of the log factorial
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

section

variable {α : Type} [Add α] [One α]

def step (f : α → ℝ) (x : α) := f x - f (x+1)

def diff : ℕ → (α → ℝ) → α → ℝ
  | 0,f => f
  | n+1,f => step (diff n f)

theorem diff_step (n : ℕ) (f : α → ℝ) : diff (n+1) f = diff n (step f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

end

private def recip (x : ℝ) := x⁻¹

private theorem next (n : ℕ) {x : ℝ} (hx : 0 < x) :
    diff (n+1) recip x = ((n:ℝ)+1)/(x+n+1) * diff n recip x := by
  induction n generalizing x with
  | zero =>
    simp only [diff, step, recip, Nat.cast_zero]
    field_simp
    ring
  | succ n ih =>
    rw [diff,step,ih hx, ih (by positivity : 0 < x+1)]
    have he : diff n recip (x+1) =
        diff n recip x - ((n:ℝ)+1)/(x+n+1) * diff n recip x := by
      have ht := ih hx
      rw [diff,step] at ht
      linarith
    rw [he, Nat.cast_succ]
    field_simp
    ring

private theorem positive (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < diff n recip x := by
  induction n with
  | zero => exact inv_pos.mpr hx
  | succ n ih =>
    rw [next n hx]
    positivity

private theorem derivative (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (diff n log) (diff n recip x) x := by
  induction n generalizing x with
  | zero => exact hasDerivAt_log hx.ne'
  | succ n ih =>
    have h := (ih (by positivity : 0 < x+1)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at h
    exact (ih hx).sub h

private theorem increasing (n : ℕ) : StrictMonoOn (diff n log) (Set.Ioi 0) := by
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _)
    (fun _ hx ↦ (derivative n hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (derivative n (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx ↦ positive n (interior_subset hx))

def logFact (k : ℕ) := log k.factorial

private theorem reduce (n k : ℕ) : diff (n+1) logFact k = -diff n log (k+1:ℝ) := by
  induction n generalizing k with
  | zero =>
    simp only [diff,step,logFact,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rw [log_mul (by positivity) (by positivity)]
    ring
  | succ n ih =>
    rw [diff,step,ih,ih,diff,step,Nat.cast_add,Nat.cast_one]
    ring

theorem diff_logFact {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < diff n logFact k := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1+1 := ⟨n-2, by omega⟩
  rw [reduce,diff,step,neg_pos,sub_neg]
  exact increasing m (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    (by linarith)

end TruthMines.Results.UserGap
