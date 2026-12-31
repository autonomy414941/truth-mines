module

public import TruthMines.Results.SyncTrace.Mean
public import Mathlib.Data.List.Rotate

/-!
# An embedding polynomial for testing a source prefix
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

open Polynomial

/-- Each skipped letter before the last match contributes one power.
The remaining suffix is scored by f. -/
def embed (f : Signal) : Bits → Bits → ℂ[X]
  | [], x => C (f x)
  | _::_, [] => 0
  | b::w, a::x => Polynomial.X*embed f (b::w) x + if a = b then embed f w x else 0
termination_by _ x => x.length

def pull (z : ℂ) (w : Bits) (f : Signal) (x : Bits) := (embed f w x).eval z

@[simp] lemma pull_nil (z : ℂ) (f : Signal) (x : Bits) : pull z [] f x = f x := by
  simp [pull,embed]

@[simp] lemma pull_empty (z : ℂ) (b : Sym) (w : Bits) (f : Signal) :
    pull z (b::w) f [] = 0 := by simp [pull,embed]

lemma pull_cons (z : ℂ) (a b : Sym) (w x : Bits) (f : Signal) :
    pull z (b::w) f (a::x) =
      z*pull z (b::w) f x + if a = b then pull z w f x else 0 := by
  by_cases h : a = b <;> simp [pull,embed,h]

lemma pull_zero (w x : Bits) (f : Signal) :
    pull 0 w f x = if x.take w.length = w then f (x.drop w.length) else 0 := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    cases x with
    | nil => simp
    | cons a x =>
      by_cases h : a = b <;> simp [pull_cons,h,ih]

lemma pull_bound (hz : ‖z‖ ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B) (hx : x.length ≤ n) (w : Bits) :
    ‖pull z w f x‖ ≤ (↑x.length+1)^w.length*B := by
  induction x generalizing w with
  | nil =>
    cases w with
    | nil => simpa using hf [] (by simp)
    | cons => simpa using hB
  | cons a x ih =>
    cases w with
    | nil => simpa using hf (a::x) hx
    | cons b w =>
      have hl : x.length ≤ n := by simp only [List.length_cons] at hx; omega
      rw [pull_cons,List.length_cons,List.length_cons,Nat.cast_succ]
      have h₁ := norm_add_le (z*pull z (b::w) f x) (if a=b then pull z w f x else 0)
      rw [norm_mul] at h₁
      have h₂ : ‖if a=b then pull z w f x else (0:ℂ)‖ ≤ (↑x.length+1)^w.length*B := by
        split
        · exact ih hl w
        rw [norm_zero]
        positivity
      refine h₁.trans ((add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (ih hl (b::w))) h₂).trans ?_)
      rw [List.length_cons,pow_succ,pow_succ,
        show (↑x.length+1)^w.length*(↑x.length+1)*B + (↑x.length+1)^w.length*B =
          (↑x.length+1)^w.length*(↑x.length+1+1)*B by ring]
      gcongr; linarith

end

end TruthMines.Results.CircularTrace
