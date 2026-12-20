module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
The lower walk in Green and Sawhney, arXiv:2604.28116,
§§5–6, (8.5)–(8.6) and (15.24). We normalize by h'(0).
With a cutoff on the minimum, even the Poisson sums are finite, since a
jump past the absorbing boundary contributes zero.
-/

@[expose] public section

noncomputable section
namespace Green87
open Finset Real

/-- All distinct subset sums, with one binary choice per entry. -/
def sums : List ℤ → Finset ℤ
  | [] => {0}
  | x :: a => sums a ∪ (sums a).image (x + ·)

/-- The statistic τ* at a block boundary, equation (6.1). -/
def tau (a : List ℤ) : ℝ := (sums a).card / (2 : ℝ) ^ a.length

/-- CDF for the rounded location in block (i,i+1]. -/
def cdf (i k : ℕ) : ℝ :=
  min 1 (max 0 ((harmonic k : ℝ) / log 2 - i))

def atom (i k : ℕ) : ℝ := cdf i (k+1) - cdf i k

/-- Append j independent rounded locations from block (i,i+1].
Index k represents the integer k+1. -/
def draws (i : ℕ) (f : List ℤ → ℝ) : ℕ → List ℤ → ℝ
  | 0, a => f a
  | j+1, a => ∑ k ∈ range (2^(i+1)), atom i k * draws i f j (((k:ℤ)+1) :: a)

/-- The lower harmonic function h'/h'(0), solved successively for the
unique upward step in the killed Poisson recurrence (8.5). -/
def renew : ℕ → ℝ
  | 0 => 1
  | n+1 => exp 1 * renew n - ∑ j ∈ range (n+1), renew (n-j) / (j+1).factorial
termination_by n => n
decreasing_by all_goals omega

/-- Expectation killed below -m. The flag records a visit to -m, so
the retained paths have minimum exactly -m. The first argument to f at
time i is m+i. Subtracting the list length gives height above -m. -/
def killed (m : ℕ) (f : ℕ → List ℤ → ℝ) : ℕ → ℕ → Bool → List ℤ → ℝ
  | 0, i, hit, a => if hit then f (m+i) a else 0
  | l+1, i, hit, a =>
    (∑ j ∈ range (m+i+2-a.length), draws i
      (killed m f l (i+1) (hit || (a.length+j == m+i+1))) j a / j.factorial) / exp 1

/-- On the nonnegative paths the minimum is attained at time zero. -/
def walk (f : ℕ → List ℤ → ℝ) (l i : ℕ) := killed 0 f l i true

@[simp] lemma walk_zero (f : ℕ → List ℤ → ℝ) (i : ℕ) (a : List ℤ) :
    walk f 0 i a = f i a := by simp [walk, killed]

lemma walk_succ (f : ℕ → List ℤ → ℝ) (l i : ℕ) (a : List ℤ) :
    walk f (l+1) i a =
    (∑ j ∈ range (i+2-a.length), draws i (walk f l (i+1)) j a / j.factorial) / exp 1 := by
  simp [walk, killed]

/-- Contribution with τ* ≥ 1 - 2^(-370n), before wrapping log₂ τ* around the circle. -/
def payoff (n : ℕ) (c : ℝ) (i : ℕ) (a : List ℤ) : ℝ :=
  if 1 - 1 / (2:ℝ)^(370*n) ≤ tau a then renew (i-a.length) * tau a ^ c else 0

end Green87
