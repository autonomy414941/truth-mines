module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for Real Boolean Bohnenblust–Hille Lower Bounds

Defines the real Walsh characters `chi`, mask Hamming weight `wt`, Bohnenblust–Hille
exponent `exponent d = 2d / (d + 1)`, and the witness predicate `Beats`, together with the
two headline claims `Claim.degree_sixty_four` and `Claim.boolean_bohnenblust_gt_two`.
-/

@[expose] public noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace TruthMines.Results.WalshLower

/-- We use `true` for `-1`, `false` for `+1`. -/
def sgn (x : Bool) : ℝ := if x then -1 else 1

/-- A mask is identified with the set of its `true` coordinates. -/
def wt {ι : Type} [Fintype ι] (a : ι → Bool) : ℕ := ∑ i, if a i then 1 else 0

def bit (a x : Bool) : ℝ := if a then sgn x else 1

def chi {ι : Type} [Fintype ι] (a x : ι → Bool) : ℝ := ∏ i, bit (a i) (x i)

def exponent (d : ℕ) : ℝ := 2 * (d : ℝ) / (d + 1)

/-- A real Walsh polynomial of degree at most `d`, in at most `24d` variables,
bounded by one at every sign vector, whose coefficient norm exceeds `C`. -/
def Beats (d : ℕ) (C : ℝ) : Prop :=
  ∃ n : ℕ, d ≤ n ∧ n ≤ 24 * d ∧ ∃ a : (Fin n → Bool) → ℝ,
    (∀ s, d < wt s → a s = 0) ∧
    (∀ x, |∑ s, a s * chi s x| ≤ 1) ∧
    C < (∑ s, |a s| ^ (exponent d)) ^ (exponent d)⁻¹

/-! ## Claims -/

/-- The immediate gain from the selector construction at degree 64. -/
def Claim.degree_sixty_four : Prop :=
  Beats 64 (2123 / 1000)

/-- For every sufficiently large degree, the optimal constant for real
Boolean Bohnenblust–Hille exceeds `2.07`. Every witness uses at most
`24d` variables. -/
def Claim.boolean_bohnenblust_gt_two : Prop :=
  ∀ (d : ℕ), 7074560000 ≤ d → Beats d (207 / 100)

end TruthMines.Results.WalshLower
