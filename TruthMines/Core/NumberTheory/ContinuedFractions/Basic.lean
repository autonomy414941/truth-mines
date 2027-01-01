module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Order.Field
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Shifted continued-fraction word matrices

Finite two-by-two products of positive integer letters, their normalized
entries and reciprocal continued-fraction limits, and the common alphabet
and complexity predicates. These are the word-matrix vocabulary used by
the existing continued-fraction and algebraic-independence arguments.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix Filter TruthMines.Core.Combinatorics.Words

abbrev Mat (A : Type) := Matrix (Fin 2) (Fin 2) A

def letter (a : ℤ) : Mat ℤ := !![a, 1; 1, 0]

def word (d : ℕ → ℤ) (i : ℕ) : ℕ → Mat ℤ
  | 0 => 1
  | k + 1 => word d i k * letter (d (i + k))

def Alphabet (d : ℕ → ℤ) (b : ℕ) : Prop := ∀ i, 1 ≤ d i ∧ d i ≤ (b : ℤ)

def liftMat : Mat ℤ →+* Mat ℚ := (Int.castRingHom ℚ).mapMatrix

@[simp] theorem liftMat_apply (M : Mat ℤ) (i j : Fin 2) :
    liftMat M i j = (M i j : ℚ) := rfl

@[simp] theorem liftMat_trace (M : Mat ℤ) :
    (liftMat M).trace = (M.trace : ℚ) :=
  (AddMonoidHom.map_trace (Int.castRingHom ℚ) M).symm

@[simp] theorem liftMat_det (M : Mat ℤ) :
    (liftMat M).det = (M.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det M).symm


def product (d : ℕ → ℤ) (i k : ℕ) := liftMat (word d i k)

def q (d : ℕ → ℤ) (i k : ℕ) := product d i k 0 0

def normalized (d : ℕ → ℤ) (i k : ℕ) := (q d i k)⁻¹ • product d i k

def center (d : ℕ → ℤ) (i k : ℕ) := normalized d i k 1 0

def value (d : ℕ → ℤ) := limUnder atTop fun k => (center d 0 k : ℝ)

/-- Two different positions have the same infinite suffix. -/
def UltimatelyPeriodic (d : ℕ → ℤ) : Prop :=
  ∃ i j : ℕ, i < j ∧ ∀ k, d (i + k) = d (j + k)

/-- No nonzero rational polynomial of degree at most two vanishes at x. -/
def Nonquadratic (x : ℝ) : Prop :=
  ∀ a b c : ℚ, (a : ℝ) + b * x + c * x ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- Linear factor complexity of the sequence of partial quotients. -/
def LinearComplexity (d : ℕ → ℤ) : Prop :=
  (Set.range d).Finite ∧ ∃ K : ℕ, ∀ n : ℕ, 0 < n → words d n ≤ K * n

end TruthMines.Core.NumberTheory.ContinuedFractions
