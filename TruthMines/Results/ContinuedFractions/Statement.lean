module

public import TruthMines.Core.LinearAlgebra.Matrix.TraceTwo
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Order.Field
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Results.EFunctions.Statement

/-!
# Statement: Superlinear complexity and linear disjointness for continued fractions

Specification for superlinear factor complexity of regular continued fractions with
bounded partial quotients over `ProductField`s (including curve periods and strict
E-values), transcendence of linear-complexity and automatic continued fractions, and
linear disjointness of `fractionField ⊔ combinedField`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions

open Matrix Filter Core.Combinatorics.Words Core.NumberTheory.Transcendence

abbrev Mat (A : Type) := Matrix (Fin 2) (Fin 2) A

def letter (a : ℤ) : Mat ℤ := !![a, 1; 1, 0]

def word (d : ℕ → ℤ) (i : ℕ) : ℕ → Mat ℤ
  | 0 => 1
  | k + 1 => word d i k * letter (d (i + k))

def Alphabet (d : ℕ → ℤ) (b : ℕ) : Prop := ∀ i, 1 ≤ d i ∧ d i ≤ (b : ℤ)

def liftMat : Mat ℤ →+* Mat ℚ := (Int.castRingHom ℚ).mapMatrix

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

/-- Adjoin all regular continued fractions with bounded partial quotients
and linear factor complexity, with no restriction on the alphabet size
or the linear constant shared between different generators. -/
def fractionField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | ∃ d b, Alphabet d b ∧ LinearComplexity d ∧ z = value d}

end TruthMines.ContinuedFractions

namespace TruthMines.Results.ContinuedFractions

open Filter Core.Combinatorics.Words Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.ContinuedFractions

def Claim.complexity_growth : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → Alphabet d b → ¬ UltimatelyPeriodic d →
    IsAlgebraic K (value d : ℂ) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.curve_complexity : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ},
    Alphabet d b → ¬ UltimatelyPeriodic d →
    IsAlgebraic Curves.periodField (value d : ℂ) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.e_complexity : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ},
    Alphabet d b → ¬ UltimatelyPeriodic d →
    IsAlgebraic TruthMines.EFunctions.eExtension (value d : ℂ) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.transcendental : Prop :=
  ∀ {b : ℕ} {d : ℕ → ℤ} {K : IntermediateField qbar ℂ},
    ProductField K → Alphabet d b → ¬ UltimatelyPeriodic d →
    LinearComplexity d → Transcendental K (value d : ℂ)

def Claim.automatic : Prop :=
  ∀ {q : ℕ} {d : ℕ → ℤ},
    1 < q → (∀ i, 1 ≤ d i) → IsAutomatic q d → ¬ UltimatelyPeriodic d →
    Transcendental Curves.periodField (value d : ℂ) ∧
    Transcendental TruthMines.EFunctions.eExtension (value d : ℂ)

def Claim.disjoint : Prop :=
  ∀ {K : IntermediateField qbar ℂ}, ProductField K →
    (fractionField ⊔ combinedField).acl.LinearDisjoint K.acl

def Claim.curve_disjoint : Prop :=
  (fractionField ⊔ combinedField).acl.LinearDisjoint Curves.periodField.acl

def Claim.e_disjoint : Prop :=
  (fractionField ⊔ combinedField).acl.LinearDisjoint TruthMines.EFunctions.eExtension.acl

def Claim.algebraic_of_not_growth : Prop :=
  ∀ {K : IntermediateField qbar ℂ}, ProductField K →
    ∀ {d : ℕ → ℤ} {b : ℕ}, Alphabet d b →
    IsAlgebraic K (value d : ℂ) →
    ¬ Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop →
    (value d : ℂ) ∈ qbar

end TruthMines.Results.ContinuedFractions
