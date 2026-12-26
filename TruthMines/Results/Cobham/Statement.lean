module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.List.Count
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
public import TruthMines.Core.FieldTheory.LinearDisjointOver
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint

/-!
# Statement: Cobham's dichotomy for exponentially growing morphisms in algebraic bases

Specification for morphic positional series, `morphicField` linear disjointness from
curve periods, Cobham's dichotomy over curve periods and over `ℚ`, and the
spectral-radius formulation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham

open Filter Finset IntermediateField
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

namespace Morphism

/-- The nth iterate of a substitution on one letter. -/
def word {A : Type} (σ : A → List A) : ℕ → A → List A
  | 0, a => [a]
  | n + 1, a => (word σ n a).flatMap σ

def len {A : Type} (σ : A → List A) (a : A) (n : ℕ) := (word σ n a).length

/-- Some exponential lower bound on infinitely many iterates. -/
def Exponential {A : Type} (σ : A → List A) (a : A) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∃ᶠ n in atTop, r ^ n ≤ (len σ a n : ℝ)

/-- The substitution words are prefixes, with the indicated letter coding. -/
def Generates {A B : Type} (σ : A → List A) (a : A) (code : A → B) (d : ℕ → B) : Prop :=
  ∀ n i (h : i < (word σ n a).length), code (word σ n a)[i] = d i

def Reach {A : Type} (σ : A → List A) (a b : A) : Prop := ∃ n, b ∈ word σ n a

/-- Incidence matrix with a row for each letter's image. -/
def incidence {A : Type} [Fintype A] (σ : A → List A) : Matrix A A ℂ :=
  Matrix.of fun b c => ((σ b).count c : ℂ)

end Morphism

namespace Affine

def term {K : Type} [Field K] (u v : ℕ → K) (i : ℕ) : K := (∏ j ∈ range i, u j) * v i

def series {K : Type} [Field K] [Algebra K ℂ] (u v : ℕ → K) :=
  ∑' i, algebraMap K ℂ (term u v i)

end Affine

open Morphism

/-- Values of all exponentially growing morphic affine series over K. -/
def morphicValues (K : IntermediateField ℚ ℂ) : Set ℂ :=
  {z | ∃ (A B : Type) (_ : Fintype A) (σ : A → List A) (a : A)
     (code : A → B) (d : ℕ → B) (r t : B → K), Exponential σ a ∧ Generates σ a code d ∧
     (∀ b, r (code b) ≠ 0) ∧ (∀ b, ‖algebraMap K ℂ (r (code b))‖ < 1) ∧
     Affine.series (r ∘ d) (t ∘ d) = z}

/-- The field generated over K by all these values. -/
def morphicField (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  K ⊔ adjoin ℚ (morphicValues K)

end TruthMines.Cobham

namespace TruthMines.Results.Cobham

open IntermediateField
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open TruthMines.Cobham TruthMines.Cobham.Morphism

def Claim.morphicField_disjoint : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
    LinearDisjointOver K (morphicField K) PeriodComplex

def Claim.morphic_dichotomy : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {z : ℂ},
    z ∈ morphicField K → z ∈ K ∨ Transcendental PeriodComplex z

def Claim.digits : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → ℕ} {d : ℕ → ℕ} {β : ℂ}
    {K : IntermediateField ℚ ℂ}, Generates σ a code d → Exponential σ a →
    β ∈ K → 1 < ‖β‖ →
    Summable (fun i => (d i : ℂ) / β ^ i) ∧ (∑' i, (d i : ℂ) / β ^ i) ∈ morphicField K

def Claim.cobham_periods : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → ℕ} {d : ℕ → ℕ} {β : ℂ},
    Generates σ a code d → Exponential σ a → IsAlgebraic ℚ β → 1 < ‖β‖ →
    (∑' i, (d i : ℂ) / β ^ i) ∈ ℚ⟮β⟯ ∨ Transcendental PeriodComplex (∑' i, (d i : ℂ) / β ^ i)

def Claim.cobham : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → ℕ} {d : ℕ → ℕ} {β : ℂ},
    Generates σ a code d → Exponential σ a → IsAlgebraic ℚ β → 1 < ‖β‖ →
    (∑' i, (d i : ℂ) / β ^ i) ∈ ℚ⟮β⟯ ∨ Transcendental ℚ (∑' i, (d i : ℂ) / β ^ i)

def Claim.spectral : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {a : A} {β : ℂ},
    [a] <+: σ a → (∀ b, Reach σ a b) →
    1 < spectralRadius ℂ (incidence σ) → ∀ (code : A → ℕ),
    IsAlgebraic ℚ β → 1 < ‖β‖ →
    ∃ d : ℕ → ℕ, Generates σ a code d ∧ Summable (fun i => (d i : ℂ) / β ^ i) ∧
      ((∑' i, (d i : ℂ) / β ^ i) ∈ ℚ⟮β⟯ ∨
        Transcendental PeriodComplex (∑' i, (d i : ℂ) / β ^ i))

end TruthMines.Results.Cobham
