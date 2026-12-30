module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Integral combinations of Boolean polynomial phases

A point is its set of ones. The allowed monomial supports H can be arbitrary.
A phase is the sign of a binary polynomial with monomials in H. A cover
uses exact union, so no downward closure assumption on H is needed.
-/

@[expose] public section

namespace TruthMines.Results.BooleanPhaseLattice

abbrev Point (n : ℕ) := Finset (Fin n)
abbrev Table (n : ℕ) := Point n → ℤ
abbrev Family (n : ℕ) := Set (Point n)

variable {n : ℕ}

def cube (n : ℕ) : Finset (Point n) := (Finset.univ : Point n).powerset

def mono (A : Point n) : Table n := fun X => if A ⊆ X then 1 else 0

/-- Multiply by the sign of a monomial to add it over the binary field. -/
inductive Phase (H : Family n) : Table n → Prop
  | one : Phase H 1
  | flip {p : Table n} {A : Point n} :
      Phase H p → A ∈ H → Phase H (p * (1 - (2 : ℤ) • mono A))

def lattice (H : Family n) : Submodule ℤ (Table n) :=
  Submodule.span ℤ {p | Phase H p}

inductive Cover (H : Family n) : ℕ → Point n → Prop
  | empty : Cover H 0 ∅
  | step {k : ℕ} {A B : Point n} :
      Cover H k A → B ∈ H → Cover H (k + 1) (A ∪ B)

/-- Evaluate a squarefree integer polynomial on the cube. -/
def evaluate (c : Table n) : Table n := ∑ A ∈ cube n, c A • mono A

def mass (f : Table n) : ℤ := ∑ X ∈ cube n, f X

def low (n d : ℕ) : Family n := {A | A.card ≤ d}

/-- A conjunction of k checks. The test q is its 0/1 acceptance indicator,
so 1−2q is the sign of the tested polynomial. -/
inductive Branch (H : Family n) : ℕ → Table n → Prop
  | start : Branch H 0 1
  | check {k : ℕ} {f q : Table n} :
      Branch H k f → Phase H (1 - (2 : ℤ) • q) → Branch H (k + 1) (f * q)

/-- The cover weights give all and only the possible integer coefficients. -/
def Claim.diagonal : Prop :=
  ∀ n (H : Family n) (c : Table n), evaluate c ∈ lattice H ↔
    ∀ A, c A = 0 ∨ ∃ k, Cover H k A ∧ (2 : ℤ)^k ∣ c A

/-- No coordinates are lost by using the squarefree coefficient description. -/
def Claim.coordinates : Prop :=
  ∀ n, Function.Bijective (evaluate (n := n))

/-- Sharp characterization of the possible total sums, for arbitrary supports.
An uncovered input contributes the same factor two as an extra cover member. -/
def Claim.totals : Prop :=
  ∀ n (H : Family n) (j : ℕ),
    (∃ g ∈ lattice H, ¬ (2 : ℤ)^(j+1) ∣ mass g) ↔
    ∃ k A, Cover H k A ∧ k + (n - A.card) ≤ j

/-- A conclusion about total counts alone. Each summand may use a different
polynomial for each test and may carry an arbitrary integral multiplicity. -/
def Claim.cuts : Prop :=
  ∀ (n d k m j : ℕ), 1 ≤ d →
    ∀ (f : Fin m → Table n) (w : Fin m → ℤ),
    (∀ i, Branch (low n d) k (f i)) →
    ¬ (2 : ℤ)^(j+1) ∣ (∑ i, w i * mass (f i)) →
    n ≤ (k + j) * d

/-- At odd total weight the lower bound is attained on a singleton by
a single branch, even when only positive monomial tests are used. -/
def Claim.sharp : Prop :=
  ∀ (n d k : ℕ), n ≤ k*d →
    Branch (low n d) k (mono Finset.univ : Table n) ∧
    mass (mono Finset.univ : Table n) = 1

/-- A polynomial phase on g guard and m payload bits, of total binary
degree at most d+1. Its value on each guard assignment is a payload table. -/
inductive Joint (m g d : ℕ) : (Point g → Table m) → Prop
  | one : Joint m g d 1
  | flip {p : Point g → Table m} {A : Point m} {B : Point g} :
      Joint m g d p → A.card + B.card ≤ d + 1 →
      Joint m g d (fun Y => p Y * if B ⊆ Y then 1 - (2 : ℤ) • mono A else 1)

/-- Affineness on guard assignments of weight below d forces affineness
on every assignment. In particular the exceptional slice at d=g cannot
contain a nonlinear term in the payload. -/
def Claim.active : Prop :=
  ∀ (m g d : ℕ) (p : Point g → Table m), Joint m g d p →
    (∀ Y, Y.card < d → Phase (low m 1) (p Y)) →
    ∀ Y, Phase (low m 1) (p Y)

/-- Sign semantics for guarded circuits with arbitrarily guessed internal
wires. Products of signs are XORs. An accumulated guard degree j over S
counts distinct guard labels along each surviving payload path since
the last reset. Constants from cut wires may enter at any stage. -/
inductive Stage (m g d : ℕ) : Point g → ℕ → (Point g → Table m) → Prop
  | input (a : Fin m) :
      Stage m g d ∅ 0 (fun _ => 1 - (2 : ℤ) • mono {a})
  | fixed (S : Point g) (j : ℕ) (b : Point g → Bool) :
      Stage m g d S j (fun Y => if b Y then -1 else 1)
  | xor {S : Point g} {j : ℕ} {p q : Point g → Table m} :
      Stage m g d S j p → Stage m g d S j q → Stage m g d S j (p * q)
  | relax {S T : Point g} {j k : ℕ} {p : Point g → Table m} :
      Stage m g d S j p → S ⊆ T → k ≤ j → Stage m g d T k p
  | reset {S : Point g} {j : ℕ} {p : Point g → Table m} :
      Stage m g d S j p → Stage m g d ∅ 0 p
  | guard {S : Point g} {j : ℕ} {p : Point g → Table m} {a : Fin g} :
      Stage m g d S j p → a ∉ S →
      Stage m g d (insert a S) (j+1) (fun Y => if a ∈ Y then p Y else 1)
  | gate {S : Point g} {p q : Point g → Table m} :
      Stage m g d S d p → Stage m g d ∅ 0 q →
      Stage m g d ∅ 0 (fun Y X => if p Y X = -1 then q Y X else 1)

/-- The syntactic accounting forces every guessed residual wire to be
affine at low guard weight, and protected wires to be constant there. -/
def Claim.protection : Prop :=
  ∀ (m g d j : ℕ) (S : Point g) (p : Point g → Table m),
    Stage m g d S j p → ∀ Y, Y.card < d →
    Phase (low m 1) (p Y) ∧
    ((S ∩ Y).card < j → p Y = 1 ∨ p Y = -1)

/-- Every weighted representation of an odd-mass target on the active
slice by these phases has at least 2^m terms. Weights in any characteristic
zero field are allowed, even after merging different representations. -/
def Claim.guarded : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m g d t : ℕ) (U : Point g)
    (f : Table m) (p : Fin t → Point g → Table m) (w : Fin t → K),
    ¬ (2 : ℤ) ∣ mass f →
    (∀ i, Joint m g d (p i)) →
    (∀ i, Stage m g d ∅ 0 (p i)) →
    (∀ X, (f X : K) = ∑ i, w i * (p i U X : K)) →
    2^m ≤ t

/-- Even when only the total sum is requested, every linear combination
of admissible phases with integer weights is divisible by 2^m. -/
def Claim.guardedTotals : Prop :=
  ∀ (m g d t : ℕ) (p : Fin t → Point g → Table m) (w : Fin t → ℤ),
    (∀ i, Joint m g d (p i)) →
    (∀ i, Stage m g d ∅ 0 (p i)) →
    (2 : ℤ)^m ∣ ∑ i, w i * ∑ Y ∈ cube g, mass (p i Y)

end TruthMines.Results.BooleanPhaseLattice
