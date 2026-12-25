module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statements for Multi-Copy Bell Nonlocality from Realignment

Defines bipartite quantum states, binary POVM effects, local filters, finite binary-output
Bell inequality violations, tensor powers of states, the dual realignment criterion
`Detected`, partial transposition `pt`, and the noisy cyclic two-qutrit Horodecki family,
together with the three headline claims `Claim.filtered_nonlocality`,
`Claim.realignment_nonlocality`, and `Claim.horodecki_nonlocality`.
-/

@[expose] public noncomputable section

open Finset Matrix Filter
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker

namespace TruthMines.Results.BellRealignment

def Response {X : Type} (f : X → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- The expected value of a real Bell functional on a table of joint yes probabilities. -/
def value {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ) (P : X → Y → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, F x y * P x y

/-- Validity for product response functions implies validity for their convex hull. -/
def ClassicalBound {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ) (L : ℝ) : Prop :=
  ∀ (f : X → ℝ) (g : Y → ℝ), Response f → Response g →
    value F (fun x y => f x * g y) ≤ L

abbrev Witness (A B : Type) := (A × A) → (B × B) → ℂ

def contract {A B : Type} [Fintype B] (W : Witness A B) (v : B × B → ℂ) (i : A × A) :=
  ∑ j, W i j * v j

/-- Operator norm at most one on the vectorized matrix spaces. -/
def Contraction {A B : Type} [Fintype A] [Fintype B] (W : Witness A B) : Prop :=
  ∀ v, ∑ i, ‖contract W v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2

abbrev Bipartite (A B : Type) := Matrix (A × B) (A × B) ℂ

def State {A B : Type} [Fintype A] [Fintype B] (ρ : Bipartite A B) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def IsEffect {A : Type} [Fintype A] [DecidableEq A] (E : Matrix A A ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

def table {A B X Y : Type} [Fintype A] [Fintype B]
    (ρ : Bipartite A B) (E : X → Matrix A A ℂ) (F : Y → Matrix B B ℂ)
    (x : X) (y : Y) : ℝ := (ρ * (E x ⊗ₖ F y)).trace.re

/-- Some finite two-party binary-output Bell inequality has a strict violation. -/
def Violates {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Bipartite A B) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (E : X → Matrix A A ℂ) (F : Y → Matrix B B ℂ) (G : X → Y → ℝ) (L : ℝ),
    (∀ x, IsEffect (E x)) ∧ (∀ y, IsEffect (F y)) ∧ ClassicalBound G L ∧
      L < value G (table ρ E F)

def LocalMap {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] (U : Matrix C A ℂ) : Prop :=
  (1 - Uᴴ * U).PosSemidef

def transform {A B C D : Type} [Fintype A] [Fintype B]
    (ρ : Bipartite A B) (U : Matrix C A ℂ) (V : Matrix D B ℂ) : Bipartite C D :=
  (U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ

/-- Row and column indices collect the entries on one party each. -/
def realign {A B : Type} (ρ : Bipartite A B) (i : A × A) (j : B × B) : ℂ :=
  ρ (i.1, j.1) (i.2, j.2)

/-- Dual pairing, with conjugation absorbed into the witness. -/
def score {A B : Type} [Fintype A] [Fintype B] (ρ : Bipartite A B) (W : Witness A B) :=
  ∑ i, ∑ j, W i j * realign ρ i j

abbrev Words (A : Type) (n : ℕ) := Fin n → A

def tensor {A B : Type} (U : Matrix A B ℂ) (n : ℕ) : Matrix (Words A n) (Words B n) ℂ :=
  .of fun x y => ∏ i, U (x i) (y i)

def weave (A B : Type) (n : ℕ) : (Words A n × Words B n) ≃ Words (A × B) n :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => B)).symm

/-- The state on `n` copies, with one word index per party. -/
def copies {A B : Type} (ρ : Bipartite A B) (n : ℕ) : Bipartite (Words A n) (Words B n) :=
  (tensor ρ n).submatrix (weave A B n) (weave A B n)

/-- Computable cross-norm or realignment test in operator-norm dual form. -/
def Detected {C D : Type} [Fintype C] [Fintype D] (τ : Bipartite C D) : Prop :=
  ∃ W : Witness C D, Contraction W ∧ τ.trace.re < ‖score τ W‖

/-- Transpose in the second subsystem alone. -/
def pt {A B : Type} (ρ : Bipartite A B) : Bipartite A B :=
  .of fun i j => ρ (i.1, j.2) (j.1, i.2)

namespace Horodecki

abbrev Q := Fin 3

def same (i : Q × Q) : ℂ := if i.1 = i.2 then 1 else 0
def forward (i : Q × Q) : ℂ := if i.1 + 1 = i.2 then 1 else 0
def backward (i : Q × Q) : ℂ := forward i.swap

def core (a : ℝ) : Bipartite Q Q :=
  (2 : ℂ) • vecMulVec same (star same) + (a : ℂ) • diagonal forward +
    ((5 - a : ℝ) : ℂ) • diagonal backward

/-- The state with mixing fraction `p` of the maximally mixed two-qutrit state. -/
def noisy (a p : ℝ) : Bipartite Q Q :=
  ((p / 9 : ℝ) : ℂ) • 1 + (((1 - p) / 21 : ℝ) : ℂ) • core a

end Horodecki

/-! ## Claims -/

/-- A successful realignment test after any fixed local filters suffices,
irrespective of how small the joint success probability is. -/
def Claim.filtered_nonlocality : Prop :=
  ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Nonempty C] [Nonempty D] {ρ : Bipartite A B}, State ρ →
    ∀ (U : Matrix C A ℂ) (V : Matrix D B ℂ),
    LocalMap U → LocalMap V → 0 < (transform ρ U V).trace.re →
    Detected (transform ρ U V) →
    ∀ᶠ n : ℕ in atTop, Violates (copies ρ n)

/-- All states violating the realignment criterion are multi-copy Bell nonlocal. -/
def Claim.realignment_nonlocality : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {ρ : Bipartite A B}, State ρ → Detected ρ →
    ∀ᶠ n : ℕ in atTop, Violates (copies ρ n)

/-- Every member of the bound-entangled Horodecki interval, with a positive margin
for white noise, violates a Bell inequality on all sufficiently large powers. -/
def Claim.horodecki_nonlocality : Prop :=
  ∀ {a p : ℝ}, 3 < a → a ≤ 4 → 0 ≤ p → p ≤ 1 →
    (5 + 3 * a) * p < 3 * (a - 3) →
    State (Horodecki.noisy a p) ∧ (pt (Horodecki.noisy a p)).PosSemidef ∧
    (0 < p → (Horodecki.noisy a p).PosDef) ∧
    ∀ᶠ n : ℕ in atTop, Violates (copies (Horodecki.noisy a p) n)

end TruthMines.Results.BellRealignment
