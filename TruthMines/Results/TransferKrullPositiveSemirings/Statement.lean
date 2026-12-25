module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Real.Basic

/-!
# Definitions and Claims for Transfer Krull Positive Semirings

Defines `IsPositiveSemiring`, `NonzeroMonoid`, `IsDivisorHom`, `IsDivisorTheory`,
`HasDivisorTheory`, `IsKrullMonoid`, `IsTransferHom`, `IsTransferKrull`, `IsReducedMonoid`,
`IsAtomicMonoid`, and `IsHalfFactorial` matching Sections 2 and 6 of Bilakanti, Gotti, Kandasamy,
and Polo (*On the bi-Krull property in positive semirings*, `arXiv:2611.38692v1`), and declares
the three headline claims refuting Question 6.6 (`ques:mixed`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TransferKrullPositiveSemirings

universe u

/-- A positive semiring is a subsemiring of `ℝ` contained in `[0, ∞)`. -/
def IsPositiveSemiring (S : Subsemiring ℝ) : Prop :=
  ∀ x ∈ S, (0 : ℝ) ≤ x

/-- The nonzero multiplicative monoid `S^• = S \ {0}` of a subsemiring `S` of `ℝ`. -/
def NonzeroMonoid (S : Subsemiring ℝ) : Type :=
  { x : S // (x : ℝ) ≠ 0 }

namespace NonzeroMonoid

variable {S : Subsemiring ℝ}

@[ext]
theorem ext {a b : NonzeroMonoid S} (hab : (a.val : ℝ) = (b.val : ℝ)) : a = b := by
  cases a with
  | mk aval ha =>
    cases b with
    | mk bval hb =>
      congr
      exact Subtype.ext hab

instance : One (NonzeroMonoid S) where
  one := ⟨1, one_ne_zero⟩

instance : Mul (NonzeroMonoid S) where
  mul a b := ⟨a.val * b.val, mul_ne_zero a.property b.property⟩

instance : CommMonoid (NonzeroMonoid S) where
  mul_assoc a b c := ext (mul_assoc (a.val : ℝ) (b.val : ℝ) (c.val : ℝ))
  one_mul a := ext (one_mul (a.val : ℝ))
  mul_one a := ext (mul_one (a.val : ℝ))
  mul_comm a b := ext (mul_comm (a.val : ℝ) (b.val : ℝ))

instance : IsCancelMul (NonzeroMonoid S) where
  mul_left_cancel a b c hmul := by
    apply ext
    have hreal : (a.val : ℝ) * (b.val : ℝ) = (a.val : ℝ) * (c.val : ℝ) :=
      congrArg (fun z : NonzeroMonoid S => (z.val : ℝ)) hmul
    exact mul_left_cancel₀ a.property hreal
  mul_right_cancel a b c hmul := by
    apply ext
    have hreal : (b.val : ℝ) * (a.val : ℝ) = (c.val : ℝ) * (a.val : ℝ) :=
      congrArg (fun z : NonzeroMonoid S => (z.val : ℝ)) hmul
    exact mul_right_cancel₀ a.property hreal

end NonzeroMonoid

/-- A monoid homomorphism `φ : M →* Multiplicative (P →₀ ℕ)` is a divisor homomorphism if
coordinatewise inequality `φ a ≤ φ b` implies divisibility `a ∣ b` in `M`. -/
def IsDivisorHom {M P : Type*} [CommMonoid M] [IsCancelMul M]
    (φ : M →* Multiplicative (P →₀ ℕ)) : Prop :=
  ∀ a b : M, (∀ p : P, Multiplicative.toAdd (φ a) p ≤ Multiplicative.toAdd (φ b) p) → a ∣ b

/-- A divisor theory is a divisor homomorphism such that every vector in `P →₀ ℕ` is the
coordinatewise infimum of a finite nonempty family in the image. -/
def IsDivisorTheory {M P : Type*} [CommMonoid M] [IsCancelMul M]
    (φ : M →* Multiplicative (P →₀ ℕ)) : Prop :=
  IsDivisorHom φ ∧
    ∀ v : P →₀ ℕ, ∃ (s : Finset M) (hs : s.Nonempty),
      ∀ p : P, v p = s.inf' hs (fun a => Multiplicative.toAdd (φ a) p)

/-- A cancellative commutative monoid has a divisor theory if it admits a divisor theory into some
free commutative monoid `Multiplicative (P →₀ ℕ)`. -/
def HasDivisorTheory (M : Type u) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∃ (P : Type u) (φ : M →* Multiplicative (P →₀ ℕ)), IsDivisorTheory φ

/-- A cancellative commutative monoid is Krull if it admits a divisor homomorphism into a free
commutative monoid. -/
def IsKrullMonoid (M : Type u) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∃ (P : Type u) (φ : M →* Multiplicative (P →₀ ℕ)), IsDivisorHom φ

/-- A transfer homomorphism `θ : M →* N` between cancellative commutative monoids. -/
def IsTransferHom {M N : Type*} [CommMonoid M] [IsCancelMul M] [CommMonoid N] [IsCancelMul N]
    (θ : M →* N) : Prop :=
  (∀ y : N, ∃ x : M, ∃ u : Nˣ, y = θ x * (u : N)) ∧
  (∀ x : M, IsUnit (θ x) ↔ IsUnit x) ∧
  (∀ (u : M) (b c : N), θ u = b * c →
    ∃ v w : M, u = v * w ∧
      (∃ ub : Nˣ, θ v = b * (ub : N)) ∧
      (∃ uc : Nˣ, θ w = c * (uc : N)))

/-- A cancellative commutative monoid is transfer Krull if it admits a transfer homomorphism into a
cancellative commutative Krull monoid. -/
def IsTransferKrull (M : Type u) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∃ (N : Type u) (_ : CommMonoid N) (_ : IsCancelMul N),
    IsKrullMonoid N ∧ ∃ θ : M →* N, IsTransferHom θ

/-- A monoid is reduced if its only unit is `1`. -/
def IsReducedMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ u : M, IsUnit u → u = 1

/-- A cancellative commutative monoid is atomic if every nonunit is a finite product of irreducibles. -/
def IsAtomicMonoid (M : Type*) [CommMonoid M] [IsCancelMul M] : Prop :=
  ∀ x : M, ¬ IsUnit x → ∃ l : List M, (∀ a ∈ l, Irreducible a) ∧ l.prod = x

/-- A cancellative commutative monoid is half-factorial if it is atomic and all factorizations of
the same element into irreducibles have equal length. -/
def IsHalfFactorial (M : Type*) [CommMonoid M] [IsCancelMul M] : Prop :=
  IsAtomicMonoid M ∧
    ∀ (lA lB : List M),
      (∀ a ∈ lA, Irreducible a) →
      (∀ b ∈ lB, Irreducible b) →
      lA.prod = lB.prod →
      lA.length = lB.length

/-- Question 6.6 (`ques:mixed`) of Bilakanti, Gotti, Kandasamy, and Polo (`arXiv:2611.38692v1`). -/
def MixedAdditiveKrullMultiplicativeTransferKrull : Prop :=
  ∀ S : Subsemiring ℝ,
    IsPositiveSemiring S →
    IsKrullMonoid (Multiplicative S) →
    IsTransferKrull (NonzeroMonoid S) →
    (S : Set ℝ) = Set.range ((↑) : ℕ → ℝ)

/-- Existence of a positive semiring `S ≠ ℕ` whose additive monoid is free commutative (and has a
divisor theory) and whose nonzero multiplicative monoid is reduced and half-factorial. -/
def AddFreeMulHalfFactorialPositiveSemiringExists : Prop :=
  ∃ S : Subsemiring ℝ,
    IsPositiveSemiring S ∧
    (S : Set ℝ) ≠ Set.range ((↑) : ℕ → ℝ) ∧
    (∃ P : Type, Nonempty (Multiplicative S ≃* Multiplicative (P →₀ ℕ))) ∧
    HasDivisorTheory (Multiplicative S) ∧
    IsReducedMonoid (NonzeroMonoid S) ∧
    IsHalfFactorial (NonzeroMonoid S)

/-! ## Claims -/

def Claim.mixedAdditiveKrullMultiplicativeTransferKrull_disproved : Prop :=
  ¬ MixedAdditiveKrullMultiplicativeTransferKrull

def Claim.addFreeMulHalfFactorialPositiveSemiringExists : Prop :=
  AddFreeMulHalfFactorialPositiveSemiringExists

def Claim.exists_addKrull_mulTransferKrull_positiveSemiring_ne_nat : Prop :=
  ∃ S : Subsemiring ℝ,
    IsPositiveSemiring S ∧
    (S : Set ℝ) ≠ Set.range ((↑) : ℕ → ℝ) ∧
    IsKrullMonoid (Multiplicative S) ∧
    IsTransferKrull (NonzeroMonoid S)

end TruthMines.Results.TransferKrullPositiveSemirings
