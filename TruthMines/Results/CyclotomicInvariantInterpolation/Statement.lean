module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
Simultaneous integral interpolation with a possibly nonsplit
cyclotomic quotient, and the sharp two-weight obstruction over
the splitting field of a cubic over a real quadratic field.
-/

@[expose] public section

namespace TruthMines.Results.CyclotomicInvariantInterpolation

open scoped Padic
noncomputable section

section Algebra

variable {p m : ℕ} [Fact p.Prime]
    {H B : Type} [CommGroup H] [CommGroup B] [Fintype H] [Fintype B]

def bracket (p : ℕ) [Fact p.Prime] (b : B) : MonoidAlgebra ℤ_[p] B :=
  MonoidAlgebra.single b 1

/-- The kernel condition after sending the weight variable to b - 1. -/
def InColumn (ρ : H →* B) (b : B) (F : H → Polynomial ℤ_[p]) : Prop :=
  (∑ h, (F h).eval₂ (algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] B)) (bracket p b - 1) *
        bracket p (ρ h)) = 0

def Lift (ρ : H →* B) (b : B) (x t : Fin m → ℤ_[p]) : Prop :=
  ∃ F : H → Polynomial ℤ_[p], InColumn ρ b F ∧
    ∀ (h : H) (i : Fin m), (F h).eval (x i) = t i

def Interpolates (ρ : H →* B) (x t : Fin m → ℤ_[p]) : Prop :=
  ∃ g : Polynomial ℤ_[p], g.natDegree < m ∧ (∀ i, g.eval (x i) = t i) ∧
    (∏ i, x i) ∣ (Nat.card ρ.ker : ℤ_[p]) * g.eval 0

def Claim.interpolation : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], 2 < p → 0 < m →
    ∀ (H B : Type) [CommGroup H] [CommGroup B] [Fintype H] [Fintype B],
    ∀ (ρ : H →* B), Function.Surjective ρ →
    ∀ (b : B), (∀ z : B, ∃ a : ℕ, b ^ a = z) →
    ∀ (x t : Fin m → ℤ_[p]), Function.Injective x →
    (∀ i, (p : ℤ_[p]) ∣ x i ∧ (1 + x i) ^ Fintype.card B ≠ 1) →
      (Lift ρ b x t ↔ Interpolates ρ x t)

end Algebra

abbrev A := AlgebraicClosure ℚ
abbrev G := A ≃ₐ[ℚ] A
abbrev Base := IntermediateField ℚ A
abbrev Cochain (L : Base) := L.fixingSubgroup → ℤ_[3]

def fieldC (y t : A) : Base :=
  IntermediateField.adjoin ℚ ({y,t} : Set A)

def fieldL (y t : A) : Base :=
  IntermediateField.adjoin ℚ
    (({y,t} : Set A) ∪ {z | z ^ 3 - 3*z - 2*(y-1) = 0})

def Good (n : ℕ) : Prop := 2 ≤ n ∧ 2 ∣ n

def chi (g : G) : ℤ_[3] :=
  (cyclotomicCharacter A 3 g.toRingEquiv).val

variable {L : Base}

def Cocycle (n : ℕ) (c : Cochain L) : Prop :=
  Continuous c ∧ ∀ g h : L.fixingSubgroup, c (g * h) = c g + chi g.val ^ n * c h

/-- Invariance under conjugation including transport of coefficients.
The power of three permits a rational coboundary. -/
def Invariant (C : Base) (n : ℕ) (c : Cochain L) : Prop :=
  ∀ a : C.fixingSubgroup, ∃ (j : ℕ) (b : ℤ_[3]),
    ∀ g h : L.fixingSubgroup, h.val = a.val⁻¹ * g.val * a.val →
      3 ^ j * (chi a.val ^ n * c h - c g) = (chi g.val ^ n - 1) * b

def Divisible (n s : ℕ) (c : Cochain L) : Prop :=
  ∃ (d : Cochain L) (j : ℕ) (b : ℤ_[3]), Cocycle n d ∧
    ∀ g : L.fixingSubgroup, 3 ^ j * (c g - 3 ^ s * d g) = (chi g.val ^ n - 1) * b

/-- A single coefficientwise continuous integral power series.
Cocycle identities at all even weights determine the formal identity. -/
def Family (z : ℕ → Cochain L) : Prop :=
  (∀ n, Good n → Cocycle n (z n)) ∧
  ∃ c : ℕ → Cochain L, (∀ j, Continuous (c j)) ∧
    ∀ n, Good n → ∀ g : L.fixingSubgroup,
      HasSum (fun j : ℕ => c j g * (41 ^ n - 1) ^ j) (z n g)

def Sharp (C L : Base) : Prop :=
  (∀ n, Good n →
    (∃ c : Cochain L, Cocycle n c ∧ Invariant C n c ∧ ¬ Divisible n 1 c) ∧
    (∀ c : Cochain L, Cocycle n c → ∃ z, Family z ∧ z n = c)) ∧
  (∀ z : ℕ → Cochain L, Family z → ∀ n m, Good n → Good m → n ≠ m →
    Invariant C n (z n) → Invariant C m (z m) →
      Divisible n 1 (z n) ∧ Divisible m 1 (z m)) ∧
  (∃ z : ℕ → Cochain L, Family z ∧ ∀ n, Good n →
    Invariant C n (z n) ∧ Divisible n 1 (z n) ∧ ¬ Divisible n 2 (z n))

def Claim.cubic : Prop :=
  ∀ y t : A, y ^ 2 = y + 1 → t ^ 2 = 3*y →
    Sharp (fieldC y t) (fieldL y t)

end

end TruthMines.Results.CyclotomicInvariantInterpolation
