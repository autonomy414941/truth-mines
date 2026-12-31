module

public import TruthMines.Results.IwasawaSyzygyMinors.Statement
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
Integral tests over all proper quotient orders. The arithmetic claim
uses continuous cochains over a concrete ray extension of a quintic
field. The lattice claim uses the entire deleted differential with its
scalar block. No assumed Fitting or special-value comparison enters
the statements.
-/

@[expose] public section

namespace TruthMines.Results.HigherTameOrder

open scoped Padic
open IwasawaSyzygyMinors

noncomputable section

abbrev El (p r : ℕ) := Multiplicative (Fin r → ZMod p)
abbrev Order (p r : ℕ) [Fact p.Prime] := MonoidAlgebra ℤ_[p] (El p r)

variable {p r : ℕ} [Fact p.Prime]

def basis (g : El p r) : Order p r := MonoidAlgebra.single g 1

/-- A group ring element maps into the projected ideal for each
nontrivial cyclic kernel. These suffice for all nontrivial kernels. -/
def Pass (J : Ideal (Order p r)) (y : Order p r) : Prop :=
  ∀ g : El p r, g ≠ 1 → ∃ z ∈ J, ∃ w : Order p r, y = z + (basis g - 1) * w

def testSet (J : Ideal (Order p r)) := {y | Pass J y}

def testIndex (J : Ideal (Order p r)) : ℕ :=
  Nat.card (Set.image (Ideal.Quotient.mk J) (testSet J))

def direction (p r : ℕ) (i : Fin r) : El p r :=
  Multiplicative.ofAdd (fun j => if i = j then 1 else 0)

def cyclicNorm (p r : ℕ) [Fact p.Prime] (i : Fin r) : Order p r :=
  ∑ j ∈ Finset.range p, (basis (direction p r i)) ^ j

def difference (p r : ℕ) [Fact p.Prime] (i : Fin r) : Order p r :=
  basis (direction p r i) - 1

def cleared (p r : ℕ) [Fact p.Prime] (x : ℤ_[p]) : Ideal (Order p r) :=
  idealOfMinors
    (relations (cyclicNorm p r) (difference p r) (MonoidAlgebra.single 1 x))
    (r.choose 2)

def deficits (p r : ℕ) : Set (Fin r → Fin (p - 1)) :=
  {b | let s := ∑ i, (b i).val
       s ≤ p - 2 ∧ s + ((r - 1).choose 2) < (r - 1) * (p - 2) ∧
       (s = p - 2 → 3 ≤ (Finset.univ.filter (fun i => 0 < (b i).val)).card)}

/-- Exact number of integral classes passing every projected test on
the denominator-cleared auxiliary ideal. -/
def Claim.allQuotients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (r : ℕ), 3 ≤ r →
    ∀ x : ℤ_[p], x ≠ 0 → (p : ℤ_[p]) ∣ x →
    let J := cleared p r x
    testIndex J = p ^ Nat.card (deficits p r) ∧
      (∀ y, Pass J y → (p : Order p r) * y ∈ J) ∧
      ((∀ y, Pass J y → y ∈ J) ↔ 2 * p ≤ r + 2)

/-! ### Higher even K-groups via the divisible étale coefficient -/

abbrev A := AlgebraicClosure ℚ
abbrev O := integralClosure ℤ A
abbrev Gal := A ≃ₐ[ℚ] A
abbrev Quintic (a : A) := IntermediateField.adjoin ℚ ({a} : Set A)
abbrev U (a : A) := (Quintic a).fixingSubgroup
abbrev Ray (a : A) := U a →* El 3 3

variable {a : A}

def inertia (P : Ideal O) (g : Gal) : Prop :=
  ∀ x : O, ∃ y ∈ P, g x.val - x.val = y.val

def rayPrime (i : Fin 3) : ℕ := if i = 0 then 42727 else if i = 1 then 57427 else 103549

def rayRoot (i : Fin 3) : ℕ := if i = 0 then 26038 else if i = 1 then 30622 else 69313

def above (a : A) (i : Fin 3) (P : Ideal O) : Prop :=
  (rayPrime i : O) ∈ P ∧ ∃ y ∈ P, a - rayRoot i = y.val

/-- The three cyclic coordinates are unramified away from their
specified prime. Each is nontrivial by surjectivity. -/
def RayExtension (ρ : Ray a) : Prop :=
  Function.Surjective ρ ∧ IsOpen {g : U a | ρ g = 1} ∧
  ∀ (P : Ideal O), P.IsPrime → ∀ g : U a, inertia P g.val →
    ∀ i, ¬ above a i P → (Multiplicative.toAdd (ρ g)) i = 0

def cyc (g : U a) : ℚ_[3] :=
  ((cyclotomicCharacter A 3 g.val.toRingEquiv).val : ℤ_[3])

/-- Equality in the quotient of Q₃ by Z₃. -/
def eqD (u v : ℚ_[3]) : Prop := ∃ z : ℤ_[3], u - v = z

abbrev Cochain (a : A) := U a → ℚ_[3]

/-- Use continuous lifts on the open kernel, extended by arbitrary
continuous values off it. The quotient Q₃/Z₃ is discrete. -/
def finiteCocycle (ρ : Ray a) (n : ℕ) (f : Cochain a) : Prop :=
  Continuous f ∧
  (∀ g h, ρ g = 1 → ρ h = 1 → eqD (f (g*h)) (f g + cyc g ^ n * f h)) ∧
  ∀ (P : Ideal O), P.IsPrime → (3 : O) ∉ P →
    ∀ g, ρ g = 1 → inertia P g.val → eqD (f g) 0

def equivalent (ρ : Ray a) (n : ℕ) (f h : Cochain a) : Prop :=
  ∃ z : ℚ_[3], ∀ g, ρ g = 1 → eqD (f g - h g) ((cyc g ^ n - 1) * z)

abbrev Functional (a : A) := Cochain a → ℚ_[3]

/-- The Pontryagin dual of the finite arithmetic H¹, described on lifts. -/
def isFunctional (ρ : Ray a) (n : ℕ) (l : Functional a) : Prop :=
  ∀ f h, finiteCocycle ρ n f → finiteCocycle ρ n h →
    eqD (l (f+h)) (l f + l h) ∧ (equivalent ρ n f h → eqD (l f) (l h))

def inverseAction (n : ℕ) (g : U a) (f : Cochain a) : Cochain a :=
  fun h => cyc g⁻¹ ^ n * f (g * h * g⁻¹)

variable {d : ℕ}

def linearForm (s : El 3 3 → U a) (n : ℕ) (l : Fin d → Functional a)
    (v : Fin d → Order 3 3) (f : Cochain a) : ℚ_[3] :=
  ∑ i, ∑ g : El 3 3,
    (((v i).coeff g : ℤ_[3]) : ℚ_[3]) * l i (inverseAction n (s g) f)

def generates (ρ : Ray a) (s : El 3 3 → U a) (n : ℕ)
    (l : Fin d → Functional a) : Prop :=
  (∀ i, isFunctional ρ n (l i)) ∧
    ∀ b, isFunctional ρ n b → ∃ v,
      ∀ f, finiteCocycle ρ n f → eqD (b f) (linearForm s n l v f)

/-- Use all square relation matrices for a finite generating family. -/
def fitting (ρ : Ray a) (s : El 3 3 → U a) (n : ℕ)
    (l : Fin d → Functional a) : Ideal (Order 3 3) :=
  Ideal.span {x | ∃ M : Matrix (Fin d) (Fin d) (Order 3 3), M.det = x ∧
      ∀ i f, finiteCocycle ρ n f → eqD (linearForm s n l (M i) f) 0}

/-- No finiteness, comparison formula or arithmetic order equality
is a premise. The universal quantifier over choices of generators checks
invariance of the asserted index. -/
def Claim.quintic : Prop :=
  ∀ a : A, a^5 - 5*a^3 + a^2 + 3*a - 1 = 0 →
    (∃ ρ : Ray a, RayExtension ρ) ∧
    ∀ ρ : Ray a, RayExtension ρ → ∀ s : El 3 3 → U a, Function.RightInverse s ρ →
      ∀ n : ℕ, 2 ≤ n → 2 ∣ n →
        (∃ (d : ℕ) (l : Fin d → Functional a), generates ρ s n l) ∧
        ∀ (d : ℕ) (l : Fin d → Functional a), generates ρ s n l →
          let J := fitting ρ s n l
          testIndex J = 3 ∧ (∃ y, Pass J y ∧ y ∉ J ∧ (3 : Order 3 3) * y ∈ J)

end
end TruthMines.Results.HigherTameOrder
