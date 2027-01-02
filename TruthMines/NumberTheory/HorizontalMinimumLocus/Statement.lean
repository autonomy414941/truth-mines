module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.AddChar

/-!
# Leading Fourier residues on products of cyclic p-groups

We work in the inverse limit of integral group rings on finite coordinate
projections. Character tests factor through finite projections, as in
Kriz–Nordentoft, *Horizontal p-adic L-functions*, §2.3.

The first assertion characterizes the initial residues depending only on
the set of coordinates where the character has full local order. The second
disproves the proposed removal of the exponent bound in their Remark 2.3,
even when the maximum absolute value occurs at the trivial character.
-/

@[expose] public section

noncomputable section

namespace TruthMines.NumberTheory.HorizontalMinimumLocus

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (m : ℕ → ℕ)

/-- The local orders are p^(m i + 1). -/
abbrev Horizontal := ∀ i : ℕ, ZMod (p ^ (m i + 1))

/-- Finite projection represented by setting all unused coordinates to zero. -/
def project (s : Finset ℕ) : Horizontal p m →+ Horizontal p m where
  toFun x i := if i ∈ s then x i else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases hi : i ∈ s <;> simp [hi]

abbrev GroupRing := AddMonoidAlgebra ℤ_[p] (Horizontal p m)

/-- A compatible family of measures on all finite projections. The case s = t
ensures that the group ring element is supported on the projected subgroup. -/
structure Measure where
  layer : Finset ℕ → GroupRing p m
  compat : ∀ s t, s ⊆ t →
    AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s) (layer t) = layer s

abbrev Character := AddChar (Horizontal p m) ℂ_[p]

/-- Scalar inclusion into the p-adic complex field. -/
def scalars : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])

variable {p m}

/-- Fourier evaluation on a finite group ring. -/
def evaluate (χ : Character p m) : GroupRing p m →+* ℂ_[p] :=
  AddMonoidAlgebra.liftNCRingHom (scalars p) χ.toMonoidHom (fun _ _ ↦ mul_comm _ _)

/-- A character supported on s. -/
def OnCoords (χ : Character p m) (s : Finset ℕ) : Prop :=
  ∀ x, χ (project p m s x) = χ x

/-- A character of finite conductor. -/
def FiniteChar (χ : Character p m) : Prop := ∃ s, OnCoords χ s

/-- Evaluate at any layer through which the character factors. -/
def fourier (μ : Measure p m) (χ : Character p m) (h : FiniteChar χ) : ℂ_[p] :=
  evaluate χ (μ.layer h.choose)

/-- The i-th coordinate generator. -/
def axis (p : ℕ) (m : ℕ → ℕ) (i : ℕ) : Horizontal p m := Pi.single i 1

/-- The indicator of full order at i, valued in the p-adic complex field. -/
def full (χ : Character p m) (i : ℕ) : ℂ_[p] :=
  if χ (axis p m i) ^ (p ^ m i) = 1 then 0 else 1

/-- The multilinear polynomial in these indicators, restricted to s. -/
def pattern (c : Finset ℕ → ℤ_[p]) (s : Finset ℕ) (χ : Character p m) : ℂ_[p] :=
  ∑ A ∈ s.powerset, scalars p (c A) * ∏ i ∈ A, full χ i

/-- Each normalized value is integral with the indicated reduction.
The strict norm inequality means equality in the residue field of C_p. -/
def Realizes (μ : Measure p m) (a : ℕ) (c : Finset ℕ → ℤ_[p]) : Prop :=
  ∀ s χ, OnCoords χ s →
    ‖evaluate χ (μ.layer s) / (p : ℂ_[p]) ^ a - pattern c s χ‖ < 1

/-- The inequality ∑_{i ∈ A} 1 / p^(m i) ≤ a with denominators cleared. -/
def WithinWeight (p : ℕ) (m : ℕ → ℕ) (a : ℕ) (A : Finset ℕ) : Prop :=
  ∑ i ∈ A, p ^ (A.sup m - m i) ≤ a * p ^ A.sup m

/-- Exact realization criterion for primitive-coordinate residues. -/
def Claim.realization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ → ℕ) (a : ℕ) (c : Finset ℕ → ℤ_[p]),
    (∃ μ : Measure p m, Realizes μ a c) ↔
      ∀ A, ¬ WithinWeight p m a A → ‖c A‖ < 1

/-- For every unbounded sequence of exponents, no finite menu of corrections
works for this measure. In fact every generator of a suitable nontrivial
finite cyclic subgroup fails simultaneously. -/
def Claim.unbounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ → ℕ), (∀ B, ∃ i, B < m i) →
    ∃ μ : Measure p m,
      (∃ h : FiniteChar (1 : Character p m), fourier μ 1 h = p) ∧
      (∀ χ (h : FiniteChar χ), ‖fourier μ χ h‖ ≤ ‖(p : ℂ_[p])‖) ∧
      ∀ U : Finset (Character p m), (∀ τ ∈ U, FiniteChar τ) →
        ∃ (ψ : Character p m) (k : ℕ), FiniteChar ψ ∧ ψ ≠ 1 ∧ ψ ^ (p ^ k) = 1 ∧
          ∀ n : ℕ, ¬p ∣ n → ∀ τ ∈ U, ∃ h : FiniteChar (ψ ^ n * τ),
            ‖fourier μ (ψ ^ n * τ) h‖ < ‖(p : ℂ_[p])‖

end TruthMines.NumberTheory.HorizontalMinimumLocus
