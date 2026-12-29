module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Signed tensor slots and character tests

This is the numerical optimization in the signed tensor construction for
products of Dickson K3 surfaces. One slot permits one entry in *each*
real sector. There are n mandatory standard entries, signed occurrences of
the labels with prescribed differences c, and pairs of cancelling entries.
The characters of an elementary abelian 2-group give simultaneous signs.

We compute the minimum common degree among such presentations, the defect
of an arbitrary character test, and the necessary and sufficient condition
for all integral tests to attain the nominal degree. Geometric realization
of a slot by a correspondence is a separate question.
-/

@[expose] public section

namespace TruthMines.Results.SignedTensorDegree

open Finset

variable {ι σ H : Type*} [Fintype ι]

/-- Total absolute multiplicity. -/
def mass (c : ι → ℤ) : ℕ := ∑ i, (c i).natAbs

/-- A presentation by mandatory, positive, negative and padding entries. -/
def Fits (n : ℕ) (c : ι → ℤ) (degree : ℕ) : Prop :=
  ∃ (p q : ι → ℕ) (r : ℕ), (∀ i, (p i : ℤ) - q i = c i) ∧
    degree = n + (∑ i, (p i + q i)) + 2*r

/-- Evaluate a signed coefficient. -/
def signed (z : ℤ) (a : ZMod 2) : ℤ := if a = 0 then z else -z

/-- Absolute central weight seen at a simultaneous sign pattern. -/
def weight (c : ι → ℤ) (a : ι → ZMod 2) : ℕ :=
  (∑ i, signed (c i) (a i)).natAbs

/-- Total multiplicity of the terms counted with the wrong sign. -/
def loss (c : ι → ℤ) (a : ι → ZMod 2) : ℕ :=
  ∑ i, (-(signed (c i) (a i))).toNat

/-- Absence of a nonzero even relation among the labels. -/
def Independent [AddCommGroup H] [Module (ZMod 2) H]
    (A : H →ₗ[ZMod 2] (ι → ZMod 2)) : Prop :=
  ∀ d : ι → ZMod 2, (∑ i, d i) = 0 → (∀ h, ∑ i, d i * A h i = 0) → d = 0

/-- The cost of a tuple of sectors of compatible parity. -/
def Claim.exactDegree : Prop :=
  ∀ {ι σ : Type*} [Fintype ι] [Fintype σ] [Nonempty σ] (n : σ → ℕ) (c : σ → ι → ℤ),
    (∀ s t, (n s + mass (c s)) % 2 = (n t + mass (c t)) % 2) →
    IsLeast {k | ∀ s, Fits (n s) (c s) k}
      (univ.sup' univ_nonempty fun s => n s + mass (c s))

/-- The gap at a sign pattern equals twice the smaller loss up to reversal. -/
def Claim.defect : Prop :=
  ∀ {ι : Type*} [Fintype ι] (c : ι → ℤ) (a : ι → ZMod 2),
    weight c a + 2 * min (loss c a) (loss c (fun i => a i + 1)) = mass c

/-- All integral tests are sharp exactly under affine independence. -/
def Claim.sharp : Prop :=
  ∀ {ι H : Type*} [Fintype ι] [AddCommGroup H] [Module (ZMod 2) H]
    (A : H →ₗ[ZMod 2] (ι → ZMod 2)),
    (∀ c : ι → ℤ, ∃ h, weight c (A h) = mass c) ↔ Independent A

/-- Failure is detected by unit coefficients with an even deficit at least two. -/
def Claim.obstruction : Prop :=
  ∀ {ι H : Type*} [Fintype ι] [AddCommGroup H] [Module (ZMod 2) H]
    (A : H →ₗ[ZMod 2] (ι → ZMod 2)), ¬Independent A →
    ∃ c : ι → ℤ, (∀ i, (c i).natAbs = 1) ∧
      ∀ h, weight c (A h) + 2 ≤ Fintype.card ι

/-- For any family of tests, precise sharpness criterion at any feasible
common degree, in particular the minimum. Only one maximal sector has to realize the signs, and
zeros in its multiplicity vector impose no restrictions. -/
def Claim.attainment : Prop :=
  ∀ {ι σ H : Type*} [Fintype ι]
    (n : σ → ℕ) (c : σ → ι → ℤ) (A : σ → H → ι → ZMod 2) (k : ℕ),
    (∀ s, Fits (n s) (c s) k) →
    (IsGreatest {r | ∃ s h, n s + weight (c s) (A s h) = r} k ↔
      ∃ s h, ∃ e : ZMod 2, n s + mass (c s) = k ∧
        ∀ i, 0 ≤ signed (c s i) (A s h i + e))

end TruthMines.Results.SignedTensorDegree
