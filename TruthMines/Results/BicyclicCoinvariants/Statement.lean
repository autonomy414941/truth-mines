module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Elementary divisors in two commuting p-adic directions

Consider a square presentation over the product of cyclic groups of
orders p^a and p^b. Write x and y for the respective generators minus
one. Normalize the x coefficient to I. Assume the constant coefficient
vanishes modulo (p,y) and the residual linear pencil is invertible at
all nonzero pairs over 𝔽_p. We compute the complete elementary divisor
profile of the cokernel. No commutation of coefficients is required.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

abbrev Series (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]

abbrev Vectors (p s : ℕ) [Fact p.Prime] := Fin s → Series p

abbrev Mat (p s : ℕ) [Fact p.Prime] := Matrix (Fin s) (Fin s) (Series p)

/-- The first Iwasawa variable acting by scalar multiplication. -/
def Y (p s : ℕ) [Fact p.Prime] : Mat p s :=
  algebraMap (Series p) (Mat p s) PowerSeries.X

variable {p s : ℕ} [Fact p.Prime]

/-- Relation for the degree p^j layer in the indicated direction. -/
def omegaAt (j : ℕ) (Z : Mat p s) : Mat p s := (1 + Z) ^ (p ^ j) - 1

/-- Image on column vectors, as an additive subgroup. -/
def imageOf (Z : Mat p s) : AddSubgroup (Vectors p s) :=
  Z.mulVecLin.toAddMonoidHom.range

/-- Relations for the coefficient module, in the shorter direction. -/
def shortRelations (p s b n : ℕ) [Fact p.Prime] : AddSubgroup (Vectors p s) :=
  imageOf (omegaAt b (Y p s)) ⊔ imageOf ((p : Mat p s)^n)

/-- Columns over ℤ_p⟦y⟧ modulo p^n and (1+y)^(p^b)-1. -/
abbrev Short (p s b n : ℕ) [Fact p.Prime] := Vectors p s ⧸ shortRelations p s b n

/-- Matrix action on the coefficient module. -/
def act (b n : ℕ) : Mat p s →+* AddMonoid.End (Short p s b n) where
  toFun Z := QuotientAddGroup.map _ _ Z.mulVecLin.toAddMonoidHom (by
    have hc (A : Mat p s) (ha : Commute Z A) :
        imageOf A ≤ (imageOf A).comap Z.mulVecLin.toAddMonoidHom := by
      rintro _ ⟨v, rfl⟩
      refine ⟨Z *ᵥ v, ?_⟩
      change A *ᵥ Z *ᵥ v = Z *ᵥ A *ᵥ v
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ha.eq]
    have h₁ := hc (omegaAt b (Y p s))
      ((((Commute.one_right Z).add_right (show Commute (Y p s) Z from
        Algebra.commutes _ _).symm).pow_right _).sub_right (Commute.one_right Z))
    have h₂ := hc ((p : Mat p s)^n) ((Nat.cast_commute p Z).symm.pow_right _)
    exact sup_le (h₁.trans (AddSubgroup.comap_mono le_sup_left))
      (h₂.trans (AddSubgroup.comap_mono le_sup_right)))
  map_zero' := by
    refine AddMonoid.End.ext _ (fun v ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change QuotientAddGroup.mk' _ ((0 : Mat p s) *ᵥ x) = 0
    simp
  map_one' := by
    refine AddMonoid.End.ext _ (fun v ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change QuotientAddGroup.mk' _ ((1 : Mat p s) *ᵥ x) = _
    rw [Matrix.one_mulVec]
    rfl
  map_add' A B := by
    refine AddMonoid.End.ext _ (fun v ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change QuotientAddGroup.mk' _ ((A+B) *ᵥ x) = _
    rw [Matrix.add_mulVec, map_add]
    rfl
  map_mul' A B := by
    refine AddMonoid.End.ext _ (fun v ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change QuotientAddGroup.mk' _ ((A*B) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec]
    rfl

/-- Coefficients indexed by the longer cyclic group. -/
abbrev Columns (p s a b n : ℕ) [Fact p.Prime] :=
  ZMod (p^a) → Short p s b n

/-- The generator of the longer group acts by cyclic rotation. -/
def rotate (p s a b n : ℕ) [Fact p.Prime] : AddMonoid.End (Columns p s a b n) where
  toFun f g := f (g+1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coefficient matrices act pointwise. -/
def blocks (a b n : ℕ) : Mat p s →+* AddMonoid.End (Columns p s a b n) where
  toFun Z := {
    toFun := fun f g ↦ act b n Z (f g)
    map_zero' := funext (fun _ ↦ map_zero _)
    map_add' := fun _ _ ↦ funext (fun _ ↦ map_add _ _ _) }
  map_zero' := by
    apply AddMonoid.End.ext
    intro f
    funext g
    change act b n (0 : Mat p s) _ = 0
    rw [map_zero]
    rfl
  map_one' := by
    apply AddMonoid.End.ext
    intro f
    funext g
    change act b n (1 : Mat p s) _ = _
    rw [map_one]
    rfl
  map_add' A B := by
    apply AddMonoid.End.ext
    intro f
    funext g
    change act b n (A+B) _ = _
    rw [map_add]
    rfl
  map_mul' A B := by
    apply AddMonoid.End.ext
    intro f
    funext g
    change act b n (A*B) _ = _
    rw [map_mul]
    rfl

/-- The normalized relation x I - T - Σ Eᵢ x^(i+2), where x = σ - 1.
The coefficients can be arbitrary matrices of series in y. -/
def relation {d : ℕ} (T : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) :
    AddMonoid.End (Columns p s a b n) :=
  let x := rotate p s a b n - 1
  x - (blocks a b n T + ∑ i, blocks a b n (E i) * x^(i.val+2))

/-- Size of the presented module modulo p^n. -/
def presented {d : ℕ} (T : Mat p s) (E : Fin d → Mat p s) (a b n : ℕ) : ℕ :=
  Nat.card (Columns p s a b n ⧸ (relation T E a b n).range)

/-- The whole sequence of orders, including the assertion of finiteness.
The factors beyond the original s slots have exponents a+b-2k+1
with multiplicity s φ(p^k), for 1 ≤ k ≤ b. -/
def Claim.bicyclic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (s : ℕ) (H C : Mat p s), IsUnit (H^p - H) →
    ∀ (d : ℕ) (E : Fin d → Mat p s) (a b n : ℕ), b ≤ a →
      let T := Y p s * H + (p : Mat p s) * C
      0 < presented T E a b n ∧
      presented T E a b n =
        p ^ (s * (min n (a+b) + ∑ j ∈ range b, (p^(j+1) - p^j) *
          min n (a+b - (2*j+1)))) * presented T E 0 0 (n - (a+b))

end TruthMines.Results.BicyclicCoinvariants
