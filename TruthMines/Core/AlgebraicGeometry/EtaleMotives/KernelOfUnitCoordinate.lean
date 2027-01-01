/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! # Removing an invertible coordinate of a bundle quotient

On a local frame in which one coordinate of a line quotient is an
isomorphism, row elimination identifies its kernel with the free sheaf
on the remaining coordinates. We use the ordinary kernel of a
biproduct projection, not a new model of kernels. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w}
  (F : I → C) (i : I) [HasBiproduct F]
  [HasBiproduct (Subtype.restrict (fun j ↦ j ≠ i) F)] {L : C}
  (q : (⨁ F) ⟶ L) [IsIso (biproduct.ι F i ≫ q)] [HasKernel q]


/-- Kernels of two retractions onto the same marked summand are isomorphic.
The second map need only be invertible on that summand. -/
def kernelOfUnitSummand {M B L : C} (a : B ⟶ M) (p : M ⟶ B) (h : a ≫ p = 𝟙 B)
    (q : M ⟶ L) [IsIso (a ≫ q)] [HasKernel p] [HasKernel q] : kernel q ≅ kernel p := by
  let c : B ≅ L := asIso (a ≫ q)
  let b := q ≫ c.inv - p
  have h₁ : a ≫ b = 0 := by
    dsimp only [b]
    rw [Preadditive.comp_sub,←Category.assoc,h]
    simp [c]
  let n := b ≫ a
  have h₂ : n ≫ n = 0 := by
    change (b ≫ a) ≫ b ≫ a = _
    rw [Category.assoc, ← Category.assoc a,h₁,zero_comp,comp_zero]
  let e : M ≅ M := {
    hom := 𝟙 _ + n
    inv := 𝟙 _ - n
    hom_inv_id := by simp [Preadditive.add_comp,Preadditive.comp_sub,h₂]
    inv_hom_id := by simp [Preadditive.sub_comp,Preadditive.comp_add,h₂] }
  refine kernel.mapIso q p e c.symm ?_
  change q ≫ c.inv = (𝟙 _ + (b ≫ a)) ≫ p
  simp [Preadditive.add_comp,b,h]

/-- The kernel of a row with one invertible entry is the direct sum
of all the other coordinates, including the empty sum in rank one. -/
def kernelOfUnitCoordinate :
    kernel q ≅ ⨁ Subtype.restrict (fun j ↦ j ≠ i) F := by
  exact kernelOfUnitSummand (biproduct.ι F i) (biproduct.π F i) (by simp) q ≪≫
    kernelBiproductπIso F i

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
