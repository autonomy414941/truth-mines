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
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w}
  (F : I → C) (i : I) [HasBiproduct F]
  [HasBiproduct (Subtype.restrict (fun j ↦ j ≠ i) F)] {L : C}
  (q : (⨁ F) ⟶ L) [IsIso (biproduct.ι F i ≫ q)] [HasKernel q]

/-- The kernel of a row with one invertible entry is the direct sum
of all the other coordinates, including the empty sum in rank one. -/
def kernelOfUnitCoordinate :
    kernel q ≅ ⨁ Subtype.restrict (fun j ↦ j ≠ i) F := by
  let a := biproduct.ι F i
  let p := biproduct.π F i
  let c : F i ≅ L := asIso (biproduct.ι F i ≫ q)
  let b : (⨁ F) ⟶ F i := q ≫ c.inv - p
  have h₁ : a ≫ b = 0 := by
    dsimp only [b]
    rw [Preadditive.comp_sub, ← Category.assoc]
    change c.hom ≫ c.inv - biproduct.ι F i ≫ biproduct.π F i = _
    simp
  let n := b ≫ a
  have h₂ : n ≫ n = 0 := by
    change (b ≫ a) ≫ b ≫ a = _
    rw [Category.assoc, ← Category.assoc a, h₁, zero_comp, comp_zero]
  let e : (⨁ F) ≅ (⨁ F) := {
    hom := 𝟙 _ + n
    inv := 𝟙 _ - n
    hom_inv_id := by simp [Preadditive.add_comp, Preadditive.comp_sub, h₂]
    inv_hom_id := by simp [Preadditive.sub_comp, Preadditive.comp_add, h₂] }
  refine kernel.mapIso q (biproduct.π F i) e c.symm ?_ ≪≫ kernelBiproductπIso F i
  change q ≫ c.inv = (𝟙 _ + (b ≫ a)) ≫ p
  simp [Preadditive.add_comp, a, p, b]
end TruthMines.Core.Geometry.EtaleMotives.Projectivization
