/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineBundleChow
public import Mathlib.Data.Fintype.Option

/-! # Finite-dimensional affine space as a tower of actual affine lines

The comparison is made inside schemes, by the universal property of
Mathlib's relative affine space. It is not a replacement by a set of points.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AffineSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable (S : Scheme.{u}) (n : Type u)

/-- In zero relative coordinates the projection is an isomorphism. -/
def affineEmptyIso [IsEmpty n] : 𝔸(n; S) ≅ S where
  hom := 𝔸(n; S) ↘ S
  inv := homOfVector (𝟙 S) isEmptyElim
  hom_inv_id := by apply hom_ext <;> simp
  inv_hom_id := homOfVector_over _ _

theorem affine_comp_appTop_apply {B C D : Scheme.{u}} (f : B ⟶ C) (g : C ⟶ D) (a : Γ(D, ⊤)) :
    (f ≫ g).appTop a = f.appTop (g.appTop a) := rfl

/-- Replacing the indexing set by an equivalent set changes no coordinate
scheme over the base. -/
def affineReindexIso {m : Type u} (e : n ≃ m) : 𝔸(m; S) ≅ 𝔸(n; S) where
  hom := reindex e S
  inv := reindex e.symm S
  hom_inv_id := by
    apply hom_ext
    · simp
    · intro j; rw [affine_comp_appTop_apply,reindex_appTop_coord,reindex_appTop_coord]; simp
  inv_hom_id := by
    apply hom_ext
    · simp
    · intro j; rw [affine_comp_appTop_apply,reindex_appTop_coord,reindex_appTop_coord]; simp

variable {S n}
def affinePeelLine : 𝔸(Option n; S) ⟶ 𝔸(PUnit.{u+1}; 𝔸(n; S)) :=
  homOfVector (reindex some S) (fun _ ↦ coord S none)

def affineJoinLine : 𝔸(PUnit.{u+1}; 𝔸(n; S)) ⟶ 𝔸(Option n; S) :=
  let q := 𝔸(PUnit.{u+1}; 𝔸(n; S)) ↘ 𝔸(n; S)
  homOfVector (q ≫ (𝔸(n; S) ↘ S)) (fun i ↦ match i with
    | none => coord 𝔸(n; S) PUnit.unit
    | some a => q.appTop (coord S a))

/-- The actual relative affine scheme in one more variable is the genuine
relative affine line over the smaller affine space. -/
def affineOptionIso (S : Scheme.{u}) (n : Type u) :
    𝔸(Option n; S) ≅ 𝔸(PUnit.{u+1}; 𝔸(n; S)) where
  hom := affinePeelLine
  inv := affineJoinLine
  hom_inv_id := by
    apply hom_ext
    · simp only [Category.assoc,affineJoinLine,homOfVector_over,Category.id_comp,affinePeelLine,homOfVector_over_assoc,reindex_over]
    · intro i; cases i with
      | none => rw [affine_comp_appTop_apply,affineJoinLine,homOfVector_appTop_coord,affinePeelLine,homOfVector_appTop_coord]; rfl
      | some i =>
        rw [affine_comp_appTop_apply,affineJoinLine,homOfVector_appTop_coord]
        change (affinePeelLine (n := n) (S := S)).appTop ((𝔸(PUnit.{u+1}; 𝔸(n; S)) ↘ 𝔸(n; S)).appTop (coord S i)) = _
        rw [← affine_comp_appTop_apply,affinePeelLine,homOfVector_over,reindex_appTop_coord]; rfl
  inv_hom_id := by
    apply hom_ext
    · apply hom_ext
      · simp only [Category.assoc,affinePeelLine,homOfVector_over_assoc, reindex_over,affineJoinLine,homOfVector_over,Category.id_comp]
      · intro i
        rw [Category.assoc,affinePeelLine,homOfVector_over,affine_comp_appTop_apply,reindex_appTop_coord,
          affineJoinLine,homOfVector_appTop_coord]
        simp
    · intro i
      cases i
      rw [affine_comp_appTop_apply,affinePeelLine,homOfVector_appTop_coord,affineJoinLine,homOfVector_appTop_coord]; rfl

@[reassoc (attr := simp)]
theorem affineOptionIso_over (S : Scheme.{u}) (n : Type u) :
    (affineOptionIso S n).hom ≫ (𝔸(PUnit.{u+1}; 𝔸(n; S)) ↘ 𝔸(n; S)) ≫ (𝔸(n; S) ↘ S) =
      𝔸(Option n; S) ↘ S := by
  rw [← Category.assoc]
  simp [affineOptionIso,affinePeelLine]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
