/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ChowFlatPull

/-! # Composition of flat cycle inverse images

The multiplicities multiply by the local-ring length base-change theorem,
even for infinite length and nonreduced fibres. In particular the inverse
image of the whole scheme's fundamental class is the fundamental class.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module IsLocalRing TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X Y Z : Scheme.{u}}

/-- Untruncated length of a geometric fibre at a point, written in the
ambient local ring; infinite values mean the point is not component-generic. -/
def fiberMultiplicityLength (j : X ⟶ Y) (x : X) : ℕ∞ :=
  length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
    (maximalIdeal (Y.presheaf.stalk (j x))).map (j.stalkMap x).hom)

theorem fiberMultiplicityLength_comp (j : X ⟶ Y) [AlgebraicGeometry.Flat j] (g : Y ⟶ Z) (x : X) :
    fiberMultiplicityLength (j ≫ g) x = fiberMultiplicityLength g (j x) * fiberMultiplicityLength j x := by
  let A := Z.presheaf.stalk (g (j x))
  let B := Y.presheaf.stalk (j x)
  let C := X.presheaf.stalk x
  let ψ := (g.stalkMap (j x)).hom
  let φ := (j.stalkMap x).hom
  let := φ.toAlgebra
  let : IsLocalHom (algebraMap B C) := j.toLRSHom.prop x
  have : Module.Flat B C := AlgebraicGeometry.Flat.stalkMap j x
  let I : Ideal B := (maximalIdeal A).map ψ
  have hm : (maximalIdeal A).map ((j ≫ g).stalkMap x).hom = I.map (algebraMap B C) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact (Ideal.map_map ψ φ).symm
  change length C (C ⧸ (maximalIdeal A).map ((j ≫ g).stalkMap x).hom) =
    length B (B ⧸ I) * length C (C ⧸ (maximalIdeal B).map (algebraMap B C))
  rw [hm,← IsLocalRing.length_baseChange]
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).toLinearEquiv.length_eq

/-- Composition without imposing equidimensionality on either scheme or
a geometric irreducibility assumption on the fibres. -/
theorem fiberPullCycle_comp (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [AlgebraicGeometry.Flat j]
    (g : Y ⟶ Z) [LocallyOfFiniteType g] [QuasiCompact g] [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    (a : AlgebraicCycle Z ℤ) : fiberPullCycle (j ≫ g) a = fiberPullCycle j (fiberPullCycle g a) := by
  ext x
  have h (f : X ⟶ Z) [LocallyOfFiniteType f] [QuasiCompact f] :
      fiberPullCycle f a x = a (f x) * ((fiberMultiplicityLength f x).toNat : ℤ) :=
    fiberPullCycle_stalk f a x
  rw [h, fiberPullCycle_stalk j, fiberPullCycle_stalk g]
  change _ = a (g (j x)) * ((fiberMultiplicityLength g (j x)).toNat : ℤ) *
    ((fiberMultiplicityLength j x).toNat : ℤ)
  rw [fiberMultiplicityLength_comp,ENat.toNat_mul,Nat.cast_mul,Scheme.Hom.comp_apply,mul_assoc]

theorem fundamentalCycle_length (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (x : X) :
    fundamentalCycle X x = ((length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) := by
  classical
  rw [fundamentalCycle_apply]
  split_ifs with h
  · rfl
  · have ht : length (X.presheaf.stalk x) (X.presheaf.stalk x) = ⊤ :=
      Classical.byContradiction (fun hn ↦ h (generic_of_stalk_length_finite x hn))
    simp [ht]

/-- Flat pullback preserves the complete fundamental cycle with the actual
multiplicities of both schemes, whether or not they are reduced. -/
theorem fiberPullCycle_fundamental (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [AlgebraicGeometry.Flat j]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] :
    fiberPullCycle j (fundamentalCycle Y) = fundamentalCycle X := by
  ext x
  let A := Y.presheaf.stalk (j x)
  let B := X.presheaf.stalk x
  let φ := (j.stalkMap x).hom
  let := φ.toAlgebra
  let : IsLocalHom (algebraMap A B) := j.toLRSHom.prop x
  have : Module.Flat A B := AlgebraicGeometry.Flat.stalkMap j x
  have he : length B B = length A A * length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    (TensorProduct.AlgebraTensorModule.rid A B B).length_eq.symm.trans
      (IsLocalRing.length_baseChange A B A)
  rw [fiberPullCycle_stalk,fundamentalCycle_length,fundamentalCycle_length]
  have h := congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) he
  rw [ENat.toNat_mul,Nat.cast_mul] at h
  exact h.symm

end TruthMines.Core.Geometry.EtaleMotives
