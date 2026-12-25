/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! The coefficient functor on the native discrete homogeneous tuples,
transported from the actual continuous cochain functor. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar
universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable {A B C : Rep.{u} k G}

/-- The actual coefficient map of the continuous complex, transported
along the existing equivariant tuple comparison. -/
def tupleCoefficientMap (f : A ⟶ B) :
    equivariantTupleComplex A G ⟶ equivariantTupleComplex B G :=
  (nativeContinuousTupleComplexIso A).inv ≫
    ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map
      (_root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G)
        (discreteTopHom (f := MonoidHom.id G) f)) ≫
    (nativeContinuousTupleComplexIso B).hom

set_option backward.isDefEq.respectTransparency false in
theorem tupleCoefficientMap_eval (f : A ⟶ B) (n : ℕ)
    (c : equivariantTupleSubmodule A G n) (x : Fin (n+1) → G) :
    (((tupleCoefficientMap f).f n c : equivariantTupleSubmodule B G n).val x) =
      f.hom (c.val x) := by
  let a := (nativeContinuousTupleEquiv A n).symm c
  have hc := (nativeContinuousTupleEquiv A n).apply_symm_apply c
  have h := congrArg (fun t : equivariantTupleSubmodule A G n => t.val x) hc
  change resolutionEval (discreteTopRep A) (n+1) a.val x = c.val x at h
  change resolutionEval (discreteTopRep B) (n+1)
    ((resolutionMap (ContinuousMonoidHom.id G)
      (discreteTopHom (f := MonoidHom.id G) f) (n+1)).hom a.val) x = _
  rw [resolutionEval_map]
  exact congrArg f.hom h

set_option backward.isDefEq.respectTransparency false in
/-- The equivariant tuple comparison is natural in the coefficient
representation, in arbitrary matching universes. -/
def tupleCoefficientFunctor :
    Rep.{u} k G ⥤ CochainComplex (ModuleCat.{u} k) ℕ where
  obj A := equivariantTupleComplex A G
  map := tupleCoefficientMap
  map_id A := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext x
    exact tupleCoefficientMap_eval (𝟙 A) n c x
  map_comp f g := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext x
    change (((tupleCoefficientMap (f ≫ g)).f n c : equivariantTupleSubmodule _ G n).val x) =
      (((tupleCoefficientMap g).f n ((tupleCoefficientMap f).f n c) :
        equivariantTupleSubmodule _ G n).val x)
    rw [tupleCoefficientMap_eval, tupleCoefficientMap_eval, tupleCoefficientMap_eval]
    rfl

set_option backward.isDefEq.respectTransparency false in
instance tupleCoefficientFunctor_additive : (tupleCoefficientFunctor (k := k) (G := G)).Additive where
  map_add := by
    intro A B f g
    ext n : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext x
    change (((tupleCoefficientMap (f+g)).f n c : equivariantTupleSubmodule _ G n).val x) =
      (((tupleCoefficientMap f).f n c : equivariantTupleSubmodule _ G n).val x) +
      (((tupleCoefficientMap g).f n c : equivariantTupleSubmodule _ G n).val x)
    rw [tupleCoefficientMap_eval, tupleCoefficientMap_eval, tupleCoefficientMap_eval]
    rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
