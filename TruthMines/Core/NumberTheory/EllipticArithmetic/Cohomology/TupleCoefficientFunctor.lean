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

/-- The native continuous tuple comparison intertwines the actual
coefficient map and the induced map on tuple homology. -/
theorem nativeContinuousTupleCohomologyEquiv_natural (f : A ⟶ B) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    nativeContinuousTupleCohomologyEquiv B n
      (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G)
        (discreteTopHom (f := MonoidHom.id G) f) n x) =
      homologyMap (tupleCoefficientMap f) n (nativeContinuousTupleCohomologyEquiv A n x) := by
  let g := _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G)
    (discreteTopHom (f := MonoidHom.id G) f)
  let U := forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)
  let h := (U.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let e := (nativeContinuousTupleComplexIso A).hom
  let e' := (nativeContinuousTupleComplexIso B).hom
  let iA := (((homogeneousCochains (discreteTopRep A)).sc n).mapHomologyIso U).inv
  let iB := (((homogeneousCochains (discreteTopRep B)).sc n).mapHomologyIso U).inv
  have h₁ : U.map (homologyMap g n) ≫ iB = iA ≫ homologyMap h n :=
    ShortComplex.mapHomologyIso_inv_naturality (F := U)
      ((shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map g)
  have h₂ : h ≫ e' = e ≫ tupleCoefficientMap f := by
    simp [tupleCoefficientMap,e,e',h,g,U]
  have h₃ : homologyMap h n ≫ homologyMap e' n =
      homologyMap e n ≫ homologyMap (tupleCoefficientMap f) n := by
    rw [← homologyMap_comp, ← homologyMap_comp,h₂]
  have h₄ : U.map (homologyMap g n) ≫ iB ≫ homologyMap e' n =
      iA ≫ homologyMap e n ≫ homologyMap (tupleCoefficientMap f) n := by
    have hA : (U.map (homologyMap g n) ≫ iB) ≫ homologyMap e' n =
        (iA ≫ homologyMap h n) ≫ homologyMap e' n :=
      congrArg (fun t => t ≫ homologyMap e' n) h₁
    have hB : iA ≫ (homologyMap h n ≫ homologyMap e' n) =
        iA ≫ (homologyMap e n ≫ homologyMap (tupleCoefficientMap f) n) :=
      congrArg (fun t => iA ≫ t) h₃
    exact (Category.assoc _ _ _).symm.trans (hA.trans ((Category.assoc _ _ _).trans hB))
  exact congrArg (fun q => q x) h₄

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
