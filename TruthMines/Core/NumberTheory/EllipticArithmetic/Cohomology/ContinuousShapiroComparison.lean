/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex

/-! A shared comparison for native continuous cohomology maps that
become homotopy equivalences after the existing tuple model. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G H : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  {A : Rep.{u} k G} {B : Rep.{u} k H}

set_option backward.isDefEq.respectTransparency false in
/-- Detect bijectivity of the actual native continuous cohomology
map by a shared factorization through tuple homotopy equivalences. -/
theorem continuousCohomologyMap_bijective_of_tupleHomotopy (φ : H →ₜ* G)
    (f : Rep.res φ.toMonoidHom A ⟶ B) (K : CochainComplex (ModuleCat.{u} k) ℕ)
    (e₁ : equivariantTupleComplex A G ≅ K)
    (e₂ : HomotopyEquiv K (equivariantTupleComplex B H))
    (hc : ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (ContinuousCohomology.cochainsMap φ (discreteTopHom f)) ≫
        (nativeContinuousTupleComplexIso B).hom =
      (nativeContinuousTupleComplexIso A).hom ≫ e₁.hom ≫ e₂.hom)
    (n : ℕ) : Function.Bijective (ContinuousCohomology.map φ (discreteTopHom f) n) := by
  let U := forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)
  let g := ContinuousCohomology.cochainsMap φ (discreteTopHom f)
  let h := (U.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let e0 := nativeContinuousTupleComplexIso A
  let e1 := e₁
  let e2 := e₂
  let e3 := nativeContinuousTupleComplexIso B
  let E := (homologyMapIso e0 n) ≪≫ (homologyMapIso e1 n) ≪≫ e2.toHomologyIso n
  have hh : homologyMap h n ≫ homologyMap e3.hom n = E.hom := by
    change homologyMap h n ≫ homologyMap e3.hom n =
      homologyMap e0.hom n ≫ homologyMap e1.hom n ≫ homologyMap e2.hom n
    rw [← homologyMap_comp, show h ≫ e3.hom = e0.hom ≫ e1.hom ≫ e2.hom from hc, homologyMap_comp, homologyMap_comp]
  let : IsIso (homologyMap e3.hom n) := by
    change IsIso (homologyMapIso e3 n).hom
    infer_instance
  let : IsIso (homologyMap h n ≫ homologyMap e3.hom n) := by rw [hh]; infer_instance
  let : IsIso (homologyMap h n) := IsIso.of_isIso_comp_right (homologyMap h n) (homologyMap e3.hom n)
  let iA := (((homogeneousCochains.{u,u,u} (discreteTopRep B)).sc n).mapHomologyIso U).inv
  let iC := (((homogeneousCochains.{u,u,u} (discreteTopRep A)).sc n).mapHomologyIso U).inv
  have hn : U.map (ContinuousCohomology.map φ (discreteTopHom f) n) ≫ iA = iC ≫ homologyMap h n :=
    ShortComplex.mapHomologyIso_inv_naturality (F := U)
      ((shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map g)
  let : IsIso (U.map (ContinuousCohomology.map φ (discreteTopHom f) n) ≫ iA) := by
    rw [hn]
    infer_instance
  let : IsIso (U.map (ContinuousCohomology.map φ (discreteTopHom f) n)) :=
    IsIso.of_isIso_comp_right (U.map (ContinuousCohomology.map φ (discreteTopHom f) n)) iA
  exact ConcreteCategory.bijective_of_isIso (U.map (ContinuousCohomology.map φ (discreteTopHom f) n))

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
