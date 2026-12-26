/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Native continuous cohomology of the actual binary product
representation is the product of the two native cohomologies, through
the maps induced by its actual projections. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex Limits
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false
variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

variable (A B : Rep.{0} k G)

abbrev concreteProductRep : Rep.{0,0,0} k G := Rep.of (A.ρ.prod B.ρ)

abbrev productHomologyFunctor (n : ℕ) := nativeDiscreteCochainsFunctor (k := k) (G := G) ⋙
    homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n

def productHomologyIsLimit (n : ℕ) :
    IsLimit (((productHomologyFunctor (k := k) (G := G) n).mapBinaryBicone
      (Rep.binaryBicone A B)).toCone) := by
  let F := productHomologyFunctor (k := k) (G := G) n
  let b := Rep.binaryBicone A B
  exact (isBinaryBilimitOfTotal (F.mapBinaryBicone b) (by
    change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, IsBilimit.binary_total (Rep.binaryBiconeIsBilimit A B), F.map_id])).isLimit

def productHomologyIso (n : ℕ) :=
  let F := productHomologyFunctor (k := k) (G := G) n
  (productHomologyIsLimit A B n).conePointUniqueUpToIso
    (ModuleCat.binaryProductLimitCone (F.obj A) (F.obj B)).isLimit

/-- The canonical product comparison, through the ordinary homology
of the genuine continuous complex. -/
def nativeProductCohomologyEquiv (n : ℕ) :
    continuousCohomology n (discreteTopRep (concreteProductRep A B)) ≃+
      continuousCohomology n (discreteTopRep A) × continuousCohomology n (discreteTopRep B) :=
  (nativeDiscreteHomologyEquiv (concreteProductRep A B) n).toAddEquiv.trans
    ((productHomologyIso A B n).toLinearEquiv.toAddEquiv.trans
      ((nativeDiscreteHomologyEquiv A n).symm.toAddEquiv.prodCongr
      (nativeDiscreteHomologyEquiv B n).symm.toAddEquiv))

theorem nativeProductCohomologyEquiv_fst (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (concreteProductRep A B))) :
    (nativeProductCohomologyEquiv A B n x).1 =
      nativeDiscreteCohomologyMap (Rep.binaryBicone A B).fst n x := by
  apply (nativeDiscreteHomologyEquiv A n).injective
  rw [nativeDiscreteHomologyEquiv_natural]
  change (nativeDiscreteHomologyEquiv A n)
    ((nativeDiscreteHomologyEquiv A n).symm
      (((productHomologyIso A B n).hom (nativeDiscreteHomologyEquiv (concreteProductRep A B) n x)).1)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun f => f (nativeDiscreteHomologyEquiv (concreteProductRep A B) n x))
    (IsLimit.conePointUniqueUpToIso_hom_comp (productHomologyIsLimit A B n)
      (ModuleCat.binaryProductLimitCone _ _).isLimit ⟨WalkingPair.left⟩)

theorem nativeProductCohomologyEquiv_snd (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (concreteProductRep A B))) :
    (nativeProductCohomologyEquiv A B n x).2 =
      nativeDiscreteCohomologyMap (Rep.binaryBicone A B).snd n x := by
  apply (nativeDiscreteHomologyEquiv B n).injective
  rw [nativeDiscreteHomologyEquiv_natural]
  change (nativeDiscreteHomologyEquiv B n)
    ((nativeDiscreteHomologyEquiv B n).symm
      (((productHomologyIso A B n).hom (nativeDiscreteHomologyEquiv (concreteProductRep A B) n x)).2)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun f => f (nativeDiscreteHomologyEquiv (concreteProductRep A B) n x))
    (IsLimit.conePointUniqueUpToIso_hom_comp (productHomologyIsLimit A B n)
      (ModuleCat.binaryProductLimitCone _ _).isLimit ⟨WalkingPair.right⟩)

/-- The canonical comparison carries the native inclusion into the
first direct summand. -/
theorem nativeProductCohomologyEquiv_inl (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    nativeProductCohomologyEquiv A B n
      (nativeDiscreteCohomologyMap (Rep.binaryBicone A B).inl n x) = (x,0) := by
  apply Prod.ext
  · rw [nativeProductCohomologyEquiv_fst]
    apply (nativeDiscreteHomologyEquiv A n).injective
    rw [nativeDiscreteHomologyEquiv_natural,nativeDiscreteHomologyEquiv_natural]
    let F := productHomologyFunctor (k := k) (G := G) n
    change F.map (Rep.binaryBicone A B).fst (F.map (Rep.binaryBicone A B).inl
      (nativeDiscreteHomologyEquiv A n x)) = _
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, (Rep.binaryBicone A B).inl_fst, F.map_id]
    rfl
  · rw [nativeProductCohomologyEquiv_snd]
    apply (nativeDiscreteHomologyEquiv B n).injective
    rw [nativeDiscreteHomologyEquiv_natural,nativeDiscreteHomologyEquiv_natural]
    let F := productHomologyFunctor (k := k) (G := G) n
    change F.map (Rep.binaryBicone A B).snd (F.map (Rep.binaryBicone A B).inl
      (nativeDiscreteHomologyEquiv A n x)) = nativeDiscreteHomologyEquiv B n 0
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, (Rep.binaryBicone A B).inl_snd, F.map_zero]
    simp

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
