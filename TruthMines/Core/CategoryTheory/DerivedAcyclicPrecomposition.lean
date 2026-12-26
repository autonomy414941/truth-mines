/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedAcyclicResolutionComparison
public import TruthMines.Core.CategoryTheory.DerivedPlusHigherNaturality

/-! Exact precomposition commutes with higher right derived functors
if its values on injectives are acyclic for the second functor. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex DerivedCategory

namespace TruthMines.Core.CategoryTheory

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive]

set_option backward.isDefEq.respectTransparency false

/-- A left and right exact functor takes the actual degree-zero derived
object to its degree-zero image, naturally. -/
def exactRightDerivedSingleIso :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D 0 :=
  ((Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.Plus.ι (C := D))).whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedLocalization.rightDerivedExactAmbientIso F) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C 0) _ ≪≫
      F.mapDerivedCategorySingleFunctor 0 ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.Plus.singleFunctorιIso D 0).symm ≪≫
      (Functor.associator _ _ _).symm)

def higherTotalNaturalIso {B T : Type*} [Category B] [Category T]
    [Abelian B] [Abelian T] [HasDerivedCategory B] [HasDerivedCategory T]
    [EnoughInjectives B] (L : B ⥤ T) [L.Additive] (n : ℕ) :
    DerivedCategory.Plus.singleFunctor B 0 ⋙ L.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor T (n : ℤ) ≅ L.rightDerived n :=
  NatIso.ofComponents (derivedPlusHigherIso L n) (fun f => derivedPlusHigherIso_hom_naturality L f n)

/-- Exact precomposition need not send injectives to injectives.
Acyclic images suffice for the ordinary all-degree comparison. -/
def rightDerivedAcyclicExactPrecompIso (h : DerivedAcyclicImage F G) (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n :=
  (higherTotalNaturalIso (F ⋙ G) n).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (derivedCompAcyclicIso F G h) _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerRight (exactRightDerivedSingleIso F) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (higherTotalNaturalIso G n)

end TruthMines.Core.CategoryTheory
