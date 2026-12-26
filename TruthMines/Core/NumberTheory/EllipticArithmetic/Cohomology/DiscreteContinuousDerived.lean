/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousCoinductionTwist
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.CategoryTheory.DerivedPlusHigherComparison

/-!
# Continuous cohomology is the right derived functor of invariants

For a compact locally compact topological group and a discrete
continuous integral representation, the genuine continuous homogeneous
cochains compute the total bounded-below right derived invariants and
all of its higher right derived functors. The compactness condition is
automatic for a profinite group. See J. S. Milne, *Class Field Theory*,
Chapter II, §4, p. 87, "The Cohomology of Profinite Groups".
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex DerivedCategory TopRep ContRepresentation
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.CategoryTheory

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false

local instance continuousRepDerivedForComparison : HasDerivedCategory (DiscreteContinuousRep G) :=
  HasDerivedCategory.standard _
local instance continuousCoeffDerivedForComparison : HasDerivedCategory (ModuleCat.{0} ℤ) :=
  HasDerivedCategory.standard _

local notation "e" => ComplexShape.embeddingUpNat

/-- The actual nonnegative resolution is embedded in the category of
bounded-below integer cochain complexes by extension by zero. -/
abbrev discreteContinuousResolutionPlus (A : DiscreteContinuousRep G) :
    CochainComplex.Plus (DiscreteContinuousRep G) :=
  ⟨(discreteContinuousResolution G A).extend e, 0, inferInstance⟩

/-- The genuine augmented resolution on integer cochain complexes. -/
def discreteContinuousResolutionPlusι (A : DiscreteContinuousRep G) :
    boundedSingleZero A ⟶ discreteContinuousResolutionPlus G A :=
  ObjectProperty.homMk ((extendSingleIso e A 0 0 (by simp)).inv ≫
    extendMap (discreteContinuousResolutionι G A) e)

instance discreteContinuousResolutionPlusι_quasiIso (A : DiscreteContinuousRep G) :
    QuasiIso (discreteContinuousResolutionPlusι G A).hom := by
  dsimp [discreteContinuousResolutionPlusι]
  letI : QuasiIso (extendMap (discreteContinuousResolutionι G A) e) := by
    rw [quasiIso_extendMap_iff]
    infer_instance
  infer_instance

/-- Every integer degree of this actual complex is derived-invariant
acyclic, including the zero objects in negative degrees. -/
theorem discreteContinuousResolutionPlusAcyclic (A : DiscreteContinuousRep G) (j : ℤ) :
    RightDerivedAcyclic (discreteContinuousInvariants G)
      ((discreteContinuousResolutionPlus G A).obj.X j) := by
  by_cases h : 0 ≤ j
  · exact rightDerivedAcyclic_of_iso (discreteContinuousInvariants G)
      ((discreteContinuousResolution G A).extendXIso e (Int.toNat_of_nonneg h)).symm
      (discreteContinuousResolutionAcyclic G A j.toNat)
  · exact rightDerivedAcyclic_of_isZero (discreteContinuousInvariants G)
      ((discreteContinuousResolution G A).isZero_extend_X e j (by
        intro i
        change (i : ℤ) ≠ j
        omega))

/-- Taking native algebraic invariants of the actual smooth homogeneous
resolution is precisely the already existing continuous cochain
complex. No alternative group cohomology construction is imposed. -/
def discreteContinuousResolutionInvariantsIso (A : DiscreteContinuousRep G) :
    ((discreteContinuousInvariants G).mapHomologicalComplex (.up ℕ)).obj
        (discreteContinuousResolution G A) ≅ nativeDiscreteCochains A.obj := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) ?_
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (nativeDiscreteCochains A.obj).d i (i+1) = _
  have h : (nativeDiscreteCochains A.obj).d i (i+1) =
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        ((TopRep.invariantsFunctor ℤ G).map (TopRep.d (discreteTopRep A.obj) (i+1))) := by
    change (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      ((homogeneousCochains (discreteTopRep A.obj)).d i (i+1)) = _
    rw [homogeneousCochains.d_eq]
  rw [h, Functor.mapHomologicalComplex_obj_d, discreteContinuousResolution_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The total bounded-below derived invariants on a single object
are represented by its actual native continuous cochains. -/
def discreteContinuousDerivedInvariantsPlusIso (A : DiscreteContinuousRep G) :
    (discreteContinuousInvariants G).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (DiscreteContinuousRep G) 0).obj A) ≅
      DerivedCategory.Plus.Q.obj
        (⟨(nativeDiscreteCochains A.obj).extend e, 0, inferInstance⟩ :
          CochainComplex.Plus (ModuleCat.{0} ℤ)) := by
  let F := discreteContinuousInvariants G
  let K := discreteContinuousResolution G A
  let x := mapExtendNatIso F K ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).mapIso (discreteContinuousResolutionInvariantsIso G A)
  exact acyclicResolutionPlusIso F (discreteContinuousResolutionPlus G A)
      (discreteContinuousResolutionPlusι G A) (discreteContinuousResolutionPlusAcyclic G A) ≪≫
    DerivedCategory.Plus.Q.mapIso (ObjectProperty.isoMk _ x)

/-- Milne, *Class Field Theory*, Ch. II §4: every higher right
derived invariants group is the genuine native continuous cohomology
group, with its topology forgotten. -/
def discreteContinuousRightDerivedIso (A : DiscreteContinuousRep G) (n : ℕ) :
    ((discreteContinuousInvariants G).rightDerived n).obj A ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology n (discreteTopRep A.obj)) := by
  let F := discreteContinuousInvariants G
  let K := (nativeDiscreteCochains A.obj).extend e
  exact (derivedPlusHigherIso F n A).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) (n : ℤ)).mapIso
      (discreteContinuousDerivedInvariantsPlusIso G A) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (n : ℤ)).app K ≪≫
    (nativeDiscreteCochains A.obj).extendHomologyIso e
      (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ)) ≪≫
    (nativeDiscreteHomologyEquiv A.obj n).symm.toModuleIso

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
