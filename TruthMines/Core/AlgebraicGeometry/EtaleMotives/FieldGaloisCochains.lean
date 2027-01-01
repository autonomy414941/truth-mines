module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisSheafAugmentation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SheafAcyclicResolutionAllDegrees
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Global sections of the resolution are native continuous cochains

The ordinary sections-invariants identification and the counit of the
actual discrete Galois module equivalence compare the resolution
degreewise with Mathlib's homogeneous continuous cochains. All maps are
those of the native complexes. Forgetting the topology commutes with
their homology.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep ContRepresentation
open HomologicalComplex AddCommGrpCat ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "D" => DiscreteGaloisModule K Ω
local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => fieldEtaleAbelianGaloisEquivalence K Ω
local notation "Xterminal" => terminalEtale X₀

/-- The native invariant module, viewed as an abelian group. -/
abbrev fieldGaloisInvariantAb : D ⥤ AddCommGrpCat.{u} :=
  ObjectProperty.ι _ ⋙ Rep.invariantsFunctor ℤ G ⋙ forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}

/-- Global sections of the reconstructed sheaf are the original native invariants. -/
def fieldGaloisSectionInvariantIso (M : D) :
    ((E).inverse.obj M).obj.obj (op Xterminal) ≅ (fieldGaloisInvariantAb K Ω).obj M :=
  (fieldEtaleGlobalSectionsEquiv K Ω ((E).inverse.obj M)).toAddCommGrpIso ≪≫
    (fieldGaloisInvariantAb K Ω).mapIso ((E).counitIso.app M)

theorem fieldGaloisSectionInvariantIso_natural {M N : D} (f : M ⟶ N) :
    ((E).inverse.map f).hom.app (op Xterminal) ≫ (fieldGaloisSectionInvariantIso K Ω N).hom =
      (fieldGaloisSectionInvariantIso K Ω M).hom ≫ (fieldGaloisInvariantAb K Ω).map f := by
  ext a
  apply Subtype.ext
  let v := fieldEtaleGlobalSectionsEquiv K Ω ((E).inverse.obj M) a
  have h₁ := fieldEtaleGlobalSectionsEquiv_natural K Ω ((E).inverse.map f) a
  have h₂ := congrArg (fun p : ((E).inverse ⋙ (E).functor).obj M ⟶ N ↦ p.hom.hom v.val)
    ((E).counitIso.hom.naturality f)
  change ((E).counitIso.app N).hom.hom.hom
    (fieldEtaleGlobalSectionsEquiv K Ω ((E).inverse.obj N) (((E).inverse.map f).hom.app (op Xterminal) a)).val =
      f.hom.hom (((E).counitIso.app M).hom.hom.hom v.val)
  rw [h₁]
  exact h₂

/-- Forget only the topology and scalar structure of the native ℤ-cochain complex. -/
abbrev forgetTopAb : TopModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} :=
  forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ) ⋙
    forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}

abbrev fieldGaloisNativeCochainsAb (M : D) : CochainComplex AddCommGrpCat.{u} ℕ :=
  (forgetTopAb.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (homogeneousCochains (fieldGaloisTopRep K Ω M))

abbrev fieldGaloisNativeCochainsAbMap {M N : D} (f : M ⟶ N) :
    fieldGaloisNativeCochainsAb K Ω M ⟶ fieldGaloisNativeCochainsAb K Ω N :=
  (forgetTopAb.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (cochainsMap (X := fieldGaloisTopRep K Ω M) (Y := fieldGaloisTopRep K Ω N)
      (ContinuousMonoidHom.id G) (fieldGaloisTopRepMap K Ω f))

/-- Sections of degree n of the sheaf resolution identify with the actual
degree n homogeneous cochains. -/
def fieldGaloisCochainsTermIso (M : D) (n : ℕ) :
    (AcyclicResolution.resolutionSections (T := Xterminal) (fieldGaloisSheafResolution K Ω M)).X n ≅
      (fieldGaloisNativeCochainsAb K Ω M).X n :=
  fieldGaloisSectionInvariantIso K Ω (fieldGaloisResolutionTerm K Ω M (n+1))

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of actual cochain complexes, including the native differentials. -/
def fieldGaloisCochainsIso (M : D) :
    AcyclicResolution.resolutionSections (T := Xterminal) (fieldGaloisSheafResolution K Ω M) ≅
      fieldGaloisNativeCochainsAb K Ω M :=
  HomologicalComplex.Hom.isoOfComponents (fieldGaloisCochainsTermIso K Ω M) (by
    intro i j hij
    obtain rfl : j = i+1 := by simpa using hij.symm
    change (fieldGaloisCochainsTermIso K Ω M i).hom ≫
        forgetTopAb.map ((homogeneousCochains (fieldGaloisTopRep K Ω M)).d i (i+1)) =
      ((fieldGaloisSheafResolution K Ω M).d i (i+1)).hom.app (op Xterminal) ≫
        (fieldGaloisCochainsTermIso K Ω M (i+1)).hom
    rw [fieldGaloisSheafResolution_d, homogeneousCochains.d_eq]
    exact (fieldGaloisSectionInvariantIso_natural K Ω
      (fieldGaloisResolutionD K Ω M (i+1))).symm)

/-- The cochain comparison commutes with every coefficient map. -/
theorem fieldGaloisCochainsIso_natural {M N : D} (f : M ⟶ N) :
    AcyclicResolution.resolutionSectionsMap (T := Xterminal) (fieldGaloisSheafResolution K Ω M)
      (fieldGaloisSheafResolutionMap K Ω f) ≫ (fieldGaloisCochainsIso K Ω N).hom =
      (fieldGaloisCochainsIso K Ω M).hom ≫ fieldGaloisNativeCochainsAbMap K Ω f := by
  ext n : 1
  change ((E).inverse.map (fieldGaloisResolutionMap K Ω f (n+1))).hom.app (op Xterminal) ≫
      (fieldGaloisSectionInvariantIso K Ω (fieldGaloisResolutionTerm K Ω N (n+1))).hom =
    (fieldGaloisSectionInvariantIso K Ω (fieldGaloisResolutionTerm K Ω M (n+1))).hom ≫
      (fieldGaloisInvariantAb K Ω).map (fieldGaloisResolutionMap K Ω f (n+1))
  exact fieldGaloisSectionInvariantIso_natural K Ω (fieldGaloisResolutionMap K Ω f (n+1))

/-- The genuine continuous cohomology object, viewed as an abelian group,
is the homology of its underlying abelian cochain complex. -/
def fieldGaloisNativeCohomologyIso (M : D) (n : ℕ) :
    (fieldGaloisNativeCochainsAb K Ω M).homology n ≅
      AddCommGrpCat.of (continuousCohomology n (fieldGaloisTopRep K Ω M)) :=
  ((homogeneousCochains (fieldGaloisTopRep K Ω M)).sc n).mapHomologyIso forgetTopAb

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
omit [IsSepClosure K Ω] in
theorem fieldGaloisNativeCohomologyIso_natural {M N : D} (f : M ⟶ N) (n : ℕ) :
    homologyMap (fieldGaloisNativeCochainsAbMap K Ω f) n ≫
      (fieldGaloisNativeCohomologyIso K Ω N n).hom =
      (fieldGaloisNativeCohomologyIso K Ω M n).hom ≫
        forgetTopAb.map (ContinuousCohomology.map (ContinuousMonoidHom.id G) (fieldGaloisTopRepMap K Ω f) n) := by
  let F : TopModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} := forgetTopAb
  let φ := (HomologicalComplex.shortComplexFunctor (TopModuleCat.{u} ℤ) (ComplexShape.up ℕ) n).map
    (cochainsMap (X := fieldGaloisTopRep K Ω M) (Y := fieldGaloisTopRep K Ω N)
      (ContinuousMonoidHom.id G) (fieldGaloisTopRepMap K Ω f))
  exact ShortComplex.mapHomologyIso_hom_naturality (F := F) φ

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
