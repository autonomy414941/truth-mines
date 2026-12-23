module

public import TruthMines.Core.Geometry.Hodge.HKR.OrdinarySignedBarHKR
public import TruthMines.Core.Geometry.Hodge.HKR.GlobalDegreeBound
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Global Hochschild–Kostant–Rosenberg via ordinary derived global sections

Use Mathlib's bounded-below right derived functor on the genuine category
of structure-sheaf modules. The input is the ordinary signed bar in
cohomological indexing, with cohomological truncation below a proved
bound. The exterior forms and their derived section functors are
independent of Hochschild homology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u

/-- Global sections of actual scheme modules, retaining their module
structure over global sections of the structure sheaf. -/
def ordinaryGlobalSections (X : Scheme.{u}) : X.Modules ⥤ ModuleCat (Γ(X, ⊤)) :=
  SheafOfModules.evaluation (R := X.ringCatSheaf) (op ⊤)

instance ordinaryGlobalSections_additive (X : Scheme.{u}) : (ordinaryGlobalSections X).Additive where
  map_add := by
    intro M N g h
    rfl

attribute [local instance] HasDerivedCategory.standard

/-- Genuine hypercohomology via the bounded-below right-derived global
section functor and homology in the specified cohomological degree. -/
def ordinaryModuleHypercohomology (X : Scheme.{u}) (n : ℤ) :
    CochainComplex.Plus X.Modules ⥤ ModuleCat (Γ(X, ⊤)) :=
  DerivedCategory.Plus.Q ⋙ (ordinaryGlobalSections X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor _ n

/-- Ordinary sheaf cohomology as derived global sections of a module
sheaf. The negative degrees are zero. -/
def ordinarySheafModuleCohomology {X : Scheme.{u}} (M : X.Modules) (q : ℤ) :
    ModuleCat (Γ(X, ⊤)) :=
  if 0 ≤ q then ((ordinaryGlobalSections X).rightDerived q.toNat).obj M else 0

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The actual signed bar, with homological degree `p` placed in
cohomological degree `-p`. -/
def ordinaryHochschildCochain : CochainComplex X.Modules ℤ :=
  (ordinarySignedBar f).extend ComplexShape.embeddingDownNat

/-- The exterior complex in the same cohomological indexing convention. -/
def ordinaryExteriorCochain : CochainComplex X.Modules ℤ :=
  (ordinarySignedExterior f).extend ComplexShape.embeddingDownNat

variable [IsAffine S] [Smooth f]

/-- A bound on the actual exterior sheaves gives a strict lower bound on
the reindexed exterior complex. -/
theorem ordinaryExteriorCochain_isStrictlyGE (d : ℕ)
    (h : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    (ordinaryExteriorCochain f).IsStrictlyGE (-(d : ℤ)) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  let p := (-i).toNat
  have hp : ComplexShape.embeddingDownNat.f p = i := by
    change -(p : ℤ) = i
    dsimp [p]
    omega
  have hdp : d < p := by
    dsimp [p]
    omega
  exact (h p hdp).of_iso
    (((ordinarySignedExterior f).extendXIso ComplexShape.embeddingDownNat hp) ≪≫
      ordinarySignedExteriorTermIso f p)

variable [hK : Fact (IsField (baseGlobalSections S))] [hχ : CharZero (baseGlobalSections S)]

/-- The actual signed HKR map in cohomological indexing. -/
def ordinarySignedHKRCochainMap :
    ordinaryHochschildCochain f ⟶ ordinaryExteriorCochain f :=
  HomologicalComplex.extendMap (ordinarySignedBarHKR f) ComplexShape.embeddingDownNat

theorem ordinarySignedHKRCochainMap_quasiIso : QuasiIso (ordinarySignedHKRCochainMap f) := by
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (ordinarySignedBarHKR_quasiIso f)

/-- The actual bar has the same lower homology bound as the exterior
complex, before making any choice of a derived resolution. -/
theorem ordinaryHochschildCochain_isGE (d : ℕ)
    (h : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    (ordinaryHochschildCochain f).IsGE (-(d : ℤ)) := by
  have : (ordinaryExteriorCochain f).IsStrictlyGE (-(d : ℤ)) :=
    ordinaryExteriorCochain_isStrictlyGE f d h
  have : QuasiIso (ordinarySignedHKRCochainMap f) := ordinarySignedHKRCochainMap_quasiIso f
  rw [CochainComplex.isGE_iff]
  intro i hi
  exact (exactAt_iff_of_quasiIsoAt (ordinarySignedHKRCochainMap f) i).mpr
    ((ordinaryExteriorCochain f).exactAt_of_isGE (-(d : ℤ)) i hi)

/-- A bounded-below cohomological truncation of the actual signed bar.
This computes the same hypercohomology only at a genuine lower bound. -/
def ordinaryHochschildTruncation (d : ℕ) : CochainComplex.Plus X.Modules :=
  ⟨(ordinaryHochschildCochain f).truncGE (-(d : ℤ)), -(d : ℤ), inferInstance⟩

omit [IsAffine S] [Smooth f] hK hχ in
/-- At a genuine lower homology bound no homology is lost by truncation. -/
theorem ordinaryHochschildTruncation_quasiIso (d : ℕ)
    (hd : (ordinaryHochschildCochain f).IsGE (-(d : ℤ))) :
    QuasiIso ((ordinaryHochschildCochain f).πTruncGE (-(d : ℤ))) := by
  rwa [CochainComplex.quasiIso_πTruncGE_iff]

variable [hqc : CompactSpace X] [hqs : QuasiSeparatedSpace X]

include hqc hqs hK hχ in

/-- Early target, not a theorem. The genuine signed bar acquires a lower
homology bound, and its hypercohomology in degree `-n` then splits into
the genuine sheaf cohomologies in degrees `p-n`. -/
def GlobalSignedHKRTarget : Prop :=
  ∃ d : ℕ, (ordinaryHochschildCochain f).IsGE (-(d : ℤ)) ∧
    (∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) ∧
    ∀ n : ℤ, Nonempty
      ((ordinaryModuleHypercohomology X (-n)).obj (ordinaryHochschildTruncation f d) ≅
        biproduct (fun p : Fin (d + 1) =>
          ordinarySheafModuleCohomology (ordinaryForms f p.val) ((p.val : ℤ) - n)))

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
