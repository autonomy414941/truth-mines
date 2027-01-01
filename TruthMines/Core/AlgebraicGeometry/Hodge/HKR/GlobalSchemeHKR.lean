module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinarySignedBarHKR
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GlobalDegreeBound
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedFiniteSplitting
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

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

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

instance ordinaryModuleHypercohomology_additive (X : Scheme.{u}) (n : ℤ) :
    (ordinaryModuleHypercohomology X n).Additive := by
  dsimp [ordinaryModuleHypercohomology, DerivedCategory.Plus.homologyFunctor]
  infer_instance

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

set_option backward.isDefEq.respectTransparency false in
omit [IsAffine S] [Smooth f] in
theorem ordinaryExteriorCochain_d (i j : ℤ) :
    (ordinaryExteriorCochain f).d i j = 0 := by
  let E := ComplexShape.embeddingDownNat
  let D := ordinarySignedExterior f
  have hd (p q : ℕ) : D.d p q = 0 := by
    change (ordinaryModuleSheafification X).map ((siteExteriorComplex f).d p q) = _
    rw [show (siteExteriorComplex f).d p q = 0 from rfl, Functor.map_zero]
  change (D.extend E).d i j = 0
  obtain hi | ⟨p, hp⟩ := (E.r i).eq_none_or_eq_some
  · exact HomologicalComplex.extend.d_none_eq_zero D _ _ hi
  obtain hj | ⟨q, hq⟩ := (E.r j).eq_none_or_eq_some
  · exact HomologicalComplex.extend.d_none_eq_zero' D _ _ hj
  rw [D.extend_d_eq E (E.f_eq_of_r_eq_some hp) (E.f_eq_of_r_eq_some hq),
    hd, zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryExteriorCochain_isZero_outside (d : ℕ)
    (h : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) (q : ℤ)
    (hq : ¬ ∃ p : Fin (d + 1), -(p.val : ℤ) = q) :
    IsZero ((ordinaryExteriorCochain f).X q) := by
  by_cases hh : 0 < q
  · apply (ordinarySignedExterior f).isZero_extend_X ComplexShape.embeddingDownNat q
    intro p
    change -(p : ℤ) ≠ q
    omega
  · let p := (-q).toNat
    have hp : -(p : ℤ) = q := by dsimp [p]; omega
    have hdp : d < p := by
      by_contra! hh'
      exact hq ⟨⟨p, by omega⟩, hp⟩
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

/-- A genuine bounded-below complex of the ordinary exterior sheaves. -/
def ordinaryExteriorPlus (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) : CochainComplex.Plus X.Modules :=
  ⟨ordinaryExteriorCochain f, -(d : ℤ), ordinaryExteriorCochain_isStrictlyGE f d hd⟩

omit hK hχ in
theorem exteriorTruncationIsIso (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    IsIso ((ordinaryExteriorCochain f).πTruncGE (-(d : ℤ))) :=
  (CochainComplex.isIso_πTruncGE_iff _ _).2 (ordinaryExteriorCochain_isStrictlyGE f d hd)

/-- The signed HKR map factored through cohomological truncation of the bar. -/
def ordinaryTruncatedHKRMap (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    ordinaryHochschildTruncation f d ⟶ ordinaryExteriorPlus f d hd := by
  let projection := (ordinaryExteriorCochain f).πTruncGE (-(d : ℤ))
  let e := @inv _ _ _ _ projection (exteriorTruncationIsIso f d hd)
  let ψ := CochainComplex.truncGEMap (ordinarySignedHKRCochainMap f) (-(d : ℤ)) ≫ e
  exact ObjectProperty.homMk ψ

/-- The factorization recovers the original signed map, before localization. -/
@[reassoc] theorem ordinaryTruncatedHKRMap_factorization (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    (ordinaryHochschildCochain f).πTruncGE (-(d : ℤ)) ≫
      (ordinaryTruncatedHKRMap f d hd).hom = ordinarySignedHKRCochainMap f := by
  have := exteriorTruncationIsIso f d hd
  change _ ≫ CochainComplex.truncGEMap (ordinarySignedHKRCochainMap f) (-(d : ℤ)) ≫
    inv ((ordinaryExteriorCochain f).πTruncGE (-(d : ℤ))) = _
  rw [← Category.assoc, CochainComplex.πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

theorem ordinaryTruncatedHKRMap_quasiIso (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    CochainComplex.Plus.quasiIso X.Modules (ordinaryTruncatedHKRMap f d hd) := by
  have := exteriorTruncationIsIso f d hd
  have := ordinarySignedHKRCochainMap_quasiIso f
  have : QuasiIso (CochainComplex.truncGEMap (ordinarySignedHKRCochainMap f) (-(d : ℤ))) :=
    (CochainComplex.quasiIso_truncGEMap_iff _ _).2 (fun i _ => inferInstance)
  change QuasiIso (CochainComplex.truncGEMap (ordinarySignedHKRCochainMap f) (-(d : ℤ)) ≫
    inv ((ordinaryExteriorCochain f).πTruncGE (-(d : ℤ))))
  infer_instance

/-- The actual signed map induces the derived comparison, not just an abstract
isomorphism between objects with isomorphic homology. -/
def ordinaryHochschildDerivedIsoExterior (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    DerivedCategory.Plus.Q.obj (ordinaryHochschildTruncation f d) ≅
      DerivedCategory.Plus.Q.obj (ordinaryExteriorPlus f d hd) := by
  haveI : IsIso (DerivedCategory.Plus.Q.map (ordinaryTruncatedHKRMap f d hd)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso X.Modules) _
      (ordinaryTruncatedHKRMap_quasiIso f d hd)
  exact asIso (DerivedCategory.Plus.Q.map (ordinaryTruncatedHKRMap f d hd))

private def negFinEmbedding (d : ℕ) : Fin (d + 1) ↪ ℤ where
  toFun p := -(p.val : ℤ)
  inj' := by
    intro p r hp
    apply Fin.ext
    change -(p.val : ℤ) = -(r.val : ℤ) at hp
    omega

private def ordinaryExteriorSingle (d : ℕ) (p : Fin (d + 1)) :
    CochainComplex.Plus X.Modules :=
  singlePlus (ordinaryForms f p.val) (negFinEmbedding d p)

/-- A finite, zero-differential exterior complex splits into the actual
single sheaf complexes under every additive functor. This also applies
to the unbounded derived localization before taking any cohomology. -/
@[no_expose] def mapOrdinaryExteriorSplit {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]
    (F : CochainComplex.Plus X.Modules ⥤ A) [F.Additive] (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    F.obj (ordinaryExteriorPlus f d hd) ≅ biproduct (fun p : Fin (d + 1) =>
      F.obj (singlePlus (ordinaryForms f p.val) (-(p.val : ℤ)))) := by
  let E := ordinaryExteriorPlus f d hd
  let idx := negFinEmbedding d
  let e₀ := mapFiniteZeroDifferentialSplit F E (ordinaryExteriorCochain_d f) idx
    (ordinaryExteriorCochain_isZero_outside f d hd)
  let e₁ (p : Fin (d + 1)) :
      singlePlus (E.obj.X (idx p)) (idx p) ≅ ordinaryExteriorSingle f d p :=
    ObjectProperty.isoMk _ ((CochainComplex.singleFunctor X.Modules (idx p)).mapIso
      (((ordinarySignedExterior f).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f p.val = idx p from rfl)) ≪≫
        ordinarySignedExteriorTermIso f p.val))
  exact e₀ ≪≫ biproduct.mapIso (fun p => F.mapIso (e₁ p))

/-- In the theorem's degree conventions a single term in degree `-p`
contributes ordinary sheaf cohomology in degree `p-n`. -/
private def ordinaryExteriorSingleCohomIso (d : ℕ) (p : Fin (d + 1)) (n : ℤ) :
    (ordinaryModuleHypercohomology X (-n)).obj (ordinaryExteriorSingle f d p) ≅
      ordinarySheafModuleCohomology (ordinaryForms f p.val) ((p.val : ℤ) - n) := by
  let M := ordinaryForms f p.val
  let G := (ordinaryGlobalSections X).rightDerivedFunctorPlus
  let Hp := DerivedCategory.Plus.homologyFunctor (ModuleCat (Γ(X, ⊤))) (-n)
  let H := DerivedCategory.homologyFunctor (ModuleCat (Γ(X, ⊤))) 0
  let Z := (DerivedCategory.Plus.singleFunctor X.Modules 0).obj M
  have e :
      ((DerivedCategory.Plus.singleFunctor X.Modules (-(p.val : ℤ))).obj M) ≅
        (shiftFunctor (DerivedCategory.Plus X.Modules) (p.val : ℤ)).obj Z :=
    ((DerivedCategory.Plus.singleFunctors X.Modules).shiftIso
       (p.val : ℤ) (-(p.val : ℤ)) 0 (by omega)).symm.app M
  have ep := (G.commShiftIso (p.val : ℤ)).app Z
  let U : DerivedCategory.Plus (ModuleCat (Γ(X, ⊤))) ⥤
      DerivedCategory (ModuleCat (Γ(X, ⊤))) := DerivedCategory.Plus.ι
  have eh := (U.commShiftIso (p.val : ℤ)).app (G.obj Z)
  have eH := (H.shiftIso (p.val : ℤ) (-n) ((p.val : ℤ) - n) (by omega)).app
    (U.obj (G.obj Z))
  exact Hp.mapIso (G.mapIso e ≪≫ ep) ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat (Γ(X, ⊤))) (-n)).mapIso eh ≪≫
    eH ≪≫ rightDerivedPlusSingleIso (ordinaryGlobalSections X) M ((p.val : ℤ) - n)

set_option backward.isDefEq.respectTransparency false in
/-- Actual global HKR, in every integral homological degree, for any
uniform bound on the exterior degree. -/
@[no_expose]
def ordinaryGlobalSignedHKRIso (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) (n : ℤ) :
    (ordinaryModuleHypercohomology X (-n)).obj (ordinaryHochschildTruncation f d) ≅
      biproduct (fun p : Fin (d + 1) =>
        ordinarySheafModuleCohomology (ordinaryForms f p.val) ((p.val : ℤ) - n)) := by
  let H := ordinaryModuleHypercohomology X (-n)
  let T := (ordinaryGlobalSections X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor _ (-n)
  exact T.mapIso (ordinaryHochschildDerivedIsoExterior f d hd) ≪≫
    mapOrdinaryExteriorSplit f H d hd ≪≫ biproduct.mapIso (fun p => ordinaryExteriorSingleCohomIso f d p n)

/-- The canonical projection from the untruncated signed bar is invertible in
the ordinary derived category at every genuine exterior bound. -/
def ordinaryBarProjectionIso (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    DerivedCategory.Q.obj (ordinaryHochschildCochain f) ≅
      DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (ordinaryHochschildTruncation f d)) := by
  let π := (ordinaryHochschildCochain f).πTruncGE (-(d : ℤ))
  have hπ : IsIso (DerivedCategory.Q.map π) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules π).2 (ordinaryHochschildTruncation_quasiIso f d
      (ordinaryHochschildCochain_isGE f d hd))
  let e := @asIso _ _ _ _ (DerivedCategory.Q.map π) hπ
  exact e

/-- Change the exterior bound without changing the bounded-below derived
Hochschild object. The map comes from the two canonical bar projections. -/
def ordinaryBarChangeBoundIso (d e : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p))
    (he : ∀ p : ℕ, e < p → IsZero (ordinaryForms f p)) :
    DerivedCategory.Plus.Q.obj (ordinaryHochschildTruncation f d) ≅
      DerivedCategory.Plus.Q.obj (ordinaryHochschildTruncation f e) :=
  DerivedCategory.Plus.ι.preimageIso
    ((ordinaryBarProjectionIso f d hd).symm ≪≫ ordinaryBarProjectionIso f e he)

/-- The untruncated bar projections characterize the comparison of bounds. -/
@[reassoc] theorem ordinaryBarChangeBoundIso_projection (d e : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p))
    (he : ∀ p : ℕ, e < p → IsZero (ordinaryForms f p)) :
    (ordinaryBarProjectionIso f d hd).hom ≫
        DerivedCategory.Plus.ι.map (ordinaryBarChangeBoundIso f d e hd he).hom =
      (ordinaryBarProjectionIso f e he).hom := by
  simp only [ordinaryBarChangeBoundIso, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

variable [hqc : CompactSpace X]

/-- Fix a finite exterior bound guaranteed by smoothness and quasi-compactness. -/
def exteriorBound : ℕ := Classical.choose (ordinaryForms_exists_bound f)

omit hK hχ in
theorem exteriorBound_spec :
    ∀ p : ℕ, exteriorBound f < p → IsZero (ordinaryForms f p) :=
  Classical.choose_spec (ordinaryForms_exists_bound f)

/-- Hochschild homology as actual hypercohomology of the signed bar. The
chosen valid truncation makes it an object of the bounded-below domain
of derived global sections. No Hodge cohomology group enters the definition. -/
def ordinaryGlobalHochschild (n : ℤ) : ModuleCat (Γ(X, ⊤)) :=
  (ordinaryModuleHypercohomology X (-n)).obj (ordinaryHochschildTruncation f (exteriorBound f))

/-- The additive global HKR decomposition of a smooth quasi-compact scheme
over a characteristic-zero field, using *any* bound on the exterior degree.
The source is independent of this bound and all degrees are integral. -/
def globalSignedHKR (n : ℤ) (d : ℕ)
    (hd : ∀ p : ℕ, d < p → IsZero (ordinaryForms f p)) :
    ordinaryGlobalHochschild f n ≅ biproduct (fun p : Fin (d + 1) =>
      ordinarySheafModuleCohomology (ordinaryForms f p.val) ((p.val : ℤ) - n)) :=
  ((ordinaryGlobalSections X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ (-n)).mapIso
    (ordinaryBarChangeBoundIso f (exteriorBound f) d (exteriorBound_spec f) hd) ≪≫
    ordinaryGlobalSignedHKRIso f d hd n

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
