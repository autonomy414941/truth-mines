module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicConstantComparison
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicBoundedFraction
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Localization of the integral adic coefficient sheaf

The rational coefficient sheaf is the sheaf colimit of integral coefficients
under multiplication by l. The underlying presheaf colimit consists of
continuous rational sections with a bounded denominator, and the actual
rational coefficient sheaf is its sheafification.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TopologicalSpace

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (l : ℕ) [Fact l.Prime] (X : Scheme.{u})

/-- The sequential diagram of actual integral coefficient sheaves with
multiplication by l on each successor arrow. -/
def integralLocalizationDiagram : ℕ ⥤ proAb X where
  obj _ := adicCoeff ℤ_[l] X
  map {m n} _ := coefficientScalar ℤ_[l] X ((l : ℤ_[l]) ^ (n-m))
  map_id m := by simp [coefficientScalar_one]
  map_comp {i j k} f g := by
    have hij := leOfHom f
    have hjk := leOfHom g
    change coefficientScalar ℤ_[l] X ((l : ℤ_[l]) ^ (k-i)) =
      coefficientScalar ℤ_[l] X ((l : ℤ_[l]) ^ (j-i)) ≫
        coefficientScalar ℤ_[l] X ((l : ℤ_[l]) ^ (k-j))
    rw [← coefficientScalar_mul, ← pow_add]
    have e : k-i = (k-j)+(j-i) := by omega
    rw [e]

/-- Continuous rational sections admitting a single integral numerator on
the given object, with precomposition on all actual scheme morphisms. -/
def boundedFractionPresheaf : X.ProEtᵒᵖ ⥤ Ab.{u+1} where
  obj U := AddCommGrpCat.of (ULift.{u+1} (boundedFractionSections l U.unop.left))
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (boundedFractionComp l U.unop.left f.unop.left.base.hom a.down)
      map_zero' := by
        apply ULift.ext
        exact map_zero _
      map_add' a b := by
        apply ULift.ext
        exact map_add _ a.down b.down }
  map_id U := by ext a; rfl
  map_comp f g := by ext a; rfl

/-- The inclusions of each integral copy provide a presheaf cocone. -/
def boundedLocalizationCocone :
    Cocone (integralLocalizationDiagram l X ⋙ sheafToPresheaf _ _) where
  pt := boundedFractionPresheaf l X
  ι :=
    { app n :=
        { app U := AddCommGrpCat.ofHom
            { toFun := fun a => ULift.up (boundedFractionMap l U.unop.left n a.down)
              map_zero' := by
                apply ULift.ext
                exact map_zero _
              map_add' a b := by
                apply ULift.ext
                exact map_add _ a.down b.down }
          naturality U V f := by ext a; rfl }
      naturality {m n} f := by
        ext U a
        change ULift.up (boundedFractionMap l U.unop.left n
            (integralSectionScale l U.unop.left (n-m) a.down)) =
          ULift.up (boundedFractionMap l U.unop.left m a.down)
        have h : m+(n-m) = n := Nat.add_sub_of_le (leOfHom f)
        have e := boundedFractionMap_scale l U.unop.left m (n-m) a.down
        rw [h] at e
        exact congrArg ULift.up e }

section Pointwise

variable (U : X.ProEtᵒᵖ)

abbrev integralLocalizationAt : ℕ ⥤ Ab.{u+1} :=
  (integralLocalizationDiagram l X ⋙ sheafToPresheaf _ _) ⋙
    (evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U

abbrev boundedLocalizationCoconeAt : Cocone (integralLocalizationAt l X U) :=
  ((evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U).mapCocone (boundedLocalizationCocone l X)

variable (s : Cocone (integralLocalizationAt l X U))

def integralLocalizationMaps (n : ℕ) : C(U.unop.left, ℤ_[l]) →+ s.pt :=
  let q : AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, ℤ_[l])) ⟶ s.pt := s.ι.app n
  { toFun := fun f => q.hom (ULift.up f)
    map_zero' := map_zero q.hom
    map_add' f g := map_add q.hom (ULift.up f) (ULift.up g) }

theorem integralLocalizationMaps_compat (m n : ℕ) (hmn : m ≤ n)
    (f : C(U.unop.left, ℤ_[l])) :
    integralLocalizationMaps l X U s n (integralSectionScale l U.unop.left (n-m) f) =
      integralLocalizationMaps l X U s m f := by
  have e := congrArg
    (fun k : (integralLocalizationAt l X U).obj m ⟶ s.pt => k (ULift.up f))
    (s.w (homOfLE hmn))
  exact e

def boundedLocalizationDesc :
    (boundedLocalizationCoconeAt l X U).pt ⟶ s.pt :=
  AddCommGrpCat.ofHom
    { toFun := fun z => boundedFractionDesc l U.unop.left (integralLocalizationMaps l X U s)
        (integralLocalizationMaps_compat l X U s) z.down
      map_zero' := map_zero _
      map_add' a b := map_add _ a.down b.down }

/-- The pointwise universal property is the actual bounded fraction extension. -/
def boundedLocalizationIsColimitAt : IsColimit (boundedLocalizationCoconeAt l X U) where
  desc := boundedLocalizationDesc l X U
  fac s n := by
    ext f
    exact boundedFractionDesc_map l U.unop.left (integralLocalizationMaps l X U s)
      (integralLocalizationMaps_compat l X U s) n f.down
  uniq s m w := by
    ext z
    change ULift.{u+1} (boundedFractionSections l U.unop.left) at z
    obtain ⟨n, f, hf⟩ := z.down.property
    have hz : ULift.up (boundedFractionMap l U.unop.left n f) = z :=
      ULift.ext (Subtype.ext hf)
    rw [← hz]
    have e := congrArg
      (fun k : (integralLocalizationAt l X U).obj n ⟶ s.pt => k (ULift.up f))
      (w n)
    change m (ULift.up (boundedFractionMap l U.unop.left n f)) =
      (s.ι.app n) (ULift.up f) at e
    rw [e]
    exact (boundedFractionDesc_map l U.unop.left (integralLocalizationMaps l X U s)
      (integralLocalizationMaps_compat l X U s) n f).symm

end Pointwise

/-- The actual presheaf colimit is the bounded-denominator presheaf. -/
def boundedLocalizationIsColimit : IsColimit (boundedLocalizationCocone l X) :=
  evaluationJointlyReflectsColimits _ (boundedLocalizationIsColimitAt l X)

/-- Inclusion into the actual rational continuous coefficient presheaf. -/
def boundedFractionInclusion :
    boundedFractionPresheaf l X ⟶ (adicCoeff ℚ_[l] X).obj where
  app U := AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up a.down.val
      map_zero' := by rfl
      map_add' a b := by rfl }
  naturality U V f := by ext a; rfl

instance : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X)
    (boundedFractionInclusion l X) :=
  Presheaf.isLocallyInjective_of_injective _ _ (fun _ _a _b h =>
    ULift.ext (Subtype.ext (congrArg ULift.down h)))

instance : Presheaf.IsLocallySurjective (Scheme.ProEt.topology X)
    (boundedFractionInclusion l X) where
  imageSieve_mem {U} s := by
    change ULift.{u+1} C(U.left, ℚ_[l]) at s
    let V : ℕ → U.left.Opens := fractionOpen l U.left s.down
    refine (Scheme.ProEt.topology X).superset_covering ?_
      (proEtOpenCover_mem U V (fractionOpen_cover l U.left s.down))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨n⟩
    refine ⟨ULift.up ⟨s.down.comp (V n).ι.base.hom, ?_⟩, rfl⟩
    exact ⟨n, fractionNumerator l U.left s.down n,
      rationalFraction_numerator l U.left s.down n⟩

/-- Sheafifying the bounded-denominator presheaf yields rational coefficients. -/
def boundedFractionSheafIso :
    (presheafToSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj
      (boundedFractionPresheaf l X) ≅ adicCoeff ℚ_[l] X :=
  proEtSheafifyIso (boundedFractionInclusion l X)

theorem boundedFractionSheafIso_unit :
    toSheafify (Scheme.ProEt.topology X) (boundedFractionPresheaf l X) ≫
      (boundedFractionSheafIso l X).hom.hom = boundedFractionInclusion l X :=
  proEtSheafifyIso_unit (boundedFractionInclusion l X)

/-- The rational coefficient sheaf equipped with the localization cocone. -/
def rationalLocalizationCocone : Cocone (integralLocalizationDiagram l X) where
  pt := adicCoeff ℚ_[l] X
  ι := (Sheaf.sheafifyCocone (boundedLocalizationCocone l X)).ι ≫
    (Functor.const ℕ).map (boundedFractionSheafIso l X).hom

/-- The n-th localization map is postcomposition with the native
integer-field inclusion followed by multiplication by l^(-n). -/
theorem rationalLocalizationCocone_ι (n : ℕ) :
    (rationalLocalizationCocone l X).ι.app n =
      coefficientChange (algebraMap ℤ_[l] ℚ_[l]) (continuousPadicAlgebraMap l) X ≫
      coefficientScalar ℚ_[l] X (((l : ℚ_[l]) ^ n)⁻¹) := by
  apply Sheaf.hom_ext
  change ((Sheaf.sheafifyCocone (boundedLocalizationCocone l X)).ι.app n).hom ≫
      (boundedFractionSheafIso l X).hom.hom = _
  rw [Sheaf.sheafifyCocone_ι_app_val, Category.assoc]
  change (boundedLocalizationCocone l X).ι.app n ≫
      toSheafify (Scheme.ProEt.topology X) (boundedFractionPresheaf l X) ≫
      (boundedFractionSheafIso l X).hom.hom = _
  rw [boundedFractionSheafIso_unit]
  ext U a
  rfl

/-- The native rational coefficient sheaf is the sheaf colimit of the native
integral coefficient sheaf under multiplication by l. -/
def rationalLocalizationIsColimit : IsColimit (rationalLocalizationCocone l X) :=
  (Sheaf.isColimitSheafifyCocone _ (boundedLocalizationIsColimit l X)).ofIsoColimit
    (Cocone.ext (boundedFractionSheafIso l X) (fun _ => rfl))

/-- The canonical sheaf-localization isomorphism. -/
def rationalLocalizationIso :
    colimit (integralLocalizationDiagram l X) ≅ adicCoeff ℚ_[l] X :=
  colimit.isoColimitCocone ⟨rationalLocalizationCocone l X, rationalLocalizationIsColimit l X⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
