module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The relative finite étale scheme of roots of unity

For any positive integer invertible on the base, the universal root is
constructed on the actual pullback of the standard étale algebra of
X^n - 1. The scheme is finite étale, and the universal property is
proved for all schemes over the base, using the actual ring of global
sections and the Γ-Spec adjunction.

Reference: Stacks Project, Example 39.5.2 and Section 59.28.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TruthMines.Core.AlgebraicGeometry.EtaleMotives Polynomial
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeRootsOfUnity

variable (X : Scheme.{u}) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(X,⊤)))

abbrev pair := kummerStandardEtalePair Γ(X,⊤) n hu 1 hn
abbrev ring := CommRingCat.of (pair X n hn hu).Ring
abbrev rootSpecMorphism := Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X,⊤) (pair X n hn hu).Ring))

abbrev rootScheme := pullback X.toSpecΓ (rootSpecMorphism X n hn hu)
abbrev rootProjection : rootScheme X n hn hu ⟶ X :=
  pullback.fst X.toSpecΓ (rootSpecMorphism X n hn hu)
abbrev rootCoordinateProjection : rootScheme X n hn hu ⟶ Spec (ring X n hn hu) :=
  pullback.snd X.toSpecΓ (rootSpecMorphism X n hn hu)

instance : Module.Finite Γ(X,⊤) (pair X n hn hu).Ring := by
  let P := pair X n hn hu
  letI : Module.Finite Γ(X,⊤) (AdjoinRoot P.f) := P.monic_f.finite_adjoinRoot
  have hu' : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]
    exact isUnit_one
  let e : AdjoinRoot P.f ≃ₐ[AdjoinRoot P.f] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    IsLocalization.atUnit _ _ _ hu'
  exact Module.Finite.equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars Γ(X,⊤))).symm.toLinearEquiv

instance : IsFinite (rootSpecMorphism X n hn hu) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance : IsFinite (rootProjection X n hn hu) := inferInstance

instance : Etale (rootProjection X n hn hu) := inferInstance
abbrev rootObject : X.Etale := Scheme.Etale.mk (rootProjection X n hn hu)

def coordHom : ring X n hn hu ⟶ Γ(rootScheme X n hn hu,⊤) :=
  (Scheme.ΓSpecIso (ring X n hn hu)).inv ≫ (rootCoordinateProjection X n hn hu).appTop

theorem pair_X_power : (pair X n hn hu).X ^ n = 1 := by
  rw [kummerStandardEtalePair_X_pow]
  simp

def pairXUnit : (pair X n hn hu).Ringˣ :=
  (isUnit_kummerStandardEtalePair_X Γ(X,⊤) n hu 1 hn).unit

@[simp] theorem pairXUnit_val : ((pairXUnit X n hn hu : (pair X n hn hu).Ringˣ) : (pair X n hn hu).Ring) =
    (pair X n hn hu).X :=
  (isUnit_kummerStandardEtalePair_X Γ(X,⊤) n hu 1 hn).unit_spec

def universalRoot : rootsOfUnity n Γ(rootScheme X n hn hu,⊤) :=
  ⟨Units.map (coordHom X n hn hu).hom.toMonoidHom (pairXUnit X n hn hu), by
    apply (mem_rootsOfUnity n _).mpr
    apply Units.ext
    change ((coordHom X n hn hu).hom (pairXUnit X n hn hu : (pair X n hn hu).Ring)) ^ n = 1
    rw [pairXUnit_val,← map_pow,pair_X_power,map_one]⟩

variable {Q : Scheme.{u}} (f : Q ⟶ X)
variable (ζ : rootsOfUnity n Γ(Q,⊤))

def rootAlgHom : letI : Algebra Γ(X,⊤) Γ(Q,⊤) := f.appTop.hom.toAlgebra;
    (pair X n hn hu).Ring →ₐ[Γ(X,⊤)] Γ(Q,⊤) := by
  letI : Algebra Γ(X,⊤) Γ(Q,⊤) := f.appTop.hom.toAlgebra
  let z : Γ(Q,⊤) := (ζ.val : Γ(Q,⊤))
  have hz : z ^ n = 1 := by
    exact congrArg Units.val ((mem_rootsOfUnity n _).mp ζ.prop)
  have h : (pair X n hn hu).HasMap z := by
    constructor
    · change aeval z (Polynomial.X ^ n - C ((1 : Γ(X,⊤)ˣ) : Γ(X,⊤))) = 0
      rw [map_sub,map_pow,aeval_X,aeval_C,Units.val_one,map_one,hz,sub_self]
    · change IsUnit (aeval z (1 : Γ(X,⊤)[X]))
      simp
  exact (pair X n hn hu).lift z h

def rootRingHom : ring X n hn hu ⟶ Γ(Q,⊤) := by
  letI : Algebra Γ(X,⊤) Γ(Q,⊤) := f.appTop.hom.toAlgebra
  exact CommRingCat.ofHom (rootAlgHom X n hn hu f ζ).toRingHom

theorem rootRingHom_X : (rootRingHom X n hn hu f ζ).hom (pair X n hn hu).X =
    (ζ.val : Γ(Q,⊤)) := by
  letI : Algebra Γ(X,⊤) Γ(Q,⊤) := f.appTop.hom.toAlgebra
  change (rootAlgHom X n hn hu f ζ) (pair X n hn hu).X = _
  unfold rootAlgHom
  simp

theorem rootRingHom_algebra :
    CommRingCat.ofHom (algebraMap Γ(X,⊤) (pair X n hn hu).Ring) ≫
      rootRingHom X n hn hu f ζ = f.appTop := by
  letI : Algebra Γ(X,⊤) Γ(Q,⊤) := f.appTop.hom.toAlgebra
  ext x
  change (rootAlgHom X n hn hu f ζ) (algebraMap Γ(X,⊤) (pair X n hn hu).Ring x) = _
  exact (rootAlgHom X n hn hu f ζ).commutes x

def rootMapSpec : Q ⟶ Spec (ring X n hn hu) :=
  (ΓSpec.adjunction.homEquiv Q (op (ring X n hn hu))) (rootRingHom X n hn hu f ζ).op

theorem rootMapSpec_condition :
    f ≫ X.toSpecΓ = rootMapSpec X n hn hu f ζ ≫ rootSpecMorphism X n hn hu := by
  rw [Scheme.toSpecΓ_naturality]
  unfold rootMapSpec
  rw [Adjunction.homEquiv_apply]
  change Q.toSpecΓ ≫ Spec.map f.appTop =
    (Q.toSpecΓ ≫ Spec.map (rootRingHom X n hn hu f ζ)) ≫ rootSpecMorphism X n hn hu
  rw [Category.assoc, ← Spec.map_comp,rootRingHom_algebra]

def rootMap : Q ⟶ rootScheme X n hn hu :=
  pullback.lift f (rootMapSpec X n hn hu f ζ) (rootMapSpec_condition X n hn hu f ζ)

@[simp] theorem rootMap_projection : rootMap X n hn hu f ζ ≫ rootProjection X n hn hu = f :=
  pullback.lift_fst _ _ _

theorem rootMap_coordinate :
    coordHom X n hn hu ≫ (rootMap X n hn hu f ζ).appTop =
      rootRingHom X n hn hu f ζ := by
  unfold coordHom
  rw [Category.assoc,← Scheme.Hom.comp_appTop]
  change (Scheme.ΓSpecIso (ring X n hn hu)).inv ≫
    (rootMap X n hn hu f ζ ≫ rootCoordinateProjection X n hn hu).appTop = _
  rw [show rootMap X n hn hu f ζ ≫ rootCoordinateProjection X n hn hu =
    rootMapSpec X n hn hu f ζ from pullback.lift_snd _ _ _]
  exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

theorem rootMap_evaluation :
    restrictRootsOfUnity (rootMap X n hn hu f ζ).appTop.hom n (universalRoot X n hn hu) = ζ := by
  apply Subtype.ext
  apply Units.ext
  change ((coordHom X n hn hu ≫ (rootMap X n hn hu f ζ).appTop).hom
    (pairXUnit X n hn hu : (pair X n hn hu).Ring)) = _
  rw [rootMap_coordinate,pairXUnit_val,rootRingHom_X]

variable (g : Q ⟶ rootScheme X n hn hu) (hg : g ≫ rootProjection X n hn hu = f)

include hg in theorem coordinate_algebra :
    CommRingCat.ofHom (algebraMap Γ(X,⊤) (pair X n hn hu).Ring) ≫
      coordHom X n hn hu ≫ g.appTop = f.appTop := by
  unfold coordHom
  simp only [Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]
  rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop]
  rw [Category.assoc,← pullback.condition,← Category.assoc,hg,
    Scheme.Hom.comp_appTop,Scheme.toSpecΓ_appTop]
  change (Scheme.ΓSpecIso Γ(X,⊤)).inv ≫ (Scheme.ΓSpecIso Γ(X,⊤)).hom ≫ f.appTop = _
  rw [Iso.inv_hom_id_assoc]

include hg in theorem rootMap_unique
    (h : restrictRootsOfUnity g.appTop.hom n (universalRoot X n hn hu) = ζ) :
    g = rootMap X n hn hu f ζ := by
  apply pullback.hom_ext
  · exact hg.trans (rootMap_projection X n hn hu f ζ).symm
  · apply _root_.AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (ring X n hn hu)).inv ≫ (g ≫ rootCoordinateProjection X n hn hu).appTop =
      (Scheme.ΓSpecIso (ring X n hn hu)).inv ≫ (rootMap X n hn hu f ζ ≫ rootCoordinateProjection X n hn hu).appTop
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,← Category.assoc,← Category.assoc]
    change coordHom X n hn hu ≫ g.appTop = coordHom X n hn hu ≫ (rootMap X n hn hu f ζ).appTop
    rw [rootMap_coordinate]
    letI : Algebra Γ(X,⊤) Γ(Q,⊤) := f.appTop.hom.toAlgebra
    let A : (pair X n hn hu).Ring →ₐ[Γ(X,⊤)] Γ(Q,⊤) :=
      { toRingHom := (coordHom X n hn hu ≫ g.appTop).hom
        commutes' := fun x => congrArg (fun q : Γ(X,⊤) ⟶ Γ(Q,⊤) => q x)
          (coordinate_algebra X n hn hu f g hg) }
    let B : (pair X n hn hu).Ring →ₐ[Γ(X,⊤)] Γ(Q,⊤) :=
      { toRingHom := (rootRingHom X n hn hu f ζ).hom
        commutes' := fun x => congrArg (fun q : Γ(X,⊤) ⟶ Γ(Q,⊤) => q x)
          (rootRingHom_algebra X n hn hu f ζ) }
    have e : A = B := by
      apply StandardEtalePair.hom_ext
      change (coordHom X n hn hu ≫ g.appTop).hom (pair X n hn hu).X = _
      rw [show B (pair X n hn hu).X = (ζ.val : Γ(Q,⊤)) from rootRingHom_X X n hn hu f ζ]
      have eh := congrArg (fun z : rootsOfUnity n Γ(Q,⊤) => (z.val : Γ(Q,⊤))) h
      change (coordHom X n hn hu ≫ g.appTop).hom (pairXUnit X n hn hu : (pair X n hn hu).Ring) = _ at eh
      simpa only [pairXUnit_val] using eh
    exact congrArg (fun a : (pair X n hn hu).Ring →ₐ[Γ(X,⊤)] Γ(Q,⊤) =>
      CommRingCat.ofHom a.toRingHom) e

/-- The actual universal property on every scheme over X, not merely
on étale objects. -/
def rootMapEquiv :
    rootsOfUnity n Γ(Q,⊤) ≃ {g : Q ⟶ rootScheme X n hn hu //
      g ≫ rootProjection X n hn hu = f} where
  toFun ζ := ⟨rootMap X n hn hu f ζ,rootMap_projection X n hn hu f ζ⟩
  invFun g := restrictRootsOfUnity g.val.appTop.hom n (universalRoot X n hn hu)
  left_inv ζ := rootMap_evaluation X n hn hu f ζ
  right_inv g := Subtype.ext
    ((rootMap_unique X n hn hu f _ g.val g.prop rfl).symm)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeRootsOfUnity
