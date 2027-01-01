module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Exact small étale inverse image and representable base change

The actual inverse image in the original coefficient universe preserves
finite limits and arbitrary small colimits. Exactness follows from the
geometric stalk comparison and conservativity of geometric points.
Representable sheaves pull back to representable sheaves of the actual
fiber product, via the Yoneda equivalences and the inverse/direct image
adjunction. Together with the previously established stalk comparison
this proves Stacks Lemma 59.36.2 (tag 03Q1).
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
universe u w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Exact
variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type w) [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u}
  [instFL : ∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [instCC : ConcreteCategory.{u} A FA]
  [instPL : PreservesLimits (forget A)] [instColim : HasColimits A] [instLim : HasLimits A]
  [instRA : (forget A).IsRightAdjoint] [instRef : (forget A).ReflectsIsomorphisms]
  [instFC : PreservesFilteredColimitsOfSize.{u,u} (forget A)]
  [AB5OfSize.{u,u} A]

/-- Actual inverse image is a left adjoint, so preserves small colimits. -/
instance : (etaleInverseImage i A).IsLeftAdjoint := (etaleInverseAdjunction i A).isLeftAdjoint

/-- The stalk comparison proves left exactness in the actual coefficient universe. -/
instance inversePreservesFiniteLimits : PreservesFiniteLimits (etaleInverseImage i A) where
  preservesFiniteLimits J _ _ := by
    constructor
    intro K
    let L := etaleInverseImage i A
    apply preservesLimit_of_preserves_limit_cone (limit.isLimit K)
    have H := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Z).jointlyReflectIsomorphisms
      (FC := FA) (CC := CA) A
    apply H.jointlyReflectsLimit
    intro q
    suffices Nonempty (IsLimit (q.obj.sheafFiber.mapCone (L.mapCone (limit.cone K)))) from
      Classical.choice this
    rcases q with ⟨Φ,⟨p⟩⟩
    let z := (Scheme.SpecToEquivOfField (SeparableClosure (Z.residueField p : Type u)) Z).symm
      ⟨p, CommRingCat.ofHom (algebraMap (Z.residueField p : Type u) (SeparableClosure (Z.residueField p : Type u)))⟩
    let P := (Scheme.pointSmallEtale z).sheafFiber (A := A)
    have : PreservesFiniteLimits (L ⋙ P) :=
      preservesFiniteLimits_of_natIso (etaleInverseStalkIso i A z).symm
    exact ⟨isLimitOfPreserves (L ⋙ P) (limit.isLimit K)⟩


/-- Exactness of inverse image on small étale set sheaves. -/
theorem inverseSetsPreservesFiniteLimits : PreservesFiniteLimits (etaleInverseImage i (Type u)) := inferInstance
theorem inverseSetsPreservesFiniteColimits : PreservesFiniteColimits (etaleInverseImage i (Type u)) := inferInstance
/-- Exactness of inverse image on small étale abelian sheaves. -/
theorem inverseAbPreservesFiniteLimits : PreservesFiniteLimits (etaleInverseImage i AddCommGrpCat.{u}) := inferInstance
theorem inverseAbPreservesFiniteColimits : PreservesFiniteColimits (etaleInverseImage i AddCommGrpCat.{u}) := inferInstance

-- The explicit instance avoids expanding the dense-site presentation during typeclass search.
instance (priority := 1100) inverseImageAbPreservesZeroMorphisms :
    (etaleInverseImage i Ab.{u}).PreservesZeroMorphisms := by
  let L := etaleInverseImage i Ab.{u}
  let : L.IsLeftAdjoint := (etaleInverseAdjunction i Ab.{u}).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_isLeftAdjoint L

instance inverseImageAbAdditive : (etaleInverseImage i Ab.{u}).Additive := by
  let L := etaleInverseImage i Ab.{u}
  let : PreservesFiniteLimits L := inverseAbPreservesFiniteLimits i
  let : L.PreservesZeroMorphisms := inverseImageAbPreservesZeroMorphisms i
  let : PreservesLimitsOfShape (Discrete WalkingPair) L :=
    (inverseAbPreservesFiniteLimits i).preservesFiniteLimits (Discrete WalkingPair)
  exact Functor.additive_of_preserves_binary_products L

/-- The actual inverse image preserves short exact sequences of abelian sheaves. -/
theorem inverseAbShortExact {S : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})}
    (h : S.ShortExact) : (S.map (etaleInverseImage i Ab.{u})).ShortExact := by
  let L := etaleInverseImage i Ab.{u}
  let : PreservesFiniteLimits L := inverseAbPreservesFiniteLimits i
  let : PreservesFiniteColimits L := inverseAbPreservesFiniteColimits i
  let : L.Additive := inverseImageAbAdditive i
  exact h.map_of_exact L

end Exact

section Representable
/-- Representable presheaves on the small étale site are sheaves. -/
instance smallEtaleSubcanonical (S : Scheme.{u}) : S.smallEtaleTopology.Subcanonical :=
  GrothendieckTopology.subcanonical_of_full_of_faithful (Scheme.Etale.forget S) _ (S.overGrothendieckTopology @Etale)

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (V : X.Etale) (F : Sheaf Z.smallEtaleTopology (Type u))

/-- The canonical Hom-set comparison for actual representable base change. -/
def representableHomEquiv :
    ((etaleInverseImage i (Type u)).obj (X.smallEtaleTopology.yoneda.obj V) ⟶ F) ≃
      (Z.smallEtaleTopology.yoneda.obj ((etaleBase i).obj V) ⟶ F) :=
  ((etaleInverseAdjunction i (Type u)).homEquiv _ _).trans
    ((X.smallEtaleTopology.yonedaEquiv).trans Z.smallEtaleTopology.yonedaEquiv.symm)

lemma representableHomEquiv_natural {F G : Sheaf Z.smallEtaleTopology (Type u)}
    (a : F ⟶ G) (f : (etaleInverseImage i (Type u)).obj (X.smallEtaleTopology.yoneda.obj V) ⟶ F) :
    representableHomEquiv i V G (f ≫ a) = representableHomEquiv i V F f ≫ a := by
  unfold representableHomEquiv
  simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_right,
    GrothendieckTopology.yonedaEquiv_comp]
  let y : F.obj.obj (op ((etaleBase i).obj V)) := X.smallEtaleTopology.yonedaEquiv
    ((etaleInverseAdjunction i (Type u)).homEquiv _ _ f)
  change Z.smallEtaleTopology.yonedaEquiv.symm ((a.hom.app (op ((etaleBase i).obj V))) y) =
    Z.smallEtaleTopology.yonedaEquiv.symm y ≫ a
  apply Z.smallEtaleTopology.yonedaEquiv.injective
  rw [GrothendieckTopology.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]


def representableCoyonedaIso :
    coyoneda.obj (op ((etaleInverseImage i (Type u)).obj (X.smallEtaleTopology.yoneda.obj V))) ≅
      coyoneda.obj (op (Z.smallEtaleTopology.yoneda.obj ((etaleBase i).obj V))) :=
  NatIso.ofComponents (fun F => Equiv.toIso (representableHomEquiv i V F)) (by
    intro F G a
    apply ConcreteCategory.hom_ext
    intro f
    exact representableHomEquiv_natural i V a f)

/-- Inverse image of a representable sheaf is the sheaf represented by its actual pullback. -/
def inverseRepresentableIso :
    (etaleInverseImage i (Type u)).obj (X.smallEtaleTopology.yoneda.obj V) ≅
      Z.smallEtaleTopology.yoneda.obj ((etaleBase i).obj V) :=
  ((Coyoneda.fullyFaithful.preimageIso (representableCoyonedaIso i V)).unop).symm

lemma representableHomEquiv_inv_comp (V : X.Etale) (F : Sheaf Z.smallEtaleTopology (Type u))
    (f : (etaleInverseImage i (Type u)).obj (X.smallEtaleTopology.yoneda.obj V) ⟶ F) :
    representableHomEquiv i V F f = (inverseRepresentableIso i V).inv ≫ f := by
  have h := representableHomEquiv_natural i V f (𝟙 _)
  rw [Category.id_comp] at h
  exact h

lemma representableHomEquiv_natural_left {V W : X.Etale} (a : V ⟶ W)
    (F : Sheaf Z.smallEtaleTopology (Type u))
    (f : (etaleInverseImage i (Type u)).obj (X.smallEtaleTopology.yoneda.obj W) ⟶ F) :
    representableHomEquiv i V F ((etaleInverseImage i (Type u)).map (X.smallEtaleTopology.yoneda.map a) ≫ f) =
      Z.smallEtaleTopology.yoneda.map ((etaleBase i).map a) ≫ representableHomEquiv i W F f := by
  unfold representableHomEquiv
  simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  let y : F.obj.obj (op ((etaleBase i).obj W)) := X.smallEtaleTopology.yonedaEquiv
    ((etaleInverseAdjunction i (Type u)).homEquiv _ _ f)
  have h : X.smallEtaleTopology.yonedaEquiv
    (X.smallEtaleTopology.yoneda.map a ≫ (etaleInverseAdjunction i (Type u)).homEquiv _ _ f) =
      F.obj.map ((etaleBase i).map a).op y :=
    (X.smallEtaleTopology.yonedaEquiv_naturality ((etaleInverseAdjunction i (Type u)).homEquiv _ _ f) a).symm
  exact (congrArg (fun z : F.obj.obj (op ((etaleBase i).obj V)) =>
    Z.smallEtaleTopology.yonedaEquiv.symm z) h).trans
      (GrothendieckTopology.yonedaEquiv_symm_map _ _ _)

/-- Pullback of representables is natural in the representable object of the source site. -/
def inverseRepresentableNatIso :
    X.smallEtaleTopology.yoneda ⋙ etaleInverseImage i (Type u) ≅
    etaleBase i ⋙ Z.smallEtaleTopology.yoneda :=
  NatIso.ofComponents (inverseRepresentableIso i) (by
    intro V W a
    have h := representableHomEquiv_natural_left i a _ (𝟙 _)
    rw [Category.comp_id, representableHomEquiv_inv_comp, representableHomEquiv_inv_comp, Category.comp_id] at h
    change (etaleInverseImage i (Type u)).map (X.smallEtaleTopology.yoneda.map a) ≫
      (inverseRepresentableIso i W).hom =
      (inverseRepresentableIso i V).hom ≫ Z.smallEtaleTopology.yoneda.map ((etaleBase i).map a)
    apply (cancel_epi (inverseRepresentableIso i V).inv).1
    apply (cancel_mono (inverseRepresentableIso i W).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h)
end Representable
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
