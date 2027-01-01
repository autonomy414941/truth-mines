module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AffineEnvelopeSheafification

/-! # Multiplication compatibility for arbitrary sheaf coefficients

The comparison between the affine ring diagrams and geometric sheaves
intertwines the two multiplication maps themselves, not just their types.
Thus a module's action through the scheme diagonal agrees on every chart
with its usual action through the two endpoint scalars.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

local instance (Z : TopCat.{u}) : HasPushouts (TopCat.Sheaf CommRingCat.{u} Z) :=
  inferInstanceAs (HasPushouts (Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}))

abbrev ordinaryLeft := pushout.inl (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f)
abbrev ordinaryRight := pushout.inr (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f)
abbrev sheafLeft := pushout.inl (groundStructure f) (groundStructure f)
abbrev sheafRight := pushout.inr (groundStructure f) (groundStructure f)
abbrev sheafFold : diagonalEnvelopeSheaf f ⟶ X.sheaf :=
  pushout.desc (𝟙 _) (𝟙 _) (by simp)

private theorem factorToUnit (i : X.presheaf ⟶ ordinaryEnvelopePresheaf f)
    (j : X.sheaf ⟶ diagonalEnvelopeSheaf f)
    (h : (inv (structureCounit X) ≫ (ringSheafify X).map i) ≫ (ordinaryEnvelopeRingIso f).hom = j) :
    i ≫ ordinaryEnvelopeUnit f = j.hom := by
  let a := ringSheafAdj X
  have h' : (ringSheafify X).map i ≫ (ordinaryEnvelopeRingIso f).hom = structureCounit X ≫ j := by
    rw [← h]
    simp
  have hh := a.homEquiv_naturality_left_square i (ordinaryEnvelopeRingIso f).hom (structureCounit X) j h'
  have hc : a.homEquiv X.presheaf X.sheaf (structureCounit X) = 𝟙 X.presheaf := by
    apply (a.homEquiv _ _).eq_symm_apply.mp
    exact (a.homEquiv_symm_id _).symm
  exact hh.trans ((congrArg (· ≫ (sheafToPresheaf _ _).map j) hc).trans (Category.id_comp _))

theorem ordinaryLeft_unit : ordinaryLeft f ≫ ordinaryEnvelopeUnit f = (sheafLeft f).hom :=
  factorToUnit f _ _ (ordinaryEnvelopeSheafifiedPushout f).inl_isoPushout_hom

theorem ordinaryRight_unit : ordinaryRight f ≫ ordinaryEnvelopeUnit f = (sheafRight f).hom :=
  factorToUnit f _ _ (ordinaryEnvelopeSheafifiedPushout f).inr_isoPushout_hom

theorem siteLeft_unit :
    siteEnvelopeLeft f ≫ siteEnvelopeUnit f = whiskerLeft (basisOpposite X) (sheafLeft f).hom := by
  change siteEnvelopeLeft f ≫ (siteEnvelopePresheafIso f).hom ≫ _ = _
  rw [← Category.assoc, siteEnvelopePresheafIso, IsPushout.inl_isoIsPushout_hom]
  exact ((restrictRingDiagram X).map_comp (ordinaryLeft f) (ordinaryEnvelopeUnit f)).symm.trans
    (congrArg ((restrictRingDiagram X).map) (ordinaryLeft_unit f))

theorem siteRight_unit :
    siteEnvelopeRight f ≫ siteEnvelopeUnit f = whiskerLeft (basisOpposite X) (sheafRight f).hom := by
  change siteEnvelopeRight f ≫ (siteEnvelopePresheafIso f).hom ≫ _ = _
  rw [← Category.assoc, siteEnvelopePresheafIso, IsPushout.inr_isoIsPushout_hom]
  exact ((restrictRingDiagram X).map_comp (ordinaryRight f) (ordinaryEnvelopeUnit f)).symm.trans
    (congrArg ((restrictRingDiagram X).map) (ordinaryRight_unit f))

/-- Both scalar routes from the native chart tensor product to the
structure sheaf agree exactly. -/
theorem siteEnvelopeUnit_multiplication :
    siteEnvelopeUnit f ≫ whiskerLeft (basisOpposite X) (sheafFold f).hom = siteFoldRings f := by
  apply (siteEnvelopeNativePushout f).hom_ext
  · rw [← Category.assoc, siteLeft_unit]
    have h : sheafLeft f ≫ sheafFold f = 𝟙 X.sheaf := pushout.inl_desc _ _ _
    change (restrictRingDiagram X).map _ ≫ (restrictRingDiagram X).map _ = _
    rw [← Functor.map_comp]
    change (restrictRingDiagram X).map ((sheafLeft f ≫ sheafFold f).hom) = _
    rw [h]
    apply NatTrans.ext
    funext U
    apply CommRingCat.hom_ext
    let A := barChartAlgebra f U.unop
    let F := forget₂ (CommAlgCat (baseGlobalSections S)) CommRingCat
    change RingHom.id _ = (SignedBar.envelopeMultiplication A).comp
      (F.map (CommAlgCat.binaryCofan A A).inl).hom
    rw [show SignedBar.envelopeMultiplication A = (F.map (SignedBar.diagonalMap A)).hom from
      (SignedBar.diagonalMap_ringHom A).symm]
    exact congrArg (fun z : A ⟶ A => (F.map z).hom) (SignedBar.diagonalMap_inl A).symm
  · rw [← Category.assoc, siteRight_unit]
    have h : sheafRight f ≫ sheafFold f = 𝟙 X.sheaf := pushout.inr_desc _ _ _
    change (restrictRingDiagram X).map _ ≫ (restrictRingDiagram X).map _ = _
    rw [← Functor.map_comp]
    change (restrictRingDiagram X).map ((sheafRight f ≫ sheafFold f).hom) = _
    rw [h]
    apply NatTrans.ext
    funext U
    apply CommRingCat.hom_ext
    let A := barChartAlgebra f U.unop
    let F := forget₂ (CommAlgCat (baseGlobalSections S)) CommRingCat
    change RingHom.id _ = (SignedBar.envelopeMultiplication A).comp
      (F.map (CommAlgCat.binaryCofan A A).inr).hom
    rw [show SignedBar.envelopeMultiplication A = (F.map (SignedBar.diagonalMap A)).hom from
      (SignedBar.diagonalMap_ringHom A).symm]
    exact congrArg (fun z : A ⟶ A => (F.map z).hom) (SignedBar.diagonalMap_inr A).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
