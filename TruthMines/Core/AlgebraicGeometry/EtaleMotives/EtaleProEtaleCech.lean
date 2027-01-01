module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtalePullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechSiteComparison

/-!
# Derived comparison of the native Čech class

The actual augmentation maps transport the extension class defining
degree-one cohomology. The constant comparison is precisely the
canonical inverse-image comparison, so the transport agrees with native
Ext cohomology.
-/

@[expose] public section
open CategoryTheory Limits Opposite MorphismProperty _root_.AlgebraicGeometry Abelian
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

variable (X : Scheme.{u})
abbrev rawEt := X.Etaleᵒᵖ ⥤ Ab.{u}
abbrev rawPr := X.ProEtᵒᵖ ⥤ Ab.{u+1}
abbrev etShify := presheafToSheaf X.smallEtaleTopology Ab.{u}
abbrev etShifyUpper := presheafToSheaf X.smallEtaleTopology Ab.{u+1}
abbrev prShify := presheafToSheaf (Scheme.ProEt.topology X) Ab.{u+1}
abbrev etRawLift := (Functor.whiskeringRight X.Etaleᵒᵖ Ab.{u} Ab.{u+1}).obj AddCommGrpCat.uliftFunctor.{u+1}
abbrev prRawRestr := (Functor.whiskeringLeft X.Etaleᵒᵖ X.ProEtᵒᵖ Ab.{u+1}).obj (incl X).op

def liftShifyNatIso : etRawLift X ⋙ etShifyUpper X ≅ etShify X ⋙ liftEtale X :=
  sheafComposeNatIso X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u+1}
    (sheafificationAdjunction X.smallEtaleTopology Ab.{u})
    (sheafificationAdjunction X.smallEtaleTopology Ab.{u+1})

variable {F F' : rawEt X} {G G' : proAb X}

def comparisonSheafLift (α : (etRawLift X).obj F ⟶ ((upperPush X).obj G).obj) :
    (comparisonInv X).obj ((etShify X).obj F) ⟶ G :=
  ((upperAdj X).homEquiv _ _).symm ((liftShifyNatIso X).inv.app F ≫
    ((sheafificationAdjunction X.smallEtaleTopology Ab.{u+1}).homEquiv _ _).symm α)

theorem comparisonSheafLift_left (f : F ⟶ F') (α : (etRawLift X).obj F' ⟶ ((upperPush X).obj G).obj) :
    (comparisonInv X).map ((etShify X).map f) ≫ comparisonSheafLift X α =
      comparisonSheafLift X ((etRawLift X).map f ≫ α) := by
  unfold comparisonSheafLift
  change (upperInv X).map ((liftEtale X).map ((etShify X).map f)) ≫ _ = _
  rw [← Adjunction.homEquiv_naturality_left_symm]
  congr 1
  rw [← Category.assoc]
  change ((etShify X ⋙ liftEtale X).map f ≫ (liftShifyNatIso X).inv.app F') ≫ _ = _
  rw [(liftShifyNatIso X).inv.naturality f]
  rw [Category.assoc]
  congr 1
  change (etShifyUpper X).map ((etRawLift X).map f) ≫ _ = _
  exact ((sheafificationAdjunction X.smallEtaleTopology Ab.{u+1}).homEquiv_naturality_left_symm _ _).symm

theorem comparisonSheafLift_right (α : (etRawLift X).obj F ⟶ ((upperPush X).obj G).obj) (g : G ⟶ G') :
    comparisonSheafLift X α ≫ g =
      comparisonSheafLift X (α ≫ ((upperPush X).map g).hom) := by
  unfold comparisonSheafLift
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Category.assoc,← Adjunction.homEquiv_naturality_right_symm]
  rfl

variable {H H' : rawPr X}
def comparisonSheafMap (α : (etRawLift X).obj F ⟶ (prRawRestr X).obj H) :
    (comparisonInv X).obj ((etShify X).obj F) ⟶ (prShify X).obj H :=
  comparisonSheafLift X (α ≫ (prRawRestr X).map (toSheafify (Scheme.ProEt.topology X) H))

theorem comparisonSheafMap_left (f : F ⟶ F') (α : (etRawLift X).obj F' ⟶ (prRawRestr X).obj H) :
    (comparisonInv X).map ((etShify X).map f) ≫ comparisonSheafMap X α =
      comparisonSheafMap X ((etRawLift X).map f ≫ α) := by
  unfold comparisonSheafMap
  rw [comparisonSheafLift_left,Category.assoc]

theorem comparisonSheafMap_right (α : (etRawLift X).obj F ⟶ (prRawRestr X).obj H) (g : H ⟶ H') :
    comparisonSheafMap X α ≫ (prShify X).map g =
      comparisonSheafMap X (α ≫ (prRawRestr X).map g) := by
  unfold comparisonSheafMap
  rw [comparisonSheafLift_right,Category.assoc]
  have e : (prRawRestr X).map (toSheafify (Scheme.ProEt.topology X) H) ≫
      ((upperPush X).map ((prShify X).map g)).hom =
    (prRawRestr X).map g ≫ (prRawRestr X).map (toSheafify (Scheme.ProEt.topology X) H') := by
    change (prRawRestr X).map (toSheafify (Scheme.ProEt.topology X) H) ≫
      (prRawRestr X).map ((prShify X).map g).hom = _
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg ((prRawRestr X).map) ((toSheafification (Scheme.ProEt.topology X) Ab.{u+1}).naturality g).symm
  rw [e, ← Category.assoc]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison

open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

variable (X : Scheme.{u})
variable {F : rawEt X} {B : Sheaf X.smallEtaleTopology Ab.{u}} {G : proAb X}

theorem comparisonSheafLift_coeff (b : F ⟶ B.obj)
    (d : (liftEtale X).obj B ⟶ (upperPush X).obj G) :
    comparisonSheafLift X ((etRawLift X).map b ≫ d.hom) =
      (comparisonInv X).map (((sheafificationAdjunction X.smallEtaleTopology Ab.{u}).homEquiv F B).symm b) ≫
      ((upperAdj X).homEquiv ((liftEtale X).obj B) G).symm d :=
  CechExt.SheafTranspose.comparisonSheafLift_coeff X.smallEtaleTopology
    AddCommGrpCat.uliftFunctor.{u+1} (upperAdj X) b d

variable {H : rawPr X}

theorem comparisonSheafMap_post (α : (etRawLift X).obj F ⟶ (prRawRestr X).obj H)
    (b : H ⟶ G.obj) :
    comparisonSheafMap X α ≫ ((sheafificationAdjunction (Scheme.ProEt.topology X) Ab.{u+1}).homEquiv _ _).symm b =
      comparisonSheafLift X (α ≫ (prRawRestr X).map b) := by
  let a := sheafificationAdjunction (Scheme.ProEt.topology X) Ab.{u+1}
  let k := (a.homEquiv H G).symm b
  have hk : a.unit.app H ≫ k.hom = b := by
    change a.unit.app H ≫ (sheafToPresheaf _ _).map k = b
    exact (a.homEquiv_unit H G k).symm.trans (Equiv.apply_symm_apply _ _)
  unfold comparisonSheafMap
  rw [comparisonSheafLift_right,Category.assoc]
  have Hk : (prRawRestr X).map (toSheafify (Scheme.ProEt.topology X) H) ≫
      ((upperPush X).map k).hom = (prRawRestr X).map b := by
    change (prRawRestr X).map (a.unit.app H) ≫ (prRawRestr X).map k.hom = _
    rw [← Functor.map_comp,hk]
  rw [Hk]

variable (P : X.Etaleᵒᵖ ⥤ Type u) (Q : X.ProEtᵒᵖ ⥤ Type (u+1))
variable (r : ∀ U : X.Etaleᵒᵖ, P.obj U → Q.obj ((incl X).op.obj U))
variable (rn : ∀ {U V : X.Etaleᵒᵖ} (f : U ⟶ V) (p : P.obj U),
      r V (P.map f p) = Q.map ((incl X).op.map f) (r U p))

def crossAugmentation :
    (sheafifiedAugmentationComplex P X.smallEtaleTopology).map (comparisonInv X) ⟶
    sheafifiedAugmentationComplex Q (Scheme.ProEt.topology X) where
  τ₁ := comparisonSheafMap X (crossKernel (incl X) P Q r rn)
  τ₂ := comparisonSheafMap X (crossFree (incl X) P Q r rn)
  τ₃ := comparisonSheafMap X (crossInt (incl X) P Q).hom
  comm₁₂ := by
    change _ ≫ (prShify X).map (kernel.ι (augmentationPresheaf Q)) =
      (comparisonInv X).map ((etShify X).map (kernel.ι (augmentationPresheaf P))) ≫ _
    rw [comparisonSheafMap_right,comparisonSheafMap_left,crossKernel_ι]
  comm₂₃ := by
    change _ ≫ (prShify X).map (augmentationPresheaf Q) =
      (comparisonInv X).map ((etShify X).map (augmentationPresheaf P)) ≫ _
    rw [comparisonSheafMap_right,comparisonSheafMap_left,crossFree_aug]

def upperConstToPush : constEtaleUpper X ⟶ (upperPush X).obj (constantGenerator X) :=
  ((sheafificationAdjunction X.smallEtaleTopology Ab.{u+1}).homEquiv _ _).symm
    ((prRawRestr X).map (constUnit X))

theorem upperConstForward_eq :
    ((upperAdj X).homEquiv _ _).symm (upperConstToPush X) = (upperConstIso X).hom := by
  apply ((upperAdj X).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply ((etaleConstAdj X).homEquiv _ _).injective
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (((etaleConstAdj X).comp (upperAdj X)).ofNatIsoRight (upperSectionsIso X))
      (constAdj X) (AddCommGrpCat.of (ULift.{u+1} ℤ))
  rw [Adjunction.homEquiv_ofNatIsoRight_apply,Adjunction.comp_homEquiv] at h
  change ((etaleConstAdj X).homEquiv _ _)
      (((upperAdj X).homEquiv _ _) (upperConstIso X).hom) ≫
    (upperSectionsIso X).hom.app (constantGenerator X) = _ at h
  change _ ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  rw [h,Adjunction.homEquiv_apply]
  change (etaleConstAdj X).unit.app _ ≫ _ = (constAdj X).unit.app _
  rw [etaleConstAdj,constAdj,constantSheafAdj,constantSheafAdj,Adjunction.comp_unit_app,Adjunction.comp_unit_app]
  change (toSheafify X.smallEtaleTopology _).app (op (terminalEtale X)) ≫
    (upperConstToPush X).hom.app (op (terminalEtale X)) =
    (constUnit X).app (op (terminalProEt X))
  let a := sheafificationAdjunction X.smallEtaleTopology Ab.{u+1}
  have e : a.unit.app ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))) ≫
      (upperConstToPush X).hom = (prRawRestr X).map (constUnit X) := by
    change _ ≫ (sheafToPresheaf _ _).map (upperConstToPush X) = _
    exact (a.homEquiv_unit _ _ (upperConstToPush X)).symm.trans (Equiv.apply_symm_apply _ _)
  exact congr_app e _

theorem crossConst_eq :
    comparisonSheafMap X (crossInt (incl X) P Q).hom =
      (upperInv X).map (constLiftIso X).hom ≫ (upperConstIso X).hom := by
  rw [← upperConstForward_eq,← Adjunction.homEquiv_naturality_left_symm]
  unfold comparisonSheafMap comparisonSheafLift
  congr 1
  change (liftShifyNatIso X).inv.app (intPresheaf P) ≫ _ =
    (liftShifyNatIso X).inv.app (intPresheaf P) ≫
      (constantSheaf X.smallEtaleTopology Ab.{u+1}).map doubledLiftIso.hom ≫ upperConstToPush X
  congr 1
  unfold upperConstToPush
  change _ = (etShifyUpper X).map ((crossInt (incl X) P Q).hom) ≫ _
  exact (sheafificationAdjunction X.smallEtaleTopology Ab.{u+1}).homEquiv_naturality_left_symm
    (Y := (upperPush X).obj (constantGenerator X))
    (crossInt (incl X) P Q).hom ((prRawRestr X).map (constUnit X))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
variable (X : Scheme.{u})
variable (P : X.Etaleᵒᵖ ⥤ Type u) (Q : X.ProEtᵒᵖ ⥤ Type (u+1))
variable (r : ∀ U : X.Etaleᵒᵖ, P.obj U → Q.obj ((incl X).op.obj U))
variable (rn : ∀ {U V : X.Etaleᵒᵖ} (f : U ⟶ V) (p : P.obj U),
      r V (P.map f p) = Q.map ((incl X).op.map f) (r U p))
variable {B : Sheaf X.smallEtaleTopology Ab.{u}} {G : proAb X}
variable (d : (liftEtale X).obj B ⟶ (upperPush X).obj G)
variable (c : Cocycle P B.obj) (c' : Cocycle Q G.obj)
variable (h : ∀ U p q, d.hom.app U (ULift.up (c.val U p q)) =
    c'.val ((incl X).op.obj U) (r U p) (r U q))

include h in theorem crossAugmentation_cocycle :
    (crossAugmentation X P Q r rn).τ₁ ≫ cocycleSheafMap Q (Scheme.ProEt.topology X) G c' =
      (comparisonInv X).map (cocycleSheafMap P X.smallEtaleTopology B c) ≫
        ((upperAdj X).homEquiv _ _).symm d := by
  change comparisonSheafMap X (crossKernel (incl X) P Q r rn) ≫
    ((sheafificationAdjunction (Scheme.ProEt.topology X) Ab.{u+1}).homEquiv _ _).symm
      (cocycleKernelMap c') = _
  rw [comparisonSheafMap_post, crossKernel_cocycle (incl X) r rn d.hom c c' h]
  exact comparisonSheafLift_coeff X (cocycleKernelMap c) d

theorem crossAugmentation_const :
    comparisonConstBack X ≫ (crossAugmentation X P Q r rn).τ₃ =
      𝟙 (constantGenerator X) := by
  change comparisonConstBack X ≫ comparisonSheafMap X (crossInt (incl X) P Q).hom = _
  rw [crossConst_eq,comparisonConstBack,Category.assoc,← Functor.map_comp_assoc]
  simp

include rn h in theorem crossCocycleClass
    (hP : LocallyInhabited P X.smallEtaleTopology)
    (hQ : LocallyInhabited Q (Scheme.ProEt.topology X)) :
    comparisonExtMap X (((upperAdj X).homEquiv _ _).symm d) 1
      (cocycleClass P X.smallEtaleTopology B hP c) =
        cocycleClass Q (Scheme.ProEt.topology X) G hQ c' := by
  let f := crossAugmentation X P Q r rn
  let e := augmentation_shortExact P X.smallEtaleTopology hP
  let e' := augmentation_shortExact Q (Scheme.ProEt.topology X) hQ
  let t := e.map_of_exact (comparisonInv X)
  have en := ShortComplex.ShortExact.extClass_naturality t e' f
  have hc := crossAugmentation_cocycle X P Q r rn d c c' h
  have h₀ := crossAugmentation_const X P Q r rn
  change (((Ext.mk₀ (comparisonConstBack X)).comp
      ((e.extClass.comp (Ext.mk₀ (cocycleSheafMap P X.smallEtaleTopology B c)) (add_zero 1)).mapExactFunctor
        (comparisonInv X)) (zero_add 1)).comp
          (Ext.mk₀ (((upperAdj X).homEquiv _ _).symm d)) (add_zero 1)) =
      e'.extClass.comp (Ext.mk₀ (cocycleSheafMap Q (Scheme.ProEt.topology X) G c')) (add_zero 1)
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero,Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,← hc]
  rw [← Ext.mk₀_comp_mk₀,← Ext.comp_assoc_of_second_deg_zero,en]
  rw [Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀_assoc,h₀,Ext.mk₀_id_comp]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
