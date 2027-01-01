module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtalePullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeRootsOfUnity

/-!
# Comparison for the genuine finite roots-of-unity sheaves

The universal property of the relative finite étale scheme proves that
the actual adjoint morphism on the root coefficient is an isomorphism.
To respect the abelian group structure, inverse transposition is proved
on arbitrary coefficient sheaves using the genuine universal pair of
roots. This identifies the actual site inverse image, rather than just
two abstractly isomorphic section groups.
-/

@[expose] public section
open CategoryTheory Limits Opposite MorphismProperty _root_.AlgebraicGeometry Abelian
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
open RelativeRootsOfUnity

variable (X : Scheme.{u}) (n : ℕ)
abbrev evalPro (U : X.ProEtᵒᵖ) :=
  sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u+1} ⋙ (evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U

def muSectionFromRoot (U : X.ProEtᵒᵖ) (ζ : rootsOfUnity n Γ(U.unop.left,⊤)) :
    (muProEtaleSheaf X n).obj.obj U := by
  let f := (evalPro X U).map (gmProEtalePower X n)
  let z : f.hom.ker := ⟨ULift.up (Additive.ofMul ζ.val), by
    change (gmProEtalePower X n).hom.app U _ = 0
    rw [gmProEtalePower_app]
    change ULift.up (Additive.ofMul (ζ.val ^ n)) = (0 : ULift.{u+1} (Additive (Γ(U.unop.left,⊤)ˣ)))
    rw [(mem_rootsOfUnity n _).mp ζ.prop]
    rfl⟩
  exact (PreservesKernel.iso (evalPro X U) (gmProEtalePower X n)).inv
    ((AddCommGrpCat.kernelIsoKer f).inv z)

theorem muSectionFromRoot_spec (U : X.ProEtᵒᵖ) (ζ : rootsOfUnity n Γ(U.unop.left,⊤)) :
    (muProEtaleInclusion X n).hom.app U (muSectionFromRoot X n U ζ) =
      ULift.up (Additive.ofMul ζ.val) := by
  let f := (evalPro X U).map (gmProEtalePower X n)
  have e : (AddCommGrpCat.kernelIsoKer f).inv ≫
      (PreservesKernel.iso (evalPro X U) (gmProEtalePower X n)).inv ≫
        (evalPro X U).map (muProEtaleInclusion X n) = AddCommGrpCat.ofHom f.hom.ker.subtype := by
    rw [PreservesKernel.iso_inv_ι,AddCommGrpCat.kernelIsoKer_inv_comp_ι]
  let z : f.hom.ker := ⟨ULift.up (Additive.ofMul ζ.val), by
    change (gmProEtalePower X n).hom.app U _ = 0
    rw [gmProEtalePower_app]
    change ULift.up (Additive.ofMul (ζ.val ^ n)) = (0 : ULift.{u+1} (Additive (Γ(U.unop.left,⊤)ˣ)))
    rw [(mem_rootsOfUnity n _).mp ζ.prop]
    rfl⟩
  exact ConcreteCategory.congr_hom e z

@[simp] theorem muSectionFromRoot_root (U : X.ProEtᵒᵖ) (ζ : rootsOfUnity n Γ(U.unop.left,⊤)) :
    muProEtaleRoot X n U (muSectionFromRoot X n U ζ) = ζ := by
  apply Subtype.ext
  exact congrArg (fun z : ULift.{u+1} (Additive (Γ(U.unop.left,⊤)ˣ)) => Additive.toMul z.down)
    (muSectionFromRoot_spec X n U ζ)

@[simp] theorem muRoot_fromSection (U : X.ProEtᵒᵖ) (a : (muProEtaleSheaf X n).obj.obj U) :
    muSectionFromRoot X n U (muProEtaleRoot X n U a) = a := by
  apply muProEtaleRoot_injective
  simp only [muSectionFromRoot_root]

theorem muRoot_add (U : X.ProEtᵒᵖ) (a b : (muProEtaleSheaf X n).obj.obj U) :
    muProEtaleRoot X n U (a+b) = muProEtaleRoot X n U a * muProEtaleRoot X n U b := by
  apply Subtype.ext
  exact congrArg (fun z : ULift.{u+1} (Additive (Γ(U.unop.left,⊤)ˣ)) =>
    Additive.toMul z.down) (_root_.map_add ((muProEtaleInclusion X n).hom.app U).hom a b)

instance upperPush_additive : (upperPush X).Additive :=
  Functor.additive_of_preserves_binary_products _

def muUnit : (liftEtale X).obj (muSheaf X n) ⟶ (upperPush X).obj (muProEtaleSheaf X n) :=
  kernel.lift ((upperPush X).map (gmProEtalePower X n))
    ((liftEtale X).map (muToGm X n) ≫ gmUnit X) (by
      have H : (liftEtale X).map (gmPowHom X n) ≫ gmUnit X =
          gmUnit X ≫ (upperPush X).map (gmProEtalePower X n) := by
        change (liftEtale X).map (n • 𝟙 (gmSheaf X)) ≫ gmUnit X =
          gmUnit X ≫ (upperPush X).map (n • 𝟙 (gmProEtaleSheaf X))
        rw [Functor.map_nsmul,Functor.map_nsmul,CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,Preadditive.comp_nsmul,
          Category.id_comp,Category.comp_id]
      rw [Category.assoc,← H,← Category.assoc,← Functor.map_comp,muToGm_comp_gmPowHom,
        Functor.map_zero,zero_comp]) ≫
    (PreservesKernel.iso (upperPush X) (gmProEtalePower X n)).inv

theorem muUnit_incl :
    muUnit X n ≫ (upperPush X).map (muProEtaleInclusion X n) =
      (liftEtale X).map (muToGm X n) ≫ gmUnit X := by
  rw [muUnit,Category.assoc,PreservesKernel.iso_inv_ι,kernel.lift_ι]

theorem muUnit_root (U : X.Etaleᵒᵖ) (a : ((liftEtale X).obj (muSheaf X n)).obj.obj U) :
    muProEtaleRoot X n ((incl X).op.obj U) ((muUnit X n).hom.app U a) = Additive.toMul a.down := by
  apply Subtype.ext
  exact congrArg (fun k : (liftEtale X).obj (muSheaf X n) ⟶ (upperPush X).obj (gmProEtaleSheaf X) =>
    Additive.toMul ((k.hom.app U a).down)) (muUnit_incl X n)

theorem muUnit_adjoint :
    ((upperAdj X).homEquiv _ _).symm (muUnit X n) = muForward X n := by
  apply (cancel_mono (muProEtaleInclusion X n)).mp
  rw [← Adjunction.homEquiv_naturality_right_symm,muUnit_incl,Adjunction.homEquiv_naturality_left_symm]
  exact (kernel.lift_ι _ _ _).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison


namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
open RelativeRootsOfUnity

variable (X : Scheme.{u}) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(X,⊤)))

abbrev E := rootObject X n hn hu

def rootArrow (Q : X.ProEt) (z : rootsOfUnity n Γ(Q.left,⊤)) :
    Q ⟶ (incl X).obj (E X n hn hu) :=
  MorphismProperty.Over.homMk (rootMap X n hn hu Q.hom z) (rootMap_projection X n hn hu Q.hom z)

theorem rootArrow_root (Q : X.ProEt) (z : rootsOfUnity n Γ(Q.left,⊤)) :
    restrictRootsOfUnity (rootArrow X n hn hu Q z).left.appTop.hom n (universalRoot X n hn hu) = z :=
  rootMap_evaluation X n hn hu Q.hom z

theorem rootArrow_natural {Q R : X.ProEt} (f : Q ⟶ R)
    (z : rootsOfUnity n Γ(R.left,⊤)) :
    f ≫ rootArrow X n hn hu R z =
      rootArrow X n hn hu Q (restrictRootsOfUnity f.left.appTop.hom n z) := by
  apply (Scheme.ProEt.forget X ⋙ Over.forget X).map_injective
  change f.left ≫ rootMap X n hn hu R.hom z = _
  apply rootMap_unique X n hn hu
  · rw [Category.assoc, rootMap_projection, MorphismProperty.Over.w f]
  · rw [Scheme.Hom.comp_appTop]
    change restrictRootsOfUnity ((rootMap X n hn hu R.hom z).appTop ≫ f.left.appTop).hom n _ = _
    have E := rootMap_evaluation X n hn hu R.hom z
    apply Subtype.ext
    apply Units.ext
    exact congrArg (fun a : rootsOfUnity n Γ(R.left,⊤) => f.left.appTop.hom (a.val : Γ(R.left,⊤))) E

def rootEtaleArrow (Q : X.Etale) (z : rootsOfUnity n Γ(Q.left,⊤)) :
    Q ⟶ E X n hn hu :=
  MorphismProperty.Over.homMk (rootMap X n hn hu Q.hom z) (rootMap_projection X n hn hu Q.hom z)

theorem muUnit_fromRoot (Q : X.Etale) (z : rootsOfUnity n Γ(Q.left,⊤)) :
    (muUnit X n).hom.app (op Q) (ULift.up (Additive.ofMul z)) =
      muSectionFromRoot X n (op ((incl X).obj Q)) z := by
  apply muProEtaleRoot_injective
  rw [muUnit_root]
  exact (muSectionFromRoot_root X n (op ((incl X).obj Q)) z).symm

variable {G : proAb X} (b : (liftEtale X).obj (muSheaf X n) ⟶ (upperPush X).obj G)

def extensionValue (Q : X.ProEt) (z : rootsOfUnity n Γ(Q.left,⊤)) : G.obj.obj (op Q) :=
  G.obj.map (rootArrow X n hn hu Q z).op
    (b.hom.app (op (E X n hn hu)) (ULift.up (Additive.ofMul (universalRoot X n hn hu))))

theorem extensionValue_natural {Q R : X.ProEt} (f : Q ⟶ R) (z : rootsOfUnity n Γ(R.left,⊤)) :
    G.obj.map f.op (extensionValue X n hn hu b R z) =
      extensionValue X n hn hu b Q (restrictRootsOfUnity f.left.appTop.hom n z) := by
  unfold extensionValue
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, rootArrow_natural]

theorem extensionValue_etale (Q : X.Etale) (z : rootsOfUnity n Γ(Q.left,⊤)) :
    extensionValue X n hn hu b ((incl X).obj Q) z =
      b.hom.app (op Q) (ULift.up (Additive.ofMul z)) := by
  let f := rootEtaleArrow X n hn hu Q z
  have e := (NatTrans.naturality_apply b.hom f.op (ULift.up (Additive.ofMul (universalRoot X n hn hu)))).symm
  change G.obj.map ((incl X).map f).op
    (b.hom.app (op (E X n hn hu)) (ULift.up (Additive.ofMul (universalRoot X n hn hu)))) =
    b.hom.app (op Q) (ULift.up (Additive.ofMul (restrictRootsOfUnity f.left.appTop.hom n
      (universalRoot X n hn hu)))) at e
  rw [show restrictRootsOfUnity f.left.appTop.hom n (universalRoot X n hn hu) = z from
    rootMap_evaluation X n hn hu Q.hom z] at e
  exact e

abbrev pairProjection := rootProjection X n hn hu
abbrev pairObj : X.Etale := Scheme.Etale.mk
  (pullback.fst (pairProjection X n hn hu) (pairProjection X n hn hu) ≫ pairProjection X n hn hu)

def pairFst : pairObj X n hn hu ⟶ E X n hn hu :=
  MorphismProperty.Over.homMk (pullback.fst _ _) rfl

def pairSnd : pairObj X n hn hu ⟶ E X n hn hu :=
  MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm

def rootPairArrow (Q : X.ProEt) (z w : rootsOfUnity n Γ(Q.left,⊤)) :
    Q ⟶ (incl X).obj (pairObj X n hn hu) :=
  MorphismProperty.Over.homMk
    (pullback.lift (rootArrow X n hn hu Q z).left (rootArrow X n hn hu Q w).left
      ((rootMap_projection X n hn hu Q.hom z).trans (rootMap_projection X n hn hu Q.hom w).symm)) (by
      change _ ≫ (pullback.fst (pairProjection X n hn hu) (pairProjection X n hn hu) ≫
        pairProjection X n hn hu) = _
      rw [← Category.assoc,pullback.lift_fst]
      exact rootMap_projection X n hn hu Q.hom z)

theorem rootPairArrow_fst (Q : X.ProEt) (z w : rootsOfUnity n Γ(Q.left,⊤)) :
    rootPairArrow X n hn hu Q z w ≫ (incl X).map (pairFst X n hn hu) =
      rootArrow X n hn hu Q z := by
  apply (Scheme.ProEt.forget X ⋙ Over.forget X).map_injective
  change (rootPairArrow X n hn hu Q z w).left ≫ (pairFst X n hn hu).left = _
  exact pullback.lift_fst _ _ _

theorem rootPairArrow_snd (Q : X.ProEt) (z w : rootsOfUnity n Γ(Q.left,⊤)) :
    rootPairArrow X n hn hu Q z w ≫ (incl X).map (pairSnd X n hn hu) =
      rootArrow X n hn hu Q w := by
  apply (Scheme.ProEt.forget X ⋙ Over.forget X).map_injective
  change (rootPairArrow X n hn hu Q z w).left ≫ (pairSnd X n hn hu).left = _
  exact pullback.lift_snd _ _ _

theorem extensionValue_mul (Q : X.ProEt) (z w : rootsOfUnity n Γ(Q.left,⊤)) :
    extensionValue X n hn hu b Q (z*w) = extensionValue X n hn hu b Q z + extensionValue X n hn hu b Q w := by
  let P := pairObj X n hn hu
  let t := rootPairArrow X n hn hu Q z w
  let z₀ := restrictRootsOfUnity (pairFst X n hn hu).left.appTop.hom n (universalRoot X n hn hu)
  let w₀ := restrictRootsOfUnity (pairSnd X n hn hu).left.appTop.hom n (universalRoot X n hn hu)
  have hz : restrictRootsOfUnity t.left.appTop.hom n z₀ = z := by
    have e := rootPairArrow_fst X n hn hu Q z w
    have h := congrArg (fun k : Q ⟶ (incl X).obj (E X n hn hu) => k.left) e
    change t.left ≫ (pairFst X n hn hu).left = (rootArrow X n hn hu Q z).left at h
    have e' := rootArrow_root X n hn hu Q z
    rw [← h,Scheme.Hom.comp_appTop] at e'
    exact e'
  have hw : restrictRootsOfUnity t.left.appTop.hom n w₀ = w := by
    have e := rootPairArrow_snd X n hn hu Q z w
    have h := congrArg (fun k : Q ⟶ (incl X).obj (E X n hn hu) => k.left) e
    change t.left ≫ (pairSnd X n hn hu).left = (rootArrow X n hn hu Q w).left at h
    have e' := rootArrow_root X n hn hu Q w
    rw [← h,Scheme.Hom.comp_appTop] at e'
    exact e'
  have hzw : restrictRootsOfUnity t.left.appTop.hom n (z₀*w₀) = z*w := by
    rw [map_mul,hz,hw]
  rw [← hzw,← hz,← hw,← extensionValue_natural X n hn hu b t,
    ← extensionValue_natural X n hn hu b t,← extensionValue_natural X n hn hu b t,
      extensionValue_etale,extensionValue_etale,extensionValue_etale]
  change G.obj.map t.op (b.hom.app (op P) (ULift.up (Additive.ofMul (z₀*w₀)))) =
    G.obj.map t.op (b.hom.app (op P) (ULift.up (Additive.ofMul z₀))) +
      G.obj.map t.op (b.hom.app (op P) (ULift.up (Additive.ofMul w₀)))
  change G.obj.map t.op (b.hom.app (op P) (ULift.up (Additive.ofMul z₀) + ULift.up (Additive.ofMul w₀))) = _
  rw [_root_.map_add,_root_.map_add]
  rfl

def extendMuHom : muProEtaleSheaf X n ⟶ G :=
  ⟨{
    app := fun U => AddCommGrpCat.ofHom
      { toFun := fun a => extensionValue X n hn hu b U.unop (muProEtaleRoot X n U a)
        map_zero' := by
          have H := extensionValue_mul X n hn hu b U.unop
            (muProEtaleRoot X n U 0) (muProEtaleRoot X n U 0)
          rw [← muRoot_add,zero_add] at H
          exact add_right_cancel (H.symm.trans (zero_add _).symm)
        map_add' := fun a b' => by rw [muRoot_add,extensionValue_mul] }
    naturality := by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      change extensionValue X n hn hu b V.unop (muProEtaleRoot X n V ((muProEtaleSheaf X n).obj.map f a)) =
        G.obj.map f (extensionValue X n hn hu b U.unop (muProEtaleRoot X n U a))
      rw [muProEtaleRoot_restrict]
      exact (extensionValue_natural X n hn hu b f.unop _).symm
  }⟩

theorem extendMuHom_restrict :
    muUnit X n ≫ (upperPush X).map (extendMuHom X n hn hu b) = b := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  change extensionValue X n hn hu b ((incl X).obj U.unop)
    (muProEtaleRoot X n ((incl X).op.obj U) ((muUnit X n).hom.app U a)) = b.hom.app U a
  rw [muUnit_root,extensionValue_etale]
  rfl

theorem restrictMuHom_extend (g : muProEtaleSheaf X n ⟶ G) :
    extendMuHom X n hn hu (muUnit X n ≫ (upperPush X).map g) = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  let z := muProEtaleRoot X n U a
  let f := rootArrow X n hn hu U.unop z
  change G.obj.map f.op (g.hom.app (op ((incl X).obj (E X n hn hu)))
    ((muUnit X n).hom.app (op (E X n hn hu)) (ULift.up (Additive.ofMul (universalRoot X n hn hu))))) =
      g.hom.app U a
  rw [muUnit_fromRoot,← NatTrans.naturality_apply]
  congr 1
  apply muProEtaleRoot_injective
  rw [muProEtaleRoot_restrict,muSectionFromRoot_root]
  exact rootArrow_root X n hn hu U.unop z

include hn hu in theorem muForward_isIso : IsIso (muForward X n) := by
  apply isIso_of_coyoneda_map_bijective
  intro G
  change Function.Bijective (fun g : muProEtaleSheaf X n ⟶ G => muForward X n ≫ g)
  have he (g : muProEtaleSheaf X n ⟶ G) :
      ((upperAdj X).homEquiv _ _) (muForward X n ≫ g) = muUnit X n ≫ (upperPush X).map g := by
    rw [← muUnit_adjoint, Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]
  constructor
  · intro a b h
    have h' := congrArg ((upperAdj X).homEquiv _ _) h
    rw [he,he] at h'
    exact (restrictMuHom_extend X n hn hu a).symm.trans
      ((congrArg (extendMuHom X n hn hu) h').trans (restrictMuHom_extend X n hn hu b))
  · intro c
    let d := ((upperAdj X).homEquiv _ _) c
    refine ⟨extendMuHom X n hn hu d,?_⟩
    apply ((upperAdj X).homEquiv _ _).injective
    rw [he,extendMuHom_restrict]

/-- The genuine inverse image of the small étale finite root coefficient
sheaf is the actual root kernel on the small pro-étale site. -/
def muCoefficientIso : (comparisonInv X).obj (muSheaf X n) ≅ muProEtaleSheaf X n :=
  letI := muForward_isIso X n hn hu
  asIso (muForward X n)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison
