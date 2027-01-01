module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# EtaleCechResolution

The augmented Čech complex of genuine free abelian representable étale sheaves is exact for a singleton covering. A geometric stalk identifies its nerve with the split nerve of a surjection; the chain and cochain constructions and section comparison are native. On a noetherian scheme the finite iterated fiber products of compact étale objects remain compact.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 600000

section
open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechNerveFunctoriality
variable {C D : Type*} [Category* C] [Category* D] [HasFiniteLimits C] [HasFiniteLimits D]
  (G : C ⥤ D) [PreservesFiniteLimits G] (f : Arrow C)
abbrev gf := Arrow.mk (G.map f.hom)
abbrev cospan (n : ℕ) := WidePullbackShape.wideCospan f.right (fun _ : Fin (n+1) => f.left) (fun _ => f.hom)
def wideIso (n : ℕ) : G.obj (f.cechNerve.obj (op ⦋n⦌)) ≅ (gf G f).cechNerve.obj (op ⦋n⦌) :=
  preservesLimitIso G (cospan f n) ≪≫ HasLimit.isoOfNatIso
    (WidePullbackShape.diagramIsoWideCospan (cospan f n ⋙ G))
@[reassoc] theorem wideIso_π (n : ℕ) (i : Fin (n+1)) :
    (wideIso G f n).hom ≫ WidePullback.π _ i =
      G.map (WidePullback.π (fun _ : Fin (n+1) => f.hom) i) := by
  simp [wideIso,HasLimit.isoOfNatIso_hom_π,WidePullbackShape.diagramIsoWideCospan,
    WidePullback.π, preservesLimitIso_hom_π]
@[reassoc] theorem wideIso_base (n : ℕ) :
    (wideIso G f n).hom ≫ WidePullback.base _ =
      G.map (WidePullback.base (fun _ : Fin (n+1) => f.hom)) := by
  simp [wideIso,HasLimit.isoOfNatIso_hom_π,WidePullbackShape.diagramIsoWideCospan,
    WidePullback.base,preservesLimitIso_hom_π]
def cechMapIso : f.cechNerve ⋙ G ≅ (gf G f).cechNerve := by
  refine NatIso.ofComponents (fun n => wideIso G f n.unop.len) ?_
  intro a b g
  apply WidePullback.hom_ext
  · intro i
    simp only [Functor.comp_obj,Functor.comp_map,Category.assoc]
    rw [wideIso_π,← G.map_comp]
    simp [Arrow.cechNerve]
    exact (wideIso_π G f a.unop.len (g.unop.toOrderHom i)).symm
  · simp only [Functor.comp_obj,Functor.comp_map,Category.assoc]
    rw [wideIso_base,← G.map_comp]
    simp [Arrow.cechNerve]
    exact (wideIso_base G f a.unop.len).symm
def augmentedCechMapIso :
    ((SimplicialObject.Augmented.whiskering _ _).obj G).obj f.augmentedCechNerve ≅
      (gf G f).augmentedCechNerve := by
  refine Comma.isoMk (cechMapIso G f) (Iso.refl _) ?_
  ext n
  simp [cechMapIso,Arrow.augmentedCechNerve]
  exact wideIso_base G f n.unop.len
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechNerveFunctoriality
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open AlgebraicTopology HomologicalComplex
open scoped Simplicial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStalkExactness
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechNerveFunctoriality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution
abbrev Φ {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) := Scheme.pointSmallEtale s
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
def freeRepFiberIso : freeAbelianRepresentable X ⋙ (Φ s).sheafFiber ≅
    (Φ s).fiber ⋙ AddCommGrpCat.free := by
  let H := (Functor.whiskeringRight X.Etaleᵒᵖ (Type u) Ab.{u}).obj AddCommGrpCat.free
  let S := presheafToSheaf X.smallEtaleTopology Ab.{u}
  let T := (Φ s).sheafFiber (A:=Ab.{u})
  change (yoneda ⋙ H ⋙ S) ⋙ T ≅ _
  exact Functor.associator yoneda (H ⋙ S) T ≪≫
    Functor.isoWhiskerLeft yoneda (Functor.associator H S T) ≪≫
    Functor.isoWhiskerLeft (yoneda) (Functor.isoWhiskerLeft H ((Φ s).presheafToSheafCompSheafFiberIso Ab.{u})) ≪≫
    Functor.isoWhiskerLeft yoneda ((Φ s).presheafFiberCompIso AddCommGrpCat.free) ≪≫
    (Functor.associator yoneda ((Φ s).presheafFiber (A:=Type u)) AddCommGrpCat.free).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (shrinkYonedaIsoYoneda (C:=X.Etale)).symm ((Φ s).presheafFiber (A:=Type u)) ≪≫
        (Φ s).shrinkYonedaCompPresheafFiberIso) AddCommGrpCat.free

variable {U V : X.Etale} (f : V ⟶ U)
abbrev a := Arrow.mk f
abbrev freeCech := ((SimplicialObject.Augmented.whiskering _ _).obj (freeAbelianRepresentable X)).obj (a f).augmentedCechNerve
theorem pointMapSurj (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U) :
    Function.Surjective ((Φ s).fiber.map f) := by
  intro x
  obtain ⟨W,g,hg,w,rfl⟩ := (Φ s).jointly_surjective _ hf x
  obtain ⟨Z,b,c,⟨z⟩,rfl⟩ := hg
  exact ⟨(Φ s).fiber.map b w, by rw [Functor.map_comp]; rfl⟩

def stalkFreeCechExtra (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj ((Φ s).sheafFiber (A:=Ab.{u}))).obj (freeCech f)) := by
  let G := (Φ s).fiber
  let b := gf G (a f)
  let e := augmentedCechMapIso G (a f)
  let pi := (freeRepFiberIso s)
  let q := (((SimplicialObject.Augmented.whiskering _ _).mapIso pi).app (a f).augmentedCechNerve)
  let r := ((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).mapIso e
  let E : ((SimplicialObject.Augmented.whiskering _ _).obj ((Φ s).sheafFiber (A:=Ab.{u}))).obj (freeCech f) ≅
      ((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj b.augmentedCechNerve := q ≪≫ r
  have hs := pointMapSurj s f hf
  let S : SplitEpi b.hom :=
    ⟨TypeCat.ofHom (Function.surjInv hs), by ext x; exact Function.surjInv_eq hs x⟩
  exact (Arrow.AugmentedCechNerve.extraDegeneracy b S |>.map AddCommGrpCat.free).ofIso E.symm

abbrev cechChain := AlternatingFaceMapComplex.obj (freeCech f).left
abbrev cechAug := AlternatingFaceMapComplex.ε.app (freeCech f)
theorem stalkCechQuasiIso (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U) :
    QuasiIso (((Φ s).sheafFiber (A:=Ab.{u})).mapHomologicalComplex (.down ℕ) |>.map (cechAug f)) := by
  let T := (Φ s).sheafFiber (A:=Ab.{u})
  letI : T.Additive := Functor.additive_of_preserves_binary_products _
  let A := freeCech f
  let e := stalkFreeCechExtra s f hf
  let b := (alternatingFaceMapComplexCompMapHomologicalComplexIso T).app A.left
  let j := (singleMapHomologicalComplex T (.down ℕ) 0).app A.right
  have eqn : (T.mapHomologicalComplex _).map (cechAug f) ≫ j.hom =
      b.hom ≫ e.homotopyEquiv.hom := by
    apply HomologicalComplex.to_single_hom_ext
    simp [b,j,SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv]
    simp [T]
    first | rfl | cat_disch
  have h : QuasiIso (b.hom ≫ e.homotopyEquiv.hom) := inferInstance
  rw [← eqn] at h
  exact quasiIso_of_comp_right (hφφ' := h)

theorem cechAug_quasiIso (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U) :
    QuasiIso (cechAug f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms Ab.{u}).isIso_iff]
  rintro ⟨Φ',⟨p⟩⟩
  let z := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
    ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  let E := (Φ z).sheafFiber (A:=Ab.{u})
  let g := (E.mapHomologicalComplex (.down ℕ)).map (cechAug f)
  let a := (cechChain f).sc n |>.mapHomologyIso E
  let b := ((ChainComplex.single₀ (Sheaf X.smallEtaleTopology Ab.{u})).obj (freeCech f).right).sc n |>.mapHomologyIso E
  have : QuasiIso g := stalkCechQuasiIso z f hf
  have : IsIso (homologyMap g n) := (quasiIsoAt_iff_isIso_homologyMap g n).mp inferInstance
  have hn : homologyMap g n ≫ b.hom = a.hom ≫ E.map (homologyMap (cechAug f) n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map (cechAug f)) E
  have : IsIso (a.hom ≫ E.map (homologyMap (cechAug f) n)) := hn ▸ inferInstance
  exact IsIso.of_isIso_comp_left a.hom (E.map (homologyMap (cechAug f) n))
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open AlgebraicTopology HomologicalComplex
open scoped Simplicial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains
variable {X : Scheme.{u}} {U V : X.Etale} (f : V ⟶ U)
abbrev nerve (n : ℕ) := (a f).cechNerve.obj (op ⦋n⦌)
abbrev CechCochain (F : Sheaf X.smallEtaleTopology Ab.{u}) :=
    ((preadditiveYoneda.obj F).mapHomologicalComplex (.up ℕ)).obj (cechChain f).op
def cechSectionsEquiv (F : Sheaf X.smallEtaleTopology Ab.{u}) (n : ℕ) :
    (CechCochain f F).X n ≃+ F.obj.obj (op (nerve f n)) :=
  freeRepHomAddEquiv (nerve f n) F
def cechCochainMap {F G : Sheaf X.smallEtaleTopology Ab.{u}} (g : F ⟶ G) :
    CechCochain f F ⟶ CechCochain f G :=
  (NatTrans.mapHomologicalComplex (preadditiveYoneda.map g) (.up ℕ)).app (cechChain f).op
theorem cechCochainMap_apply {F G : Sheaf X.smallEtaleTopology Ab.{u}} (g : F ⟶ G)
    (n : ℕ) (x : (CechCochain f F).X n) :
    (cechCochainMap f g).f n x = x ≫ g := rfl
theorem cechSectionsEquiv_natural {F G : Sheaf X.smallEtaleTopology Ab.{u}} (g : F ⟶ G)
    (n : ℕ) (x : (CechCochain f F).X n) :
    cechSectionsEquiv f G n ((cechCochainMap f g).f n x) =
      g.hom.app (op (nerve f n)) (cechSectionsEquiv f F n x) :=
  freeRepHomAddEquiv_natural (F:=F) (G:=G) (nerve f n) g x
theorem cechDiff_apply (F : Sheaf X.smallEtaleTopology Ab.{u}) (n m : ℕ)
    (x : (CechCochain f F).X n) :
    (CechCochain f F).d n m x = (cechChain f).d m n ≫ x := rfl

theorem injCechAcyclic (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U)
    (I : Sheaf X.smallEtaleTopology Ab.{u}) [Injective I] (n : ℕ) :
    (CechCochain f I).ExactAt (n+1) := by
  letI := cechAug_quasiIso f hf
  let E := preadditiveYoneda.obj I
  letI : E.PreservesEpimorphisms := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).1 inferInstance
  letI : E.PreservesHomology := E.preservesHomology_of_preservesEpis_and_kernels
  have hC : (cechChain f).ExactAt (n+1) :=
    (exactAt_iff_of_quasiIsoAt (cechAug f) (n+1)).2 (exactAt_single_obj _ _ _ _ (by simp))
  have hOp : (cechChain f).op.ExactAt (n+1) := (exactAt_op_iff _).2 hC
  rw [exactAt_iff] at hOp ⊢
  exact hOp.map E

def augShortComplex : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}) :=
  ShortComplex.mk ((cechChain f).d 1 0) ((cechAug f).f 0) (by
    exact ((cechAug f).comm 1 0).symm.trans (by simp))

theorem augShortComplex_exact_epi (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U) :
    (augShortComplex f).Exact ∧ Epi (augShortComplex f).g := by
  letI := cechAug_quasiIso f hf
  have h : QuasiIsoAt (cechAug f) 0 := inferInstance
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros'] at h
  · exact h
  all_goals rfl

theorem cechDegreeZeroGlue (hf : Sieve.ofArrows (fun _ : PUnit => V) (fun _ => f) ∈ X.smallEtaleTopology U)
    (F : Sheaf X.smallEtaleTopology Ab.{u}) (y : (CechCochain f F).X 0)
    (hy : (CechCochain f F).d 0 1 y = 0) :
    ∃ z : (freeAbelianRepresentable X).obj U ⟶ F, (cechAug f).f 0 ≫ z = y := by
  have h := augShortComplex_exact_epi f hf
  letI := h.2
  let L := h.1.gIsCokernel
  let c := CokernelCofork.ofπ y hy
  refine ⟨L.desc c,?_⟩
  exact L.fac c WalkingParallelPair.one

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open scoped Simplicial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechResolution TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechNerveFunctoriality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechNerveCompact
variable (S : Scheme.{u})
abbrev quasiCompactOverProperty : ObjectProperty (Over S) :=
  (show MorphismProperty Scheme.{u} from @QuasiCompact).overObj
local instance closedQCProducts : (quasiCompactOverProperty S).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro W ⟨L⟩
    let e := diagramIsoPair L.diag
    let c : BinaryFan (L.diag.obj ⟨WalkingPair.left⟩) (L.diag.obj ⟨WalkingPair.right⟩) :=
      (Cone.postcompose e.hom).obj (Cone.mk W L.π)
    let h := (IsLimit.postcomposeHomEquiv e _).2 L.isLimit
    let hp := Over.isPullback_of_binaryFan_isLimit c h
    letI : QuasiCompact (L.diag.obj ⟨WalkingPair.left⟩).hom := L.prop_diag_obj _
    letI : QuasiCompact (L.diag.obj ⟨WalkingPair.right⟩).hom := L.prop_diag_obj _
    letI : QuasiCompact c.fst.left := MorphismProperty.of_isPullback (P:=@QuasiCompact) hp.flip inferInstance
    change QuasiCompact c.pt.hom
    rw [← Over.w c.fst]
    infer_instance

local instance closedQCFiniteProducts : (quasiCompactOverProperty S).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

theorem wideBaseQuasiCompact {ι : Type} [Finite ι] (V : ι → Scheme.{u})
    (f : ∀ i, V i ⟶ S) [∀ i, QuasiCompact (f i)] :
    QuasiCompact (WidePullback.base (B:=S) (objs:=V) f) := by
  let D := Discrete.functor (fun i => Over.mk (f i))
  let e := Over.ConstructProducts.conesEquiv S D
  let c := e.functor.obj (limit.cone (WidePullbackShape.wideCospan S V f))
  let hc := IsLimit.ofRightAdjoint e.symm.toAdjunction (limit.isLimit (WidePullbackShape.wideCospan S V f))
  exact (quasiCompactOverProperty S).prop_of_isLimit hc (fun i => inferInstanceAs (QuasiCompact (f i.as)))

variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {U V : X.Etale}
    (f : V ⟶ U) [CompactSpace U.left] [CompactSpace V.left]
theorem nerveCompact (n : ℕ) : CompactSpace (TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains.nerve f n).left := by
  let i : V.left ⟶ X := V.hom
  letI : LocallyOfFiniteType i := inferInstanceAs (LocallyOfFiniteType V.hom)
  letI : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian i
  letI : _root_.AlgebraicGeometry.IsNoetherian V.left := ⟨⟩
  letI : QuasiCompact f.left := inferInstance
  let G := Scheme.Etale.forget X ⋙ Over.forget X
  let D := cospan (a f) n
  let e : (TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechCochains.nerve f n).left ≅ widePullback U.left
      (fun _ : Fin (n+1) => V.left) (fun _ => f.left) :=
    preservesLimitIso G D ≪≫ HasLimit.isoOfNatIso (WidePullbackShape.diagramIsoWideCospan (D ⋙ G))
  letI : QuasiCompact (WidePullback.base (B:=U.left) (objs:=fun _ : Fin (n+1) => V.left) (fun _ => f.left)) :=
    wideBaseQuasiCompact U.left _ _
  let W : Scheme.{u} := widePullback U.left (fun _ : Fin (n+1) => V.left) (fun _ => f.left)
  letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace
    (WidePullback.base (B:=U.left) (objs:=fun _ : Fin (n+1) => V.left) (fun _ => f.left))
  exact Function.Surjective.compactSpace e.inv.continuous e.inv.surjective
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCechNerveCompact
end
