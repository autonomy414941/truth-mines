module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionDirectImage
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
/-!
# Separated étale extension and direct image

The graph of a lift of an étale neighborhood into a separated étale
scheme is open and closed in the corresponding pullback. Extension
by zero on that graph defines the canonical comparison from extension
by zero to ordinary direct image (Stacks Project, Lemma 59.70.6).
We verify its two geometric germ formulas, including vanishing at
every other lifted point. All constructions use the actual small
étale sites and sheafification.
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSeparatedShriekDirect
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {ι : Type u} {Z : X.Etale} (V : ι → X.Etale)
    (j : ∀ i, V i ⟶ Z)
    (e : (∐ fun i => (V i).left) ≅ Z.left)
    (he : ∀ i, Sigma.ι (fun i => (V i).left) i ≫ e.hom = (j i).left)
    (F : Sheaf X.smallEtaleTopology Ab.{u})

include he in
theorem cover : Sieve.ofArrows V j ∈ X.smallEtaleTopology Z := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  intro z
  let w := e.inv z
  obtain ⟨⟨i,x⟩,hx⟩ := (sigmaMk (fun i => (V i).left)).surjective w
  rw [sigmaMk_mk] at hx
  refine Set.mem_iUnion.2 ⟨i, x, ?_⟩
  rw [← he i]
  change e.hom (Sigma.ι (fun i => (V i).left) i x) = z
  rw [hx]
  exact congrArg (fun k : Z.left ⟶ Z.left => k z) e.inv_hom_id

include he in
theorem splitSections_existsUnique (x : ∀ i, F.obj.obj (op (V i))) :
    ∃! t : F.obj.obj (op Z), ∀ i, F.obj.map (j i).op t = x i := by
  let P := F.obj ⋙ forget Ab.{u}
  let F' : Sheaf X.smallEtaleTopology (Type u) :=
    ⟨P, Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology F.obj (forget Ab.{u}) F.2⟩
  have hF_type : Presieve.IsSheaf X.smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ _).1 F'.property
  have hsf := hF_type _ (cover V j e he)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hsf
  exact hsf x (by
    intro i k Q a b hab
    have hab' : a.left ≫ (j i).left = b.left ≫ (j k).left :=
      congrArg (fun z : Q ⟶ Z => z.left) hab
    rw [← he i, ← he k, ← Category.assoc, ← Category.assoc] at hab'
    have h := (cancel_mono e.hom).1 hab'
    by_cases h' : i = k
    · subst k
      have hab'' : a = b := MorphismProperty.Over.Hom.ext ((cancel_mono (Sigma.ι (fun i => (V i).left) i)).1 h)
      rw [hab'']
    · letI : IsEmpty Q.left := isEmpty_of_commSq_sigmaι_of_ne
        (g := fun i => (V i).left) (⟨h⟩ : CommSq a.left b.left
          (Sigma.ι (fun i => (V i).left) i) (Sigma.ι (fun i => (V i).left) k)) h'
      letI : Unique (F'.obj.obj (op Q)) := Types.isTerminalEquivUnique _ (etaleEmptyValue F')
      exact Subsingleton.elim _ _)

def splitSectionsEquiv : (F.obj.obj (op Z) : Type u) ≃+ (∀ i, F.obj.obj (op (V i))) where
  toFun t i := F.obj.map (j i).op t
  invFun x := (splitSections_existsUnique V j e he F x).choose
  left_inv t := by
    have h := (splitSections_existsUnique V j e he F (fun i => F.obj.map (j i).op t)).choose_spec.2 t (fun _ => rfl)
    exact h.symm
  right_inv x := funext (splitSections_existsUnique V j e he F x).choose_spec.1
  map_add' _ _ := by ext; exact map_add _ _ _

section Clopen
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
variable {W : X.Etale} (a : W ⟶ Z) [IsOpenImmersion a.left] [IsClosedImmersion a.left]
abbrev compPart : X.Etale := Scheme.Etale.mk ((openComplement a.left).ι ≫ Z.hom)
abbrev compArrow : compPart a ⟶ Z := MorphismProperty.Over.homMk (openComplement a.left).ι rfl

def parts : ULift.{u} Bool → X.Etale
  | ⟨false⟩ => W
  | ⟨true⟩ => compPart a

def partArrows : ∀ b : ULift.{u} Bool, parts a b ⟶ Z
  | ⟨false⟩ => a
  | ⟨true⟩ => compArrow a

def partitionIso : (∐ fun b => (parts a b).left) ≅ Z.left := by
  let m := Sigma.desc (fun b => (partArrows a b).left)
  letI : ∀ b, IsOpenImmersion (partArrows a b).left := fun ⟨b⟩ => by
    cases b <;> dsimp [partArrows] <;> infer_instance
  have hm : IsOpenImmersion m := isOpenImmersion_sigmaDesc (fun b => (parts a b).left) (fun b => (partArrows a b).left) (by
    rintro ⟨i⟩ ⟨k⟩ hik
    cases i <;> cases k
    · exact (hik rfl).elim
    · change Disjoint (Set.range a.left) (Set.range (openComplement a.left).ι)
      rw [Scheme.Opens.range_ι]
      exact Set.disjoint_left.2 (fun _ h₁ h₂ => h₂ h₁)
    · change Disjoint (Set.range (openComplement a.left).ι) (Set.range a.left)
      rw [Scheme.Opens.range_ι]
      exact Set.disjoint_left.2 (fun _ h₁ h₂ => h₁ h₂)
    · exact (hik rfl).elim)
  have hs : Surjective m := by
    constructor
    intro z
    by_cases h : z ∈ Set.range a.left
    · obtain ⟨x,hx⟩ := h
      refine ⟨Sigma.ι (fun b => (parts a b).left) (ULift.up false) x, ?_⟩
      change (Sigma.ι _ (ULift.up false) ≫ m) x = z
      rw [Sigma.ι_comp_desc]; exact hx
    · have h' : z ∈ Set.range (openComplement a.left).ι := by
        rw [Scheme.Opens.range_ι]; exact h
      obtain ⟨x,hx⟩ := h'
      refine ⟨Sigma.ι (fun b => (parts a b).left) (ULift.up true) x, ?_⟩
      change (Sigma.ι _ (ULift.up true) ≫ m) x = z
      rw [Sigma.ι_comp_desc]; exact hx
  have : IsIso m := (isIso_iff_isOpenImmersion_and_surjective m).2 ⟨hm,hs⟩
  exact asIso m

theorem partitionIso_ι (b : ULift.{u} Bool) :
    Sigma.ι (fun k => (parts a k).left) b ≫ (partitionIso a).hom = (partArrows a b).left :=
  by change Sigma.ι (fun k => (parts a k).left) b ≫ Sigma.desc (fun k => (partArrows a k).left) = _; simp

def extendClopen (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (F.obj.obj (op W) : Type u) →+ F.obj.obj (op Z) :=
  let E := splitSectionsEquiv (parts a) (partArrows a) (partitionIso a) (partitionIso_ι a) F
  E.symm.toAddMonoidHom.comp
    { toFun := fun x b => match b with | ⟨false⟩ => x | ⟨true⟩ => 0
      map_zero' := by funext b; obtain ⟨b⟩ := b; cases b <;> rfl
      map_add' := by intro x y; funext b; obtain ⟨b⟩ := b; cases b <;> simp }
theorem extendClopen_restrict (F : Sheaf X.smallEtaleTopology Ab.{u}) (x : F.obj.obj (op W)) :
    F.obj.map a.op (extendClopen a F x) = x := by
  let E := splitSectionsEquiv (parts a) (partArrows a) (partitionIso a) (partitionIso_ι a) F
  let y : ∀ b, F.obj.obj (op (parts a b)) := fun b => match b with | ⟨false⟩ => x | ⟨true⟩ => 0
  exact congrFun (E.apply_symm_apply y) (ULift.up false)

theorem extendClopen_complement (F : Sheaf X.smallEtaleTopology Ab.{u}) (x : F.obj.obj (op W)) :
    F.obj.map (compArrow a).op (extendClopen a F x) = 0 := by
  let E := splitSectionsEquiv (parts a) (partArrows a) (partitionIso a) (partitionIso_ι a) F
  let y : ∀ b, F.obj.obj (op (parts a b)) := fun b => match b with | ⟨false⟩ => x | ⟨true⟩ => 0
  exact congrFun (E.apply_symm_apply y) (ULift.up true)

theorem clopen_ext (F : Sheaf X.smallEtaleTopology Ab.{u}) {x y : F.obj.obj (op Z)}
    (h₁ : F.obj.map a.op x = F.obj.map a.op y)
    (h₂ : F.obj.map (compArrow a).op x = F.obj.map (compArrow a).op y) : x = y := by
  apply (splitSectionsEquiv (parts a) (partArrows a) (partitionIso a) (partitionIso_ι a) F).injective
  funext b
  obtain ⟨b⟩ := b
  cases b
  · exact h₁
  · exact h₂
end Clopen

section Graph
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f]
variable {V W : X.Etale} (φ : V ⟶ Scheme.Etale.mk f)

abbrev sliceObj := Scheme.Etale.mk φ.left
def graphArrow : sliceObj f φ ⟶ (etaleBase f).obj V :=
  MorphismProperty.Over.homMk
    (pullback.lift (𝟙 _) φ.left (by simpa using (MorphismProperty.Over.w φ).symm))
    (by simp [etaleBase])

@[simp,reassoc] theorem graph_fst :
    (graphArrow f φ).left ≫ pullback.fst V.hom f = 𝟙 _ := by
  simp [graphArrow]

@[simp,reassoc] theorem graph_snd :
    (graphArrow f φ).left ≫ pullback.snd V.hom f = φ.left := by
  simp [graphArrow]

instance graphOpen : IsOpenImmersion (graphArrow f φ).left := by
  have : Mono (graphArrow f φ).left := mono_of_mono_fac (graph_fst f φ)
  have : Etale ((graphArrow f φ).left ≫ pullback.fst V.hom f) := by rw [graph_fst]; infer_instance
  let : Etale (graphArrow f φ).left := Etale.of_comp _ (pullback.fst V.hom f)
  exact IsOpenImmersion.of_flat_of_mono _

instance graphClosed : IsClosedImmersion (graphArrow f φ).left := by
  have : IsClosedImmersion ((graphArrow f φ).left ≫ pullback.fst V.hom f) := by rw [graph_fst]; infer_instance
  exact IsClosedImmersion.of_comp _ (g := pullback.fst V.hom f)

variable {V' : X.Etale} (h : V' ⟶ V)
def sliceMor : sliceObj f (h ≫ φ) ⟶ sliceObj f φ :=
  MorphismProperty.Over.homMk h.left rfl

theorem graphSquare :
    graphArrow f (h ≫ φ) ≫ (etaleBase f).map h =
      sliceMor f φ h ≫ graphArrow f φ := by
  apply MorphismProperty.Over.Hom.ext
  change (graphArrow f (h ≫ φ)).left ≫ ((etaleBase f).map h).left =
    h.left ≫ (graphArrow f φ).left
  apply pullback.hom_ext <;> simp [etaleBase, graphArrow, Category.assoc] <;> rfl

theorem preimage_graphRange :
    ((etaleBase f).map h).left ⁻¹' Set.range (graphArrow f φ).left =
      Set.range (graphArrow f (h ≫ φ)).left := by
  let a := ((etaleBase f).map h).left
  let b := (graphArrow f φ).left
  let c := (graphArrow f (h ≫ φ)).left
  have sq : c ≫ a = h.left ≫ b :=
    congrArg (fun t : sliceObj f (h ≫ φ) ⟶ (etaleBase f).obj V => t.left) (graphSquare f φ h)
  ext z
  constructor
  · intro hz
    change z ∈ a ⁻¹' Set.range b at hz
    rw [← Scheme.Pullback.range_fst a b] at hz
    obtain ⟨w,hw⟩ := hz
    let d : pullback a b ⟶ V'.left := pullback.fst a b ≫ pullback.fst V'.hom f
    have hd : d ≫ c = pullback.fst a b := by
      apply pullback.hom_ext
      · simp [d,c,Category.assoc]
      · have he := congrArg (fun k : pullback a b ⟶ (etaleBase f).obj V |>.left =>
            k ≫ pullback.snd V.hom f) (pullback.condition (f:=a) (g:=b))
        have he' := congrArg (fun k : pullback a b ⟶ (etaleBase f).obj V |>.left =>
            k ≫ pullback.fst V.hom f) (pullback.condition (f:=a) (g:=b))
        simp [a,b,etaleBase,graphArrow,Category.assoc] at he he'
        have hφ : (h ≫ φ).left = h.left ≫ φ.left := rfl
        erw [Category.assoc, show c ≫ pullback.snd V'.hom f = (h ≫ φ).left from graph_snd f (h ≫ φ)]
        rw [hφ]
        simp only [d,Category.assoc]
        erw [reassoc_of% he', ← he]
        rfl
    refine ⟨d w, ?_⟩
    exact (congrArg (fun k : pullback a b ⟶ (etaleBase f).obj V' |>.left => k w) hd).trans hw
  · rintro ⟨z,rfl⟩
    exact ⟨h.left z, (congrArg (fun k : V'.left ⟶ (etaleBase f).obj V |>.left => k z) sq).symm⟩

def complementMap : compPart (graphArrow f (h ≫ φ)) ⟶ compPart (graphArrow f φ) := by
  let a := ((etaleBase f).map h).left
  let b := (graphArrow f φ).left
  let c := (graphArrow f (h ≫ φ)).left
  let k := IsOpenImmersion.lift (openComplement b).ι ((openComplement c).ι ≫ a) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    change ¬ a ((openComplement c).ι z) ∈ Set.range b
    intro hz
    have hc : (openComplement c).ι z ∈ Set.range c := by
      rw [← preimage_graphRange f φ h]
      exact hz
    have he : (openComplement c).ι z ∈ Set.range (openComplement c).ι := ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι] at he
    exact he hc)
  refine MorphismProperty.Over.homMk k ?_
  change k ≫ (openComplement b).ι ≫ _ = (openComplement c).ι ≫ _
  rw [IsOpenImmersion.lift_fac_assoc]
  simp [a,etaleBase,Category.assoc]

theorem complementSquare :
    compArrow (graphArrow f (h ≫ φ)) ≫ (etaleBase f).map h =
      complementMap f φ h ≫ compArrow (graphArrow f φ) := by
  apply MorphismProperty.Over.Hom.ext
  change _ ≫ _ = _
  exact (IsOpenImmersion.lift_fac _ _ _).symm

theorem graphExtend_change (F : Sheaf U.smallEtaleTopology Ab.{u})
    (x : F.obj.obj (op (sliceObj f φ))) :
    F.obj.map ((etaleBase f).map h).op (extendClopen (graphArrow f φ) F x) =
      extendClopen (graphArrow f (h ≫ φ)) F (F.obj.map (sliceMor f φ h).op x) := by
  apply clopen_ext (graphArrow f (h ≫ φ)) F
  · rw [extendClopen_restrict, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp,
      graphSquare, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, extendClopen_restrict]
  · rw [extendClopen_complement, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp,
      complementSquare, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, extendClopen_complement, map_zero]

end Graph

section CoeffNaturality
variable {X : Scheme.{u}} {W Z : X.Etale} (a : W ⟶ Z)
    [IsOpenImmersion a.left] [IsClosedImmersion a.left]
    {F G : Sheaf X.smallEtaleTopology Ab.{u}} (g : F ⟶ G)
theorem extendClopen_natural (x : F.obj.obj (op W)) :
    g.hom.app (op Z) (extendClopen a F x) = extendClopen a G (g.hom.app (op W) x) := by
  apply clopen_ext a G
  · rw [extendClopen_restrict, ← ConcreteCategory.comp_apply, ← g.hom.naturality,
      ConcreteCategory.comp_apply, extendClopen_restrict]
  · rw [extendClopen_complement, ← ConcreteCategory.comp_apply, ← g.hom.naturality,
      ConcreteCategory.comp_apply, extendClopen_complement, map_zero]
end CoeffNaturality

section ExtensionMap
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f]
variable (F : Sheaf U.smallEtaleTopology Ab.{u})

def presheafToDirect :
    etalePresheafExtension f F.obj ⟶ ((etaleDirectImage f).obj F).obj where
  app V := Sigma.desc (fun φ : V.unop ⟶ Scheme.Etale.mk f =>
    AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F))
  naturality {V W} h := by
    apply Sigma.hom_ext
    intro φ
    change Sigma.ι _ φ ≫ (etalePresheafExtension f F.obj).map h ≫ _ = _
    simp only [etalePresheafExtension, presheafExtension, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
    change F.obj.map (sliceMor f φ h.unop).op ≫ AddCommGrpCat.ofHom (extendClopen (graphArrow f (h.unop ≫ φ)) F) =
      AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫ F.obj.map ((etaleBase f).map h.unop).op
    ext x
    exact (graphExtend_change f φ h.unop F x).symm

abbrev extensionPresheafFunctor :
    Sheaf U.smallEtaleTopology Ab.{u} ⥤ (X.Etaleᵒᵖ ⥤ Ab.{u}) :=
  (etaleSliceSheafEquiv f).functor ⋙ sheafToPresheaf _ _ ⋙ presheafExtensionFunctor _

def extensionToDirectPresheaf : extensionPresheafFunctor f ⟶
    etaleDirectImage (C := Ab.{u}) f ⋙ sheafToPresheaf _ _ where
  app F := presheafToDirect f F
  naturality {F G} g := by
    apply NatTrans.ext
    funext V
    apply Sigma.hom_ext
    intro φ
    change Sigma.ι _ φ ≫ _ = _
    simp only [Functor.comp_map, NatTrans.comp_app, presheafExtensionFunctor, Sigma.ι_comp_desc_assoc,
      presheafToDirect, Sigma.ι_comp_desc, Category.assoc]
    change g.hom.app (op (sliceObj f φ)) ≫ AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) G) =
      AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫ g.hom.app (op ((etaleBase f).obj V.unop))
    ext x
    exact (extendClopen_natural (graphArrow f φ) g x).symm

def extensionToDirect : etaleExtensionByZero f ⟶ etaleDirectImage (C := Ab.{u}) f where
  app F := ((sheafificationAdjunction X.smallEtaleTopology Ab.{u}).homEquiv
    ((extensionPresheafFunctor f).obj F) ((etaleDirectImage f).obj F)).symm
    ((extensionToDirectPresheaf f).app F)
  naturality {F G} g := by
    let a := sheafificationAdjunction X.smallEtaleTopology Ab.{u}
    let P := extensionPresheafFunctor f
    let Q := etaleDirectImage (C := Ab.{u}) f
    let α := extensionToDirectPresheaf f
    apply (a.homEquiv (P.obj F) (Q.obj G)).injective
    change a.homEquiv (P.obj F) (Q.obj G)
        ((presheafToSheaf _ _).map (P.map g) ≫ (a.homEquiv (P.obj G) (Q.obj G)).symm (α.app G)) =
      a.homEquiv (P.obj F) (Q.obj G)
        ((a.homEquiv (P.obj F) (Q.obj F)).symm (α.app F) ≫ Q.map g)
    rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact α.naturality g

theorem extensionToDirect_beforeSheafification :
    toSheafify X.smallEtaleTopology (etalePresheafExtension f F.obj) ≫
      ((extensionToDirect f).app F).hom = presheafToDirect f F := by
  let a := sheafificationAdjunction X.smallEtaleTopology Ab.{u}
  let P := extensionPresheafFunctor f
  let Q := etaleDirectImage (C := Ab.{u}) f
  let α := extensionToDirectPresheaf f
  change a.unit.app (P.obj F) ≫ (sheafToPresheaf _ _).map
    ((a.homEquiv (P.obj F) (Q.obj F)).symm (α.app F)) = α.app F
  have hh := (a.homEquiv (P.obj F) (Q.obj F)).apply_symm_apply (α.app F)
  erw [Adjunction.homEquiv_unit] at hh
  exact hh

end ExtensionMap

section StalkEval
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open GrothendieckTopology
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
abbrev Φ := Scheme.pointSmallEtale s
abbrev slicePresheaf (F : Sheaf U.smallEtaleTopology Ab.{u}) :=
  ((etaleSliceSheafEquiv f).functor.obj F).obj
abbrev B (V : X.Etale) := (etaleToSlice f).obj ((etaleBase f).obj V)
variable (x : geometricLift f s) {V : X.Etale}
    (v : (Φ s).fiber.obj V)
def actualLift : Spec (.of Ω) ⟶ ((etaleBase f).obj V).left :=
  pullback.lift v.left x.left ((Over.w v).trans (Over.w x).symm)

@[simp,reassoc] theorem actualLift_fst : actualLift f s x v ≫ pullback.fst V.hom f = v.left := by
  simp [actualLift]
@[simp,reassoc] theorem actualLift_snd : actualLift f s x v ≫ pullback.snd V.hom f = x.left := by
  simp [actualLift]

def sliceLift : (slicePoint f s x).fiber.obj (B f V) :=
  ⟨Over.homMk (actualLift f s x v) (by
      change actualLift f s x v ≫ pullback.snd V.hom f ≫ f = s
      rw [actualLift_snd_assoc]
      exact Over.w x), by
    rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
    apply Over.OverMorphism.ext
    exact actualLift_snd f s x v⟩

theorem sliceLift_natural {W : X.Etale} (h : V ⟶ W) :
    (slicePoint f s x).fiber.map ((etaleToSlice f).map ((etaleBase f).map h)) (sliceLift f s x v) =
      sliceLift f s x ((Φ s).fiber.map h v) := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change actualLift f s x v ≫ ((etaleBase f).map h).left = actualLift f s x ((Φ s).fiber.map h v)
  apply pullback.hom_ext <;> simp [etaleBase,actualLift,Category.assoc] <;> rfl

def directToLocalizationAt (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    ((etaleDirectImage f).obj F).obj.obj (op V) ⟶
      (slicePoint f s x).presheafFiber.obj (slicePresheaf f F) :=
  (slicePoint f s x).toPresheafFiber (B f V) (sliceLift f s x v) (slicePresheaf f F)

def directStalkEval (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (Φ s).sheafFiber.obj ((etaleDirectImage f).obj F) ⟶
      (slicePoint f s x).presheafFiber.obj (slicePresheaf f F) :=
  (Φ s).presheafFiberDesc (fun V v => directToLocalizationAt f s x v F) (by
    intro V W g v
    change (slicePresheaf f F).map ((etaleToSlice f).map ((etaleBase f).map g)).op ≫
          (slicePoint f s x).toPresheafFiber (B f V) (sliceLift f s x v) _ =
      (slicePoint f s x).toPresheafFiber (B f W) (sliceLift f s x ((Φ s).fiber.map g v)) _
    rw [← sliceLift_natural f s x v g]
    exact Point.toPresheafFiber_w _ _ _ _)

@[reassoc]
theorem directStalkEval_germ (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (Φ s).toPresheafFiber V v ((etaleDirectImage f).obj F).obj ≫ directStalkEval f s x F =
      directToLocalizationAt f s x v F := by
  exact Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

end StalkEval

section GermMatrix
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open GrothendieckTopology
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable {V : X.Etale} (v : (Φ s).fiber.obj V) (φ : V ⟶ Scheme.Etale.mk f)
variable (F : Sheaf U.smallEtaleTopology Ab.{u})

def graphSlice : (Over.mk φ : Over (Scheme.Etale.mk f)) ⟶ B f V :=
  Over.homMk (MorphismProperty.Over.homMk (graphArrow f φ).left (by
    change (graphArrow f φ).left ≫ pullback.snd V.hom f ≫ f = V.hom
    rw [graph_snd_assoc]
    exact MorphismProperty.Over.w φ)) (by
      apply MorphismProperty.Over.Hom.ext
      exact graph_snd f φ)

abbrev ownLift := (Φ s).fiber.map φ v

def ownSlicePoint : (slicePoint f s (ownLift f s v φ)).fiber.obj (Over.mk φ) :=
  ⟨v, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).2 rfl⟩

theorem graphSlice_point :
    (slicePoint f s (ownLift f s v φ)).fiber.map (graphSlice f φ) (ownSlicePoint f s v φ) =
      sliceLift f s (ownLift f s v φ) v := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change v.left ≫ (graphArrow f φ).left = actualLift f s (ownLift f s v φ) v
  apply pullback.hom_ext <;> simp [ownLift,Category.assoc] <;> rfl

theorem graphGerm_same :
    AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫
      directToLocalizationAt f s (ownLift f s v φ) v F =
      (slicePoint f s (ownLift f s v φ)).toPresheafFiber (Over.mk φ)
        (ownSlicePoint f s v φ) (slicePresheaf f F) := by
  change AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫
    (slicePoint f s (ownLift f s v φ)).toPresheafFiber (B f V)
      (sliceLift f s (ownLift f s v φ) v) (slicePresheaf f F) = _
  rw [← graphSlice_point f s v φ, ← Point.toPresheafFiber_w]
  have h : AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫
      (slicePresheaf f F).map (graphSlice f φ).op = 𝟙 _ := by
    ext x
    exact extendClopen_restrict (graphArrow f φ) F x
  rw [← Category.assoc,h,Category.id_comp]

variable (x : geometricLift f s)
lemma actualLift_outside_graph (hx : x ≠ ownLift f s v φ) :
    actualLift f s x v default ∉ Set.range (graphArrow f φ).left := by
  intro h
  let a := (graphArrow f φ).left
  let ℓ := actualLift f s x v
  have hℓ : Set.range ℓ ⊆ Set.range a := by
    rintro _ ⟨q,rfl⟩
    rwa [Subsingleton.elim q default]
  let l := IsOpenImmersion.lift a ℓ hℓ
  have hl := IsOpenImmersion.lift_fac a ℓ hℓ
  have hv : l = v.left := by
    have h' := congrArg (fun k : Spec (.of Ω) ⟶ ((etaleBase f).obj V).left => k ≫ pullback.fst V.hom f) hl
    change (l ≫ a) ≫ pullback.fst V.hom f = ℓ ≫ pullback.fst V.hom f at h'
    rw [Category.assoc] at h'
    change l ≫ (graphArrow f φ).left ≫ pullback.fst V.hom f = actualLift f s x v ≫ _ at h'
    simpa only [graph_fst, Category.comp_id,actualLift_fst] using h'
  have hx' := congrArg (fun k : Spec (.of Ω) ⟶ ((etaleBase f).obj V).left => k ≫ pullback.snd V.hom f) hl
  apply hx
  apply Over.OverMorphism.ext
  change x.left = v.left ≫ φ.left
  change (l ≫ a) ≫ pullback.snd V.hom f = ℓ ≫ pullback.snd V.hom f at hx'
  rw [Category.assoc] at hx'
  change l ≫ (graphArrow f φ).left ≫ pullback.snd V.hom f = actualLift f s x v ≫ _ at hx'
  simpa only [graph_snd,actualLift_snd,hv] using hx'.symm

def complementGeometricMap (hx : x ≠ ownLift f s v φ) :
    Spec (.of Ω) ⟶ (compPart (graphArrow f φ)).left :=
  IsOpenImmersion.lift (openComplement (graphArrow f φ).left).ι (actualLift f s x v) (by
    change Set.range (actualLift f s x v) ⊆ Set.range (openComplement (graphArrow f φ).left).ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q,rfl⟩
    rw [Subsingleton.elim q default]
    exact actualLift_outside_graph f s v φ x hx)

@[simp,reassoc]
theorem complementGeometricMap_fac (hx : x ≠ ownLift f s v φ) :
    complementGeometricMap f s v φ x hx ≫ (compArrow (graphArrow f φ)).left = actualLift f s x v :=
  IsOpenImmersion.lift_fac _ _ _

def complementSlicePoint (hx : x ≠ ownLift f s v φ) :
    (slicePoint f s x).fiber.obj ((etaleToSlice f).obj (compPart (graphArrow f φ))) := by
  let l := complementGeometricMap f s v φ x hx
  have h₁ : l ≫ (compPart (graphArrow f φ)).hom = x.left := by
    change l ≫ (compArrow (graphArrow f φ)).left ≫ pullback.snd V.hom f = x.left
    rw [complementGeometricMap_fac_assoc,actualLift_snd]
  refine ⟨Over.homMk l ?_, ?_⟩
  · change l ≫ (compPart (graphArrow f φ)).hom ≫ f = s
    rw [← Category.assoc,h₁]
    exact Over.w x
  · rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
    exact Over.OverMorphism.ext h₁

theorem complementSlice_point (hx : x ≠ ownLift f s v φ) :
    (slicePoint f s x).fiber.map ((etaleToSlice f).map (compArrow (graphArrow f φ)))
        (complementSlicePoint f s v φ x hx) = sliceLift f s x v := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact complementGeometricMap_fac f s v φ x hx

theorem graphGerm_other (hx : x ≠ ownLift f s v φ) :
    AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫ directToLocalizationAt f s x v F = 0 := by
  change AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫
    (slicePoint f s x).toPresheafFiber (B f V) (sliceLift f s x v) (slicePresheaf f F) = _
  rw [← complementSlice_point f s v φ x hx, ← Point.toPresheafFiber_w]
  have h : AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) ≫
      (slicePresheaf f F).map ((etaleToSlice f).map (compArrow (graphArrow f φ))).op = 0 := by
    ext y
    exact extendClopen_complement (graphArrow f φ) F y
  rw [← Category.assoc,h,zero_comp]

end GermMatrix
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSeparatedShriekDirect
