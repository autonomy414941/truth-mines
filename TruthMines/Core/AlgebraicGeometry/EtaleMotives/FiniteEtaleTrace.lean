module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSeparatedShriekDirect
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleLocalSplitting
/-!
# Finite étale direct image and trace

Stacks Project, Lemma 59.70.7 and Section 59.66. Finite étale
local splitting gives both finiteness of geometric lifts and local
surjectivity of the canonical extension-to-direct-image comparison.
The previously established geometric germ formulas identify it
with the canonical coproduct-to-product map at every point.
Consequently ordinary finite étale direct image is exact.
The trace is the fold on the genuine extension presheaf, transported
through this canonical isomorphism. On a split neighborhood it is
the sum of the sheet restrictions; restriction followed by trace is
multiplication by the geometric degree.
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
noncomputable section
universe u
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSeparatedShriekDirect
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion (restriction postBaseAdjunction restrictDirectAdjunction)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}}
section SplitNeighborhood
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleLocalSplitting
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
variable (V : X.Etale)
structure SplitOver where
  n : ℕ
  iso : (∐ fun _ : ULift.{u} (Fin n) => V.left) ≅ ((etaleBase f).obj V).left
  over : iso.hom ≫ pullback.fst V.hom f = Sigma.desc (fun _ => 𝟙 V.left)

variable {V} (E : SplitOver f V)
def component (i : ULift.{u} (Fin E.n)) : V ⟶ Scheme.Etale.mk f :=
  MorphismProperty.Over.homMk (Sigma.ι (fun _ : ULift.{u} (Fin E.n) => V.left) i ≫ E.iso.hom ≫ pullback.snd V.hom f) (by
    change (Sigma.ι _ i ≫ E.iso.hom ≫ pullback.snd V.hom f) ≫ f = V.hom
    rw [Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc E.iso.hom, E.over, Sigma.ι_comp_desc_assoc, Category.id_comp])

theorem componentGraph (i : ULift.{u} (Fin E.n)) :
    (graphArrow f (component f E i)).left = Sigma.ι _ i ≫ E.iso.hom := by
  apply pullback.hom_ext
  · rw [graph_fst,Category.assoc,E.over,Sigma.ι_comp_desc]; rfl
  · rw [graph_snd]; simp only [component,Category.assoc]; rfl

def componentSectionEquiv (F : Sheaf U.smallEtaleTopology Ab.{u}) :
    (((etaleDirectImage f).obj F).obj.obj (op V) : Type u) ≃+
      ∀ i : ULift.{u} (Fin E.n), F.obj.obj (op (sliceObj f (component f E i))) :=
  splitSectionsEquiv (fun i => sliceObj f (component f E i)) (fun i => graphArrow f (component f E i))
    E.iso (fun i => (componentGraph f E i).symm) F

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (v : (Φ s).fiber.obj V)
theorem splitNeighborhood :
    ∃ (W : X.Etale) (h : W ⟶ V) (w : (Φ s).fiber.obj W),
      (Φ s).fiber.map h w = v ∧ Nonempty (SplitOver f W) := by
  let p := pullback.fst V.hom f
  obtain ⟨W,q,hq,n,e,hy,he⟩ := locallySplit p (v.left (default : Spec (.of Ω)))
  obtain ⟨w₀,hw₀⟩ := hy
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed q v.left w₀ hw₀
  let W' := Scheme.Etale.mk (q ≫ V.hom)
  let h : W' ⟶ V := MorphismProperty.Over.homMk q rfl
  let w : (Φ s).fiber.obj W' := Over.homMk l (by
    change l ≫ q ≫ V.hom = s
    rw [← Category.assoc,hl]
    exact Over.w v)
  let E : SplitOver f W' :=
    { n := n
      iso := e ≪≫ pullbackRightPullbackFstIso V.hom f q
      over := by simpa [W',Iso.trans_hom,Category.assoc] using he }
  refine ⟨W',h,w,?_,⟨E⟩⟩
  apply Over.OverMorphism.ext
  exact hl

theorem splitLiftSurjective (E : SplitOver f V) :
    Function.Surjective (fun i : ULift.{u} (Fin E.n) => (Φ s).fiber.map (component f E i) v) := by
  intro x
  let l := actualLift f s x v
  let p := E.iso.inv (l default)
  obtain ⟨⟨i,z⟩,hz⟩ := (sigmaMk (fun _ : ULift.{u} (Fin E.n) => V.left)).surjective p
  rw [sigmaMk_mk] at hz
  have hpoint : l default ∈ Set.range (graphArrow f (component f E i)).left := by
    refine ⟨z,?_⟩
    rw [componentGraph]
    change E.iso.hom ((Sigma.ι (fun _ : ULift.{u} (Fin E.n) => V.left) i) z) = l default
    rw [hz]
    exact congrArg (fun k : ((etaleBase f).obj V).left ⟶ _ => k (l default)) E.iso.inv_hom_id
  have hr : Set.range l ⊆ Set.range (graphArrow f (component f E i)).left := by
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z default]
  let a := IsOpenImmersion.lift (graphArrow f (component f E i)).left l hr
  have ha := IsOpenImmersion.lift_fac (graphArrow f (component f E i)).left l hr
  have ha' : a = v.left := by
    have h' := congrArg (fun k : Spec (.of Ω) ⟶ ((etaleBase f).obj V).left => k ≫ pullback.fst V.hom f) ha
    change (a ≫ (graphArrow f (component f E i)).left) ≫ pullback.fst V.hom f = l ≫ pullback.fst V.hom f at h'
    rw [Category.assoc] at h'
    simpa only [graph_fst,Category.comp_id,l,actualLift_fst] using h'
  refine ⟨i,?_⟩
  apply Over.OverMorphism.ext
  change v.left ≫ (component f E i).left = x.left
  have h' := congrArg (fun k : Spec (.of Ω) ⟶ ((etaleBase f).obj V).left => k ≫ pullback.snd V.hom f) ha
  change (a ≫ (graphArrow f (component f E i)).left) ≫ pullback.snd V.hom f = l ≫ pullback.snd V.hom f at h'
  rw [Category.assoc] at h'
  simpa only [graph_snd,l,actualLift_snd,ha'] using h'


theorem finiteGeometricLift (s : Spec (.of Ω) ⟶ X) : Finite (geometricLift f s) := by
  let V₀ := terminalEtale X
  let v₀ : (Φ s).fiber.obj V₀ := Over.homMk s (by simp [V₀])
  obtain ⟨W,h,w,_,⟨E⟩⟩ := splitNeighborhood f s v₀
  exact Finite.of_surjective _ (splitLiftSurjective f s w E)

end SplitNeighborhood
section FiniteStalk
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open GrothendieckTopology
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable (F : Sheaf U.smallEtaleTopology Ab.{u})
local instance : Finite (geometricLift f s) := finiteGeometricLift f s
local instance : Fintype (geometricLift f s) := Fintype.ofFinite _
abbrev C := localizationFiber (Scheme.Etale.mk f) (Φ s) (slicePresheaf f F)

def coproductProductIso : ∐ C f s F ≅ ∏ᶜ C f s F :=
  (biproduct.isoCoproduct (C f s F)).symm ≪≫ biproduct.isoProduct (C f s F)

def evalAll : (Φ s).sheafFiber.obj ((etaleDirectImage f).obj F) ⟶ ∏ᶜ C f s F :=
  Pi.lift (fun x => directStalkEval f s x F)

theorem stalk_matrix :
    (Φ s).presheafFiber.map (presheafToDirect f F) ≫ evalAll f s F =
      (presheafStalkIso (Scheme.Etale.mk f) (Φ s) (slicePresheaf f F)).hom ≫ (coproductProductIso f s F).hom := by
  classical
  apply Pi.hom_ext
  intro x
  have h₁ : evalAll f s F ≫ Pi.π (C f s F) x = directStalkEval f s x F :=
    Pi.lift_comp_π _ _
  rw [Category.assoc,h₁,Category.assoc]
  apply (Φ s).presheafFiber_hom_ext
  intro V v
  rw [← Category.assoc,Point.toPresheafFiber_naturality,Category.assoc,directStalkEval_germ]
  apply Sigma.hom_ext
  intro φ
  have h₂ : Sigma.ι _ φ ≫ (presheafToDirect f F).app (op V) =
      AddCommGrpCat.ofHom (extendClopen (graphArrow f φ) F) := Sigma.ι_comp_desc _ _
  have h₃ := stalkToCoproduct_germ (Scheme.Etale.mk f) (Φ s) (slicePresheaf f F) V v φ
  rw [← Category.assoc,h₂]
  change _ = Sigma.ι _ φ ≫ (Φ s).toPresheafFiber V v (etalePresheafExtension f F.obj) ≫
    stalkToCoproduct (Scheme.Etale.mk f) (Φ s) (slicePresheaf f F) ≫ _
  change _ = Sigma.ι (fun k => (slicePresheaf f F).obj (op (Over.mk k))) φ ≫
    (Φ s).toPresheafFiber V v (presheafExtension (Scheme.Etale.mk f) (slicePresheaf f F)) ≫
    stalkToCoproduct (Scheme.Etale.mk f) (Φ s) (slicePresheaf f F) ≫ _
  rw [reassoc_of% h₃]
  unfold germToSum coproductProductIso
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,biproduct.isoCoproduct_inv,
    biproduct.isoProduct_hom,Sigma.ι_comp_desc_assoc,Pi.lift_comp_π]
  by_cases hx : x = ownLift f s v φ
  · subst x
    rw [biproduct.ι_π_self,Category.comp_id]
    exact graphGerm_same f s v φ F
  · rw [biproduct.ι_π_ne _ (Ne.symm hx),comp_zero]
    exact graphGerm_other f s v φ F x hx

theorem presheafStalkMap_mono : Mono ((Φ s).presheafFiber.map (presheafToDirect f F)) := by
  haveI : IsIso ((Φ s).presheafFiber.map (presheafToDirect f F) ≫ evalAll f s F) := by
    rw [stalk_matrix]
    infer_instance
  exact mono_of_mono _ (evalAll f s F)

end FiniteStalk
section ClopenDisjoint
variable {X : Scheme.{u}} {W Z W' : X.Etale} (a : W ⟶ Z) (b : W' ⟶ Z)
  [IsOpenImmersion a.left] [IsClosedImmersion a.left]
  (F : Sheaf X.smallEtaleTopology Ab.{u})
theorem extendClopen_disjoint (hab : Disjoint (Set.range a.left) (Set.range b.left))
    (t : F.obj.obj (op W)) : F.obj.map b.op (extendClopen a F t) = 0 := by
  let q := IsOpenImmersion.lift (openComplement a.left).ι b.left (by
    change Set.range b.left ⊆ Set.range (openComplement a.left).ι
    rw [Scheme.Opens.range_ι]
    exact fun _ h k => Set.disjoint_left.1 hab k h)
  have hq : q ≫ (compArrow a).left = b.left := IsOpenImmersion.lift_fac _ _ _
  let q' : W' ⟶ compPart a := MorphismProperty.Over.homMk q (by
    change q ≫ (compArrow a).left ≫ Z.hom = W'.hom
    rw [← Category.assoc,hq]; exact MorphismProperty.Over.w b)
  have hq' : q' ≫ compArrow a = b := MorphismProperty.Over.Hom.ext hq
  rw [← hq',op_comp,F.obj.map_comp,ConcreteCategory.comp_apply,extendClopen_complement,map_zero]
end ClopenDisjoint

section FiniteSurj
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open GrothendieckTopology
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
variable {V : X.Etale} (E : SplitOver f V)
variable (F : Sheaf U.smallEtaleTopology Ab.{u})
theorem componentDisjoint (i j : ULift.{u} (Fin E.n)) (h : i ≠ j) :
    Disjoint (Set.range (graphArrow f (component f E i)).left)
      (Set.range (graphArrow f (component f E j)).left) := by
  rw [componentGraph,componentGraph]
  apply Set.disjoint_left.2
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  have hxy : (Sigma.ι (fun _ : ULift.{u} (Fin E.n) => V.left) i) x =
      (Sigma.ι (fun _ : ULift.{u} (Fin E.n) => V.left) j) y := by
    have eq : E.iso.hom ((Sigma.ι (fun _ : ULift.{u} (Fin E.n) => V.left) i) x) =
        E.iso.hom ((Sigma.ι (fun _ : ULift.{u} (Fin E.n) => V.left) j) y) := hx.trans hy.symm
    have eq' := congrArg (fun z => E.iso.inv z) eq
    simp only [← Scheme.Hom.comp_apply,Category.assoc,E.iso.hom_inv_id,Category.comp_id] at eq'
    exact eq'
  have hh := (sigmaι_eq_iff (fun _ : ULift.{u} (Fin E.n) => V.left) i j x y).1 hxy
  exact h (congrArg Sigma.fst hh)

def splitPreimage (y : ((etaleDirectImage f).obj F).obj.obj (op V)) :
    (etalePresheafExtension f F.obj).obj (op V) :=
  ∑ i : ULift.{u} (Fin E.n), (Sigma.ι (fun φ : V ⟶ Scheme.Etale.mk f =>
    F.obj.obj (op (sliceObj f φ))) (component f E i))
      (F.obj.map (graphArrow f (component f E i)).op y)

theorem splitPreimage_spec (y : ((etaleDirectImage f).obj F).obj.obj (op V)) :
    (presheafToDirect f F).app (op V) (splitPreimage f E F y) = y := by
  classical
  apply (componentSectionEquiv f E F).injective
  funext j
  change F.obj.map (graphArrow f (component f E j)).op
    ((presheafToDirect f F).app (op V) (splitPreimage f E F y)) = _
  unfold splitPreimage
  rw [map_sum,map_sum]
  have hh (i : ULift.{u} (Fin E.n)) :
      (presheafToDirect f F).app (op V) ((Sigma.ι (fun φ : V ⟶ Scheme.Etale.mk f => F.obj.obj (op (sliceObj f φ))) (component f E i))
        (F.obj.map (graphArrow f (component f E i)).op y)) =
      extendClopen (graphArrow f (component f E i)) F
        (F.obj.map (graphArrow f (component f E i)).op y) := by
    change (Sigma.ι (fun φ : V ⟶ Scheme.Etale.mk f => F.obj.obj (op (sliceObj f φ))) (component f E i) ≫ (presheafToDirect f F).app (op V)) _ = _
    rw [show Sigma.ι (fun φ : V ⟶ Scheme.Etale.mk f => F.obj.obj (op (sliceObj f φ))) (component f E i) ≫ (presheafToDirect f F).app (op V) =
      AddCommGrpCat.ofHom (extendClopen (graphArrow f (component f E i)) F) from Sigma.ι_comp_desc _ _]
    rfl
  simp only [hh]
  rw [Finset.sum_eq_single j]
  · exact extendClopen_restrict _ _ _
  · intro i _ h
    exact extendClopen_disjoint _ _ _ (componentDisjoint f E i j h) _
  · simp

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
theorem presheafStalkMap_epi : Epi ((Φ s).presheafFiber.map (presheafToDirect f F)) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro p
  obtain ⟨V,v,y,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective p
  obtain ⟨W,h,w,hw,⟨E⟩⟩ := splitNeighborhood f s v
  let y' := F.obj.map ((etaleBase f).map h).op y
  refine ⟨(Φ s).toPresheafFiber W w (etalePresheafExtension f F.obj) (splitPreimage f E F y'),?_⟩
  rw [← ConcreteCategory.comp_apply,Point.toPresheafFiber_naturality,ConcreteCategory.comp_apply,
    splitPreimage_spec]
  change (Φ s).toPresheafFiber W w ((etaleDirectImage f).obj F).obj
      (((etaleDirectImage f).obj F).obj.map h.op y) = _
  rw [← ConcreteCategory.comp_apply,Point.toPresheafFiber_w,hw]

end FiniteSurj
section FiniteIso
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open GrothendieckTopology
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable (F : Sheaf U.smallEtaleTopology Ab.{u})
theorem presheafStalkMap_isIso : IsIso ((Φ s).presheafFiber.map (presheafToDirect f F)) := by
  have := presheafStalkMap_mono f s F
  have := presheafStalkMap_epi f F s
  exact isIso_of_mono_of_epi _

theorem extensionToDirect_stalk_isIso :
    IsIso ((Φ s).sheafFiber.map ((extensionToDirect f).app F)) := by
  let a := (Φ s).presheafFiber.map (toSheafify X.smallEtaleTopology (etalePresheafExtension f F.obj))
  let b := (Φ s).sheafFiber.map ((extensionToDirect f).app F)
  have hab : a ≫ b = (Φ s).presheafFiber.map (presheafToDirect f F) := by
    change (Φ s).presheafFiber.map (toSheafify X.smallEtaleTopology (etalePresheafExtension f F.obj)) ≫
      (Φ s).presheafFiber.map ((extensionToDirect f).app F).hom = _
    rw [← Functor.map_comp,extensionToDirect_beforeSheafification]
  have : IsIso (a ≫ b) := hab ▸ presheafStalkMap_isIso f s F
  exact (isIso_comp_left_iff a b).1 this

theorem extensionToDirect_isIso : IsIso ((extensionToDirect f).app F) := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms Ab.{u}).isIso_iff]
  rintro ⟨Φ',⟨p⟩⟩
  exact extensionToDirect_stalk_isIso f _ F

/-- For a finite étale morphism the canonical extension by zero equals ordinary direct image. -/
def extensionToDirectIso : etaleExtensionByZero f ≅ etaleDirectImage (C := Ab.{u}) f := by
  letI := fun F => extensionToDirect_isIso f F
  have : IsIso (extensionToDirect f) := NatIso.isIso_of_isIso_app _
  exact asIso (extensionToDirect f)

theorem directImageStalkFormula_isIso : IsIso (evalAll f s F) := by
  have := presheafStalkMap_isIso f s F
  have : IsIso ((Φ s).presheafFiber.map (presheafToDirect f F) ≫ evalAll f s F) := by
    rw [stalk_matrix]; infer_instance
  exact (isIso_comp_left_iff _ _).1 this

/-- The geometric stalk of the genuine direct image is the product of fibers over the lifted points. -/
def directImageStalkFormula : (Φ s).sheafFiber.obj ((etaleDirectImage f).obj F) ≅ ∏ᶜ C f s F := by
  have := directImageStalkFormula_isIso f s F
  exact asIso (evalAll f s F)

/-- The product is indexed by actual lifted geometric morphisms, with the upstairs stalks. -/
def directImageGeometricStalkFormula :
    (Φ s).sheafFiber.obj ((etaleDirectImage f).obj F) ≅
      ∏ᶜ (fun x : geometricLift f s => (upstairsPoint f s x).sheafFiber.obj F) :=
  directImageStalkFormula f s F ≪≫ Limits.Pi.mapIso (fun x => (sliceStalkIso f s x).app F)

instance finiteDirectImagePreservesFiniteColimits :
    PreservesFiniteColimits (etaleDirectImage (C := Ab.{u}) f) :=
  preservesFiniteColimits_of_natIso (extensionToDirectIso f)

end FiniteIso
section Trace
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f]
variable {V W : X.Etale} (φ : V ⟶ Scheme.Etale.mk f) (G : Sheaf X.smallEtaleTopology Ab.{u})

def postSliceArrow : V ⟶ (postcomposeEtale f).obj (sliceObj f φ) :=
  MorphismProperty.Over.homMk (𝟙 _) (by
    change (𝟙 V.left) ≫ φ.left ≫ f = V.hom
    rw [Category.id_comp]; exact MorphismProperty.Over.w φ)

theorem postSliceArrow_natural (g : W ⟶ V) :
    postSliceArrow f (g ≫ φ) ≫ (postcomposeEtale f).map (sliceMor f φ g) =
      g ≫ postSliceArrow f φ := by
  apply MorphismProperty.Over.Hom.ext
  change (𝟙 _) ≫ g.left = g.left ≫ (𝟙 _)
  simp

def presheafTrace : etalePresheafExtension f ((restriction f).obj G).obj ⟶ G.obj where
  app V := Sigma.desc (fun φ : V.unop ⟶ Scheme.Etale.mk f =>
    G.obj.map (postSliceArrow f φ).op)
  naturality {V W} g := by
    apply Sigma.hom_ext
    intro φ
    change Sigma.ι _ φ ≫ (etalePresheafExtension f ((restriction f).obj G).obj).map g ≫ _ = _
    simp only [etalePresheafExtension,presheafExtension,Sigma.ι_comp_desc_assoc,Category.assoc,Sigma.ι_comp_desc]
    change G.obj.map ((postcomposeEtale f).map (sliceMor f φ g.unop)).op ≫
       G.obj.map (postSliceArrow f (g.unop ≫ φ)).op =
      G.obj.map (postSliceArrow f φ).op ≫ G.obj.map g
    rw [← G.obj.map_comp,← G.obj.map_comp,← op_comp,postSliceArrow_natural,op_comp]
    rfl

def shriekTrace : (etaleExtensionByZero f).obj ((restriction f).obj G) ⟶ G :=
  ((sheafificationAdjunction X.smallEtaleTopology Ab.{u}).homEquiv
    (etalePresheafExtension f ((restriction f).obj G).obj) G).symm (presheafTrace f G)

theorem shriekTrace_beforeSheafification :
    toSheafify X.smallEtaleTopology (etalePresheafExtension f ((restriction f).obj G).obj) ≫
      (shriekTrace f G).hom = presheafTrace f G := by
  exact toSheafify_sheafifyLift (J := X.smallEtaleTopology) (presheafTrace f G) G.property

theorem presheafTrace_natural {G H : Sheaf X.smallEtaleTopology Ab.{u}} (a : G ⟶ H) :
    (extensionPresheafFunctor f).map ((restriction f).map a) ≫ presheafTrace f H =
      presheafTrace f G ≫ a.hom := by
  apply NatTrans.ext
  funext V
  apply Sigma.hom_ext
  intro φ
  simp only [extensionPresheafFunctor,Functor.comp_map,presheafExtensionFunctor,presheafTrace,NatTrans.comp_app,
    Category.assoc,Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc]
  exact (a.hom.naturality (postSliceArrow f φ).op).symm

theorem shriekTrace_natural {G H : Sheaf X.smallEtaleTopology Ab.{u}} (a : G ⟶ H) :
    (etaleExtensionByZero f).map ((restriction f).map a) ≫ shriekTrace f H =
      shriekTrace f G ≫ a := by
  let b := sheafificationAdjunction X.smallEtaleTopology Ab.{u}
  let P := extensionPresheafFunctor f
  let R := restriction f
  apply (b.homEquiv (P.obj (R.obj G)) H).injective
  change b.homEquiv _ _ ((presheafToSheaf _ _).map (P.map (R.map a)) ≫
      (b.homEquiv _ H).symm (presheafTrace f H)) =
    b.homEquiv _ _ ((b.homEquiv _ G).symm (presheafTrace f G) ≫ a)
  rw [b.homEquiv_naturality_left,b.homEquiv_naturality_right,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact presheafTrace_natural f a

variable [IsSeparated f] [IsFinite f]
/-- Trace on the actual finite étale direct image, defined by the fold over local lift summands. -/
def trace : ((etaleDirectImage f).obj ((restriction f).obj G)) ⟶ G :=
  (extensionToDirectIso f).inv.app ((restriction f).obj G) ≫ shriekTrace f G

/-- The traces are functorial in the coefficient sheaf. -/
def traceNatTrans : restriction f ⋙ etaleDirectImage (C := Ab.{u}) f ⟶ 𝟭 _ where
  app G := trace f G
  naturality {G H} a := by
    change (etaleDirectImage f).map ((restriction f).map a) ≫
      ((extensionToDirectIso f).inv.app ((restriction f).obj H) ≫ shriekTrace f H) =
      ((extensionToDirectIso f).inv.app ((restriction f).obj G) ≫ shriekTrace f G) ≫ a
    rw [← Category.assoc, (extensionToDirectIso f).inv.naturality,Category.assoc,
      shriekTrace_natural,Category.assoc]

def restrictionUnit : G ⟶ ((etaleDirectImage f).obj ((restriction f).obj G)) :=
  (restrictDirectAdjunction f).unit.app G

theorem restrictionUnit_app (V : X.Etale) :
    (restrictionUnit f G).hom.app (op V) = G.obj.map ((postBaseAdjunction f).counit.app V).op := rfl

theorem trace_fold (V : X.Etale) :
    (presheafToDirect f ((restriction f).obj G)).app (op V) ≫ (trace f G).hom.app (op V) =
      (presheafTrace f G).app (op V) := by
  have h : presheafToDirect f ((restriction f).obj G) ≫ (trace f G).hom = presheafTrace f G := by
    rw [← extensionToDirect_beforeSheafification,Category.assoc]
    change toSheafify _ _ ≫ ((extensionToDirectIso f).hom.app ((restriction f).obj G)).hom ≫
      ((extensionToDirectIso f).inv.app ((restriction f).obj G) ≫ shriekTrace f G).hom = _
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app_assoc]
    exact shriekTrace_beforeSheafification f G
  exact congrArg (fun a => a.app (op V)) h

end Trace
section TraceFormula
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
variable {V : X.Etale} (E : SplitOver f V) (G : Sheaf X.smallEtaleTopology Ab.{u})
theorem trace_split (y : ((etaleDirectImage f).obj ((restriction f).obj G)).obj.obj (op V)) :
    (trace f G).hom.app (op V) y =
      ∑ i : ULift.{u} (Fin E.n), G.obj.map (postSliceArrow f (component f E i)).op
        (((restriction f).obj G).obj.map (graphArrow f (component f E i)).op y) := by
  classical
  let F := (restriction f).obj G
  have h := splitPreimage_spec f E F y
  nth_rw 1 [← h]
  rw [← ConcreteCategory.comp_apply,trace_fold]
  unfold splitPreimage
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Sigma.ι (fun φ : V ⟶ Scheme.Etale.mk f => F.obj.obj (op (sliceObj f φ))) (component f E i) ≫
    (presheafTrace f G).app (op V)) _ = _
  rw [show Sigma.ι (fun φ : V ⟶ Scheme.Etale.mk f => F.obj.obj (op (sliceObj f φ))) (component f E i) ≫
      (presheafTrace f G).app (op V) = G.obj.map (postSliceArrow f (component f E i)).op from Sigma.ι_comp_desc _ _]
  rfl

theorem restrictionTrace_split (x : G.obj.obj (op V)) :
    (trace f G).hom.app (op V) ((restrictionUnit f G).hom.app (op V) x) = E.n • x := by
  classical
  rw [trace_split f E G, restrictionUnit_app]
  trans ∑ _ : ULift.{u} (Fin E.n), x
  · apply Finset.sum_congr rfl
    intro i _
    change G.obj.map (postSliceArrow f (component f E i)).op
      (G.obj.map ((postcomposeEtale f).map (graphArrow f (component f E i))).op
        (G.obj.map ((postBaseAdjunction f).counit.app V).op x)) = x
    change (G.obj.map ((postBaseAdjunction f).counit.app V).op ≫
      G.obj.map ((postcomposeEtale f).map (graphArrow f (component f E i))).op ≫
      G.obj.map (postSliceArrow f (component f E i)).op) x = x
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    have h : (postSliceArrow f (component f E i)) ≫
        (postcomposeEtale f).map (graphArrow f (component f E i)) ≫ (postBaseAdjunction f).counit.app V = 𝟙 V := by
      apply MorphismProperty.Over.Hom.ext
      change (𝟙 V.left) ≫ (graphArrow f (component f E i)).left ≫ pullback.fst V.hom f = 𝟙 V.left
      rw [graph_fst,Category.id_comp]
      rfl
    rw [Category.assoc,h,op_id]
    exact congrArg (fun k : G.obj.obj (op V) ⟶ G.obj.obj (op V) => k x) (G.obj.map_id (op V))
  · simp
end TraceFormula
section TraceDegree
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open GrothendieckTopology
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable {V : X.Etale} (v : (Φ s).fiber.obj V) (E : SplitOver f V)
theorem splitLiftInjective :
    Function.Injective (fun i : ULift.{u} (Fin E.n) => (Φ s).fiber.map (component f E i) v) := by
  intro i j h
  by_contra hne
  have he : v.left ≫ (graphArrow f (component f E i)).left =
        v.left ≫ (graphArrow f (component f E j)).left := by
    apply pullback.hom_ext
    · simp only [Category.assoc,graph_fst,Category.comp_id]
      rfl
    · simp only [Category.assoc,graph_snd]
      exact congrArg (fun x : geometricLift f s => x.left) h
  have he' := congrArg (fun k : Spec (.of Ω) ⟶ ((etaleBase f).obj V).left => k default) he
  exact Set.disjoint_left.1 (componentDisjoint f E i j hne)
    ⟨v.left (default : Spec (.of Ω)),rfl⟩ ⟨v.left (default : Spec (.of Ω)),he'.symm⟩

include v in
theorem splitLiftCard :
    Nat.card (geometricLift f s) = E.n := by
  let e := Equiv.ofBijective _ ⟨splitLiftInjective f s v E,splitLiftSurjective f s v E⟩
  rw [← Nat.card_congr e]
  simp

variable (G : Sheaf X.smallEtaleTopology Ab.{u})
theorem restrictionTrace_degree (d : ℕ)
    (hd : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      Nat.card (geometricLift f s) = d) :
    restrictionUnit f G ≫ trace f G = d • 𝟙 G := by
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful Ab.{u}).map_injective
  rintro ⟨Φ',⟨p⟩⟩
  let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
      ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  change (Φ s).sheafFiber.map (restrictionUnit f G ≫ trace f G) = (Φ s).sheafFiber.map (d • 𝟙 G)
  apply (Φ s).presheafFiber_hom_ext
  intro V v
  obtain ⟨W,h,w,hw,⟨E⟩⟩ := splitNeighborhood f s v
  have hW : E.n = d := (splitLiftCard f s w E).symm.trans (hd s)
  ext x
  change ((Φ s).toPresheafFiber V v G.obj ≫ (Φ s).presheafFiber.map (restrictionUnit f G ≫ trace f G).hom) x =
    ((Φ s).toPresheafFiber V v G.obj ≫ (Φ s).presheafFiber.map (d • 𝟙 G).hom) x
  rw [← hw,← Point.toPresheafFiber_w _ h w,Category.assoc,Category.assoc,
    Point.toPresheafFiber_naturality,Point.toPresheafFiber_naturality]
  change (Φ s).toPresheafFiber W w G.obj
      ((trace f G).hom.app (op W) ((restrictionUnit f G).hom.app (op W) (G.obj.map h.op x))) =
    (Φ s).toPresheafFiber W w G.obj (d • (G.obj.map h.op x))
  rw [restrictionTrace_split f E G,hW]

end TraceDegree
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleTrace
