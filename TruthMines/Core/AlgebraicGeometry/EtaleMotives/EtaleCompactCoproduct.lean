module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# EtaleCompactCoproduct

Finite affine refinements of compact étale objects and actual coproducts of étale abelian sheaves. Sections on a compact object have finite support and the native coproduct operation preserves short exact sequences.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 600000

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCover
variable {X : Scheme.{u}} {U : X.Etale} (S : Sieve U)
theorem sieveRanges (hS : S ∈ X.smallEtaleTopology U) :
    ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U), S f ∧ x ∈ Set.range f.left := by
  let I := Σ V : X.Etale, {f : V ⟶ U // S f}
  let V (i : I) := i.1
  let f (i : I) := i.2.val
  have eq : Sieve.ofArrows V f = S := by
    apply le_antisymm
    · rw [Sieve.ofArrows,Sieve.generate_le_iff]
      rintro _ _ ⟨i⟩
      exact i.2.property
    · intro W g hg
      exact Sieve.ofArrows_mk V f ⟨W,g,hg⟩
  have h := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).1 (eq.symm ▸ hS)
  intro x
  have hx : x ∈ ⋃ i, Set.range (f i).left := by rw [h]; exact Set.mem_univ x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
  exact ⟨V i,f i,i.2.property,hi⟩

theorem affineSieveRanges (hS : S ∈ X.smallEtaleTopology U) :
    ∀ x : U.left, ∃ (V : X.Etale) (_ : IsAffine V.left) (f : V ⟶ U), S f ∧ x ∈ Set.range f.left := by
  intro x
  obtain ⟨V,f,hf,y,rfl⟩ := sieveRanges S hS x
  obtain ⟨R,j,hR,hj,-⟩ := exists_affine_mem_range_and_range_subset (x:=y) (U:=⊤) (by simp)
  let W : X.Etale := Scheme.Etale.mk (j ≫ V.hom)
  let a : W ⟶ V := MorphismProperty.Over.homMk j rfl
  refine ⟨W,inferInstanceAs (IsAffine (Spec R)),a ≫ f,S.downward_closed hf a,?_⟩
  obtain ⟨z,rfl⟩ := hj
  exact ⟨z,rfl⟩

theorem compactAffineSieve (hS : S ∈ X.smallEtaleTopology U) [CompactSpace U.left] :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Etale) (_ : ∀ i, IsAffine (V i).left)
      (f : ∀ i, V i ⟶ U), (∀ i, S (f i)) ∧ Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
  classical
  choose V hV f hf hx using affineSieveRanges S hS
  have hopen (x : U.left) : IsOpen (Set.range (f x).left) :=
    (f x).left.isOpenMap.isOpen_range
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (f x).left)
    hopen (fun x _ => Set.mem_iUnion.2 ⟨x,hx x⟩)
  refine ⟨s, inferInstance, fun i => V i.val, fun i => hV i.val, fun i => f i.val,
    fun i => hf i.val,?_⟩
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff,Set.eq_univ_iff_forall]
  intro x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (hs (Set.mem_univ x))
  obtain ⟨his,hix⟩ := Set.mem_iUnion.1 hi
  exact Set.mem_iUnion.2 ⟨⟨i,his⟩,hix⟩
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCover
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open scoped DirectSum
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel
variable {X : Scheme.{u}} {ι : Type u} (F : ι → Sheaf X.smallEtaleTopology Ab.{u})
abbrev coefficients (U : X.Etaleᵒᵖ) (i : ι) := (F i).obj.obj U
def pointwiseSum : X.Etaleᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (⨁ i, coefficients F U i)
  map f := AddCommGrpCat.ofHom (DirectSum.map (fun i => (F i).obj.map f |>.hom))
  map_id U := by ext x i; simp [DirectSum.map_apply]
  map_comp f g := by ext x i; simp [DirectSum.map_apply]
def presheafInj (i : ι) : (F i).obj ⟶ pointwiseSum F where
  app U := by classical exact AddCommGrpCat.ofHom (DirectSum.of (fun k => ↥(coefficients F U k)) i)
  naturality {U V} f := by
    classical
    ext x
    exact (DirectSum.map_of (fun k => ((F k).obj.map f).hom) i x).symm
def presheafProj (i : ι) : pointwiseSum F ⟶ (F i).obj where
  app U := AddCommGrpCat.ofHom { toFun x := x i, map_zero' := rfl, map_add' _ _ := rfl }
  naturality {U V} f := by ext x; rfl
def presheafDesc {G : X.Etaleᵒᵖ ⥤ Ab.{u}} (f : ∀ i, (F i).obj ⟶ G) :
    pointwiseSum F ⟶ G where
  app U := by classical exact AddCommGrpCat.ofHom (DirectSum.toAddMonoid (fun i => (f i).app U |>.hom))
  naturality {U V} g := by
    classical
    apply AddCommGrpCat.hom_ext
    apply DirectSum.addHom_ext
    intro i x
    change _ = _
    simp only [AddMonoidHom.comp_apply,AddCommGrpCat.hom_comp,AddCommGrpCat.hom_ofHom,
      pointwiseSum,DirectSum.map_of,DirectSum.toAddMonoid_of]
    exact congrArg (fun k => k x) ((f i).naturality g)

theorem presheafInj_desc {G : X.Etaleᵒᵖ ⥤ Ab.{u}} (f : ∀ i, (F i).obj ⟶ G) (i : ι) :
    presheafInj F i ≫ presheafDesc F f = f i := by
  classical
  ext U x
  exact DirectSum.toAddMonoid_of (fun k => ((f k).app U).hom) i x
theorem presheafDesc_ext {G : X.Etaleᵒᵖ ⥤ Ab.{u}} {f g : pointwiseSum F ⟶ G}
    (h : ∀ i, presheafInj F i ≫ f = presheafInj F i ≫ g) : f = g := by
  classical
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext
  intro i x
  exact congrArg (fun k => k.app U x) (h i)
def sumSheaf : Sheaf X.smallEtaleTopology Ab.{u} :=
  (presheafToSheaf _ _).obj (pointwiseSum F)
abbrev eta := toSheafify X.smallEtaleTopology (pointwiseSum F)
def sheafInj (i : ι) : F i ⟶ sumSheaf F :=
  ⟨presheafInj F i ≫ eta F⟩
def sheafProj (i : ι) : sumSheaf F ⟶ F i :=
  ⟨sheafifyLift _ (presheafProj F i) (F i).property⟩
theorem eta_proj (i : ι) :
    eta F ≫ (sheafProj F i).hom = presheafProj F i := toSheafify_sheafifyLift _ _ _
theorem presheafInj_proj_self (i : ι) (U : X.Etaleᵒᵖ) (x : coefficients F U i) :
    (presheafProj F i).app U ((presheafInj F i).app U x) = x := by
  classical
  exact DirectSum.of_eq_same (β := fun k => ↥(coefficients F U k)) i x
theorem presheafInj_proj_ne (i j : ι) (h : j ≠ i) (U : X.Etaleᵒᵖ) (x : coefficients F U i) :
    (presheafProj F j).app U ((presheafInj F i).app U x) = 0 := by
  classical
  exact DirectSum.of_eq_of_ne (β := fun k => ↥(coefficients F U k)) i j x h
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open scoped DirectSum BigOperators
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCover TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct
variable {X : Scheme.{u}} {ι : Type u} (F : ι → Sheaf X.smallEtaleTopology Ab.{u})
def sheafDesc {G : Sheaf X.smallEtaleTopology Ab.{u}} (f : ∀ i, F i ⟶ G) :
    sumSheaf F ⟶ G := ⟨sheafifyLift _ (presheafDesc F (fun i => (f i).hom)) G.property⟩
theorem sheafInj_desc {G : Sheaf X.smallEtaleTopology Ab.{u}} (f : ∀ i, F i ⟶ G) (i : ι) :
    sheafInj F i ≫ sheafDesc F f = f i := by
  apply Sheaf.hom_ext
  change (presheafInj F i ≫ eta F) ≫ sheafifyLift _ (presheafDesc F (fun k => (f k).hom)) G.property = _
  rw [Category.assoc,toSheafify_sheafifyLift,presheafInj_desc]
theorem sheafDesc_ext {G : Sheaf X.smallEtaleTopology Ab.{u}}
    {f g : sumSheaf F ⟶ G} (h : ∀ i, sheafInj F i ≫ f = sheafInj F i ≫ g) : f = g := by
  have H : eta F ≫ f.hom = eta F ≫ g.hom :=
    presheafDesc_ext F (fun i => by simpa [sheafInj,← Category.assoc] using congrArg (fun k : F i ⟶ G => k.hom) (h i))
  apply Sheaf.hom_ext
  exact (sheafifyLift_unique _ (eta F ≫ f.hom) G.property f.hom rfl).trans
    (sheafifyLift_unique _ (eta F ≫ f.hom) G.property g.hom H.symm).symm
def sumSheafCofan : Cofan F := Cofan.mk (sumSheaf F) (sheafInj F)
def sumSheafIsColimit : IsColimit (sumSheafCofan F) :=
  Cofan.IsColimit.mk _ (fun c => sheafDesc F c.inj)
    (fun c i => sheafInj_desc F c.inj i)
    (fun c m hm => sheafDesc_ext F (fun i => (hm i).trans (sheafInj_desc F c.inj i).symm))

theorem eta_proj_app (U : X.Etaleᵒᵖ) (x : ⨁ i, ↥(coefficients F U i)) (j : ι) :
    (sheafProj F j).hom.app U ((eta F).app U x) = x j := by
  exact congrArg (fun g => g.app U x) (eta_proj F j)
theorem eta_decompose (U : X.Etaleᵒᵖ) (x : ⨁ i, ↥(coefficients F U i)) (s : Finset ι)
    (hx : by classical exact x.support ⊆ s) :
    (eta F).app U x = ∑ j ∈ s, (sheafInj F j).hom.app U (x j) := by
  classical
  have h : ∑ j ∈ s, DirectSum.of (fun k => ↥(coefficients F U k)) j (x j) = x := by
    calc
      _ = ∑ j ∈ x.support, DirectSum.of (fun k => ↥(coefficients F U k)) j (x j) := by
        apply (Finset.sum_subset hx _).symm
        intro j _ hj
        simp [DFinsupp.notMem_support_iff.1 hj]
      _ = x := DirectSum.sum_support_of x
  calc
    _ = (eta F).app U (∑ j ∈ s, DirectSum.of (fun k => ↥(coefficients F U k)) j (x j)) := congrArg _ h.symm
    _ = _ := by rw [map_sum]; rfl

theorem section_decompose (U : X.Etale) [CompactSpace U.left] (x : (sumSheaf F).obj.obj (op U)) :
    ∃ s : Finset ι, x = ∑ j ∈ s, (sheafInj F j).hom.app (op U) ((sheafProj F j).hom.app (op U) x) := by
  classical
  have hs := Presheaf.imageSieve_mem X.smallEtaleTopology (eta F) x
  obtain ⟨J,hJ,V,hV,f,hf,hcover⟩ := compactAffineSieve _ hs
  letI : Fintype J := Fintype.ofFinite J
  choose y hy using hf
  let s := Finset.univ.biUnion (fun i : J => (y i).support)
  refine ⟨s,?_⟩
  let P := (sumSheaf F).obj ⋙ forget Ab.{u}
  have H : Presieve.IsSheaf X.smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology (sumSheaf F).obj (forget Ab.{u}) (sumSheaf F).property)
  have hs' := H _ hcover
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate] at hs'
  apply hs'.isSeparatedFor.ext
  rintro W g ⟨i⟩
  change (sumSheaf F).obj.map (f i).op x =
    (sumSheaf F).obj.map (f i).op (∑ j ∈ s, (sheafInj F j).hom.app (op U) ((sheafProj F j).hom.app (op U) x))
  have hyi : (eta F).app (op (V i)) (y i) = (sumSheaf F).obj.map (f i).op x := hy i
  have hsub : (y i).support ⊆ s := by
    intro j hj
    exact Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,hj⟩
  rw [← hyi,eta_decompose F _ _ s hsub,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 := congrArg (fun k => k ((sheafProj F j).hom.app (op U) x)) ((sheafInj F j).hom.naturality (f i).op)
  have h2 := congrArg (fun k => k x) ((sheafProj F j).hom.naturality (f i).op)
  let yi : ⨁ k, ↥(coefficients F (op (V i)) k) := y i
  change (sheafInj F j).hom.app (op (V i)) (yi j) = _
  simp only [ConcreteCategory.comp_apply] at h1 h2
  rw [← h1,← h2,← hyi,eta_proj_app]
theorem eta_bijective (U : X.Etale) [CompactSpace U.left] :
    Function.Bijective ((eta F).app (op U)) := by
  classical
  constructor
  · intro a b hab
    change (a : ⨁ i, ↥(coefficients F (op U) i)) = (b : ⨁ i, ↥(coefficients F (op U) i))
    apply DFinsupp.ext
    intro i
    exact (eta_proj_app F (op U) a i).symm.trans
      ((congrArg (fun x => (sheafProj F i).hom.app (op U) x) hab).trans
        (eta_proj_app F (op U) b i))
  · intro x
    obtain ⟨s,hs⟩ := section_decompose F U x
    refine ⟨∑ j ∈ s, DirectSum.of (fun k => ↥(coefficients F (op U) k)) j
      ((sheafProj F j).hom.app (op U) x),?_⟩
    rw [map_sum]
    exact hs.symm
def sumSectionsEquiv (U : X.Etale) [CompactSpace U.left] :
    (⨁ i, ↥(coefficients F (op U) i)) ≃+ (sumSheaf F).obj.obj (op U) :=
  AddEquiv.ofBijective ((eta F).app (op U)).hom (eta_bijective F U)
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Preadditive
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDirectSumModel TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCompactCoproduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCoproductExactness
variable {X : Scheme.{u}} {ι : Type u}

local instance : HasColimitsOfShape (Discrete ι) Ab.{u} := AddCommGrpCat.hasColimitsOfShape
local instance : HasColimitsOfShape (Discrete ι) (Sheaf X.smallEtaleTopology Ab.{u}) where
  has_colimit G := by
    let F := fun i : ι => G.obj ⟨i⟩
    let e : G ≅ Discrete.functor F := Discrete.natIso (fun i => Iso.refl _)
    letI : HasColimit (Discrete.functor F) := ⟨⟨sumSheafCofan F,sumSheafIsColimit F⟩⟩
    exact hasColimit_of_iso e
set_option synthInstance.maxHeartbeats 150000 in
local instance : HasExactColimitsOfShape (Discrete ι) (Sheaf X.smallEtaleTopology Ab.{u}) :=
  Sheaf.hasExactColimitsOfShape X.smallEtaleTopology
def sumSheafMap {F G : ι → (Sheaf X.smallEtaleTopology Ab.{u})} (f : ∀ i, F i ⟶ G i) :
    sumSheaf F ⟶ sumSheaf G := sheafDesc F (fun i => f i ≫ sheafInj G i)
@[reassoc]
theorem sumSheafMap_inj {F G : ι → (Sheaf X.smallEtaleTopology Ab.{u})} (f : ∀ i, F i ⟶ G i) (i : ι) :
    sheafInj F i ≫ sumSheafMap f = f i ≫ sheafInj G i :=
  sheafInj_desc F _ i

def sumShortComplex (S : ι → ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}) :=
  ShortComplex.mk (sumSheafMap (fun i => (S i).f)) (sumSheafMap (fun i => (S i).g)) (by
    apply sheafDesc_ext
    intro i
    rw [sumSheafMap_inj_assoc,sumSheafMap_inj,← Category.assoc,(S i).zero,zero_comp,comp_zero])
private def diagramShortComplex (S : ι → ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) : ShortComplex (Discrete ι ⥤ (Sheaf X.smallEtaleTopology Ab.{u})) :=
  ShortComplex.mk (Discrete.natTrans (F:=Discrete.functor (fun i => (S i).X₁))
      (G:=Discrete.functor (fun i => (S i).X₂)) (fun i => (S i.as).f))
    (Discrete.natTrans (F:=Discrete.functor (fun i => (S i).X₂))
      (G:=Discrete.functor (fun i => (S i).X₃)) (fun i => (S i.as).g)) (by
      apply NatTrans.ext
      funext i
      exact (S i.as).zero)
private theorem diagramShortExact (S : ι → ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) (h : ∀ i, (S i).ShortExact) :
    (diagramShortComplex S).ShortExact := by
  let E : ∀ i : Discrete ι, (Discrete ι ⥤ (Sheaf X.smallEtaleTopology Ab.{u})) ⥤ (Sheaf X.smallEtaleTopology Ab.{u}) := fun i => (evaluation _ _).obj i
  have hP : JointlyReflectIsomorphisms E := ⟨fun f hf => (NatTrans.isIso_iff_isIso_app f).2 hf⟩
  apply (hP.shortExact_iff _).2
  intro i
  exact h i.as

private def sumColimitIso (F : ι → (Sheaf X.smallEtaleTopology Ab.{u})) : colimit (Discrete.functor F) ≅ sumSheaf F :=
  (colimit.isColimit _).coconePointUniqueUpToIso (sumSheafIsColimit F)
@[reassoc]
private theorem sumColimitIso_inj (F : ι → (Sheaf X.smallEtaleTopology Ab.{u})) (i : ι) :
    colimit.ι (Discrete.functor F) ⟨i⟩ ≫ (sumColimitIso F).hom = sheafInj F i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
private def sumShortComplexIso (S : ι → ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) :
    (diagramShortComplex S).map colim ≅ sumShortComplex S :=
  ShortComplex.isoMk (sumColimitIso (fun i => (S i).X₁))
    (sumColimitIso (fun i => (S i).X₂)) (sumColimitIso (fun i => (S i).X₃)) (by
      change (sumColimitIso _).hom ≫ sumSheafMap _ =
        colim.map (Discrete.natTrans (F:=Discrete.functor (fun i => (S i).X₁))
      (G:=Discrete.functor (fun i => (S i).X₂)) (fun i => (S i.as).f)) ≫ (sumColimitIso _).hom
      apply colimit.hom_ext
      intro i
      rw [sumColimitIso_inj_assoc,sumSheafMap_inj,colimit.ι_map_assoc,sumColimitIso_inj] <;> rfl)
    (by
      change (sumColimitIso _).hom ≫ sumSheafMap _ =
        colim.map (Discrete.natTrans (F:=Discrete.functor (fun i => (S i).X₂))
      (G:=Discrete.functor (fun i => (S i).X₃)) (fun i => (S i.as).g)) ≫ (sumColimitIso _).hom
      apply colimit.hom_ext
      intro i
      rw [sumColimitIso_inj_assoc,sumSheafMap_inj,colimit.ι_map_assoc,sumColimitIso_inj] <;> rfl)
theorem sumShortExact (S : ι → ShortComplex (Sheaf X.smallEtaleTopology Ab.{u})) (h : ∀ i, (S i).ShortExact) :
    (sumShortComplex S).ShortExact := by
  apply (ShortComplex.shortExact_iff_of_iso (sumShortComplexIso S)).1
  exact (diagramShortExact S h).map_of_exact colim
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCoproductExactness
end
