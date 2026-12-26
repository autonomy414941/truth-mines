module

public import TruthMines.Core.Geometry.EtaleMotives.EtaleHigherDirectImage
public import TruthMines.Core.Geometry.EtaleMotives.EtaleSeparatedShriekDirect
public import TruthMines.Core.Geometry.EtaleMotives.FieldGmCohomology
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Etale.Field
public import TruthMines.Core.FieldTheory.C1.FiniteExtension
public import TruthMines.Core.Geometry.EtaleMotives.FiniteDirectImage
public import TruthMines.Core.Geometry.EtaleMotives.FieldAffineEtaleSite
public import TruthMines.Core.Geometry.EtaleMotives.EtaleStalkExactness
public import TruthMines.Core.CategoryTheory.DerivedAcyclicVanishing

/-!
# EtaleFieldGmDirectVanishing

Higher direct images of the multiplicative group on spectra of C1 fields. The actual affine étale pullbacks are finite products of finite separable field extensions; their cohomology vanishes, and the geometric stalk formula yields the vanishing of all positive higher direct images.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 600000

section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme HomologicalComplex
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.Geometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.Geometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleSeparatedShriekDirect
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.AcyclicResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleSplitCohomology
variable {X U : Scheme.{u}} (f : U ⟶ X) [Etale f]
def gmEtaleInverseIso :
    (etaleInverseImage f Ab.{u}).obj (gmSheaf X) ≅ gmSheaf U := by
  refine (etaleInverseRestrictionIso f Ab.{u}).app (gmSheaf X) ≪≫ ?_
  refine ⟨⟨{ app := fun V => 𝟙 _, naturality := by intros; rfl }⟩,
    ⟨{ app := fun V => 𝟙 _, naturality := by intros; rfl }⟩, ?_, ?_⟩
  all_goals ext V x; rfl

variable {ι : Type u} (V : ι → X.Etale)
    (j : ∀ i, V i ⟶ terminalEtale X)
    (e : (∐ fun i => (V i).left) ≅ X)
    (he : ∀ i, Sigma.ι (fun i => (V i).left) i ≫ e.hom = (j i).left)
    (F : Sheaf X.smallEtaleTopology Ab.{u})
def S (n : ℕ) := splitSectionsEquiv V j e he ((injectiveResolution F).cocomplex.X n)
abbrev ΓC := ((globalSections X).mapHomologicalComplex (.up ℕ)).obj (injectiveResolution F).cocomplex
abbrev ΓCi (i : ι) := ((etaleSectionsAt (V i)).mapHomologicalComplex (.up ℕ)).obj (injectiveResolution F).cocomplex
theorem S_d (n m : ℕ) (x : (ΓC F).X n) :
    S V j e he F m ((ΓC F).d n m x) = fun i => (ΓCi V F i).d n m (S V j e he F n x i) := by
  funext i
  change ((injectiveResolution F).cocomplex.X m).obj.map (j i).op
    (((injectiveResolution F).cocomplex.d n m).hom.app (op (terminalEtale X)) x) =
    ((injectiveResolution F).cocomplex.d n m).hom.app (op (V i))
      (((injectiveResolution F).cocomplex.X n).obj.map (j i).op x)
  exact congrArg (fun k => k x) (((injectiveResolution F).cocomplex.d n m).hom.naturality (j i).op).symm

include he in
theorem split_exact (n : ℕ) (h : ∀ i, (ΓCi V F i).ExactAt (n+1)) :
    (ΓC F).ExactAt (n+1) := by
  rw [(ΓC F).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
  apply (ShortComplex.ab_exact_iff _).2
  intro x hx
  have hi (i : ι) : (ΓCi V F i).d (n+1) (n+2) (S V j e he F (n+1) x i) = 0 := by
    have hd := congrArg (fun g => g i) (S_d V j e he F (n+1) (n+2) x)
    change (ΓC F).d (n+1) (n+2) x = 0 at hx
    rw [hx,map_zero] at hd
    exact hd.symm
  have hh (i : ι) : ∃ y : (ΓCi V F i).X n,
      (ΓCi V F i).d n (n+1) y = S V j e he F (n+1) x i := by
    have h' := h i
    rw [(ΓCi V F i).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)] at h'
    exact (ShortComplex.ab_exact_iff _).1 h' _ (hi i)
  choose y hy using hh
  refine ⟨(S V j e he F n).symm y, ?_⟩
  apply (S V j e he F (n+1)).injective
  change S V j e he F (n+1) ((ΓC F).d n (n+1) ((S V j e he F n).symm y)) = _
  rw [S_d V j e he F n (n+1) _, AddEquiv.apply_symm_apply]
  funext i; exact hy i

include he in
theorem split_cohom_subsingleton (n : ℕ)
    (h : ∀ i, Subsingleton (etaleH (V i).left
      ((etaleInverseImage (V i).hom Ab.{u}).obj F) (n+1))) :
    Subsingleton (etaleH X F (n+1)) := by
  have hC (i : ι) : (ΓCi V F i).ExactAt (n+1) := by
    rw [exactAt_iff_isZero_homology]
    letI : Etale (V i).hom := (V i).prop
    let a := etaleObjectResolutionCohomologyIso (V i).hom (injectiveResolution F) (n+1)
    exact (AddCommGrpCat.isZero_iff_subsingleton.2 (h i)).of_iso a
  have H := (exactAt_iff_isZero_homology _ _).1 (split_exact V j e he F n hC)
  exact AddCommGrpCat.isZero_iff_subsingleton.1
    (H.of_iso (injectiveResolutionSectionsHIso (injectiveResolution F) (isTerminalEtale X) (n+1)).symm)

end TruthMines.Core.Geometry.EtaleMotives.EtaleSplitCohomology
end

section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.FieldGmCohomology
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.Geometry.EtaleMotives.EtaleSplitCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleFiniteGmVanishing
variable {ι : Type} (L : ι → Type) [∀ i, Field (L i)] (X : Scheme.{0})
    (e : (∐ fun i => Spec (.of (L i))) ≅ X)
abbrev comp (i : ι) := Sigma.ι (fun i => Spec (.of (L i))) i ≫ e.hom
abbrev compEtale (i : ι) : X.Etale := Scheme.Etale.mk (comp L X e i)
abbrev compArrow (i : ι) : compEtale L X e i ⟶ terminalEtale X :=
  MorphismProperty.Over.homMk (comp L X e i) (by simp)
include e in
theorem gm_etale_split (hL : ∀ i, IsC1Field (L i)) (n : ℕ) :
    Subsingleton (etaleH X (gmSheaf X) (n+1)) := by
  apply split_cohom_subsingleton (compEtale L X e) (compArrow L X e) e (fun i => rfl)
  intro i
  let a := (Sheaf.functorH (Spec (.of (L i))).smallEtaleTopology (n+1)).mapIso
    (gmEtaleInverseIso (comp L X e i))
  letI : Subsingleton (↥((Sheaf.functorH (Spec (.of (L i))).smallEtaleTopology (n+1)).obj
      (gmSheaf (Spec (.of (L i)))))) := gmEtaleH_subsingleton_of_C1 (L i) (hL i) n
  exact a.addCommGroupIsoToAddEquiv.injective.subsingleton

end TruthMines.Core.Geometry.EtaleMotives.EtaleFiniteGmVanishing
end

section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleStalkExactness
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.FiniteDirectImage
open TruthMines.Core.Geometry.EtaleMotives.AffineEtalePointColimit
open GrothendieckTopology
open TruthMines.Core.Geometry.EtaleMotives.FieldGmCohomology
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.Geometry.EtaleMotives.EtaleSplitCohomology TruthMines.Core.Geometry.EtaleMotives.EtaleFiniteGmVanishing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGm
variable (K : Type) [Field K] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of K)) [Etale g] [IsAffine Y]
include g in
/-- The actual affine étale scheme over a C1 field is a finite
disjoint union of spectra of C1 fields. -/
theorem affineEtaleC1Components (hK : IsC1Field K) :
    ∃ (I : Type) (_ : Finite I) (L : I → Type) (hL : ∀ i, Field (L i)),
      letI := hL
      (∀ i, IsC1Field (L i)) ∧ Nonempty ((∐ fun i => Spec (.of (L i))) ≅ Y) := by
  let Z : Over (Spec (.of K)) := Over.mk g
  letI : IsAffine Z.left := ‹IsAffine Y›
  letI : Etale Z.hom := ‹Etale g›
  obtain ⟨A,⟨e⟩⟩ := (essImage_algSpec (G := Z)).mpr inferInstance
  letI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have he : Etale ((algSpec (.of K)).obj A).hom := by
    rw [← e.hom.w]
    exact inferInstanceAs (Etale (e.hom.left ≫ Z.hom))
  have he' : Etale (Spec.map (CommRingCat.ofHom (algebraMap K A.unop))) := he
  have hA : Algebra.Etale K A.unop := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he')
  obtain ⟨I,hi,L,hL,hAlg,q,hfin⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A.unop).1 hA
  let R (i : I) := CommRingCat.of (L i)
  let a := asIso (sigmaSpec R)
  let b := Scheme.Spec.mapIso (q.toRingEquiv.toCommRingCatIso.op)
  let c := (Over.forget _).mapIso e
  refine ⟨I,hi,L,hL,?_,⟨a ≪≫ b ≪≫ c⟩⟩
  intro i
  letI := (hfin i).1
  exact hK.finiteExtension

include g in
theorem gm_etale_affine (hK : IsC1Field K) (n : ℕ) :
    Subsingleton (etaleH Y (gmSheaf Y) (n+1)) := by
  obtain ⟨I,hi,L,hL,hC1,⟨e⟩⟩ := affineEtaleC1Components K g hK
  letI := hL
  exact gm_etale_split L Y e hC1 n

variable {X : Scheme.{0}} (f : Spec (.of K) ⟶ X)
theorem fieldMapAffine : IsAffineHom f := by
  constructor
  intro U hU
  by_cases h : (default : Spec (.of K)) ∈ f ⁻¹ᵁ U
  · have H : f ⁻¹ᵁ U = ⊤ := by
      ext x
      rw [Subsingleton.elim x (default : Spec (.of K))]
      simpa using h
    rw [H]
    exact isAffineOpen_top _
  · have H : f ⁻¹ᵁ U = ⊥ := by
      ext x
      rw [Subsingleton.elim x (default : Spec (.of K))]
      simpa using h
    rw [H]
    exact isAffineOpen_bot _

theorem affineBaseChange (V : X.Etale) [IsAffine V.left] :
    IsAffine ((etaleBase f).obj V).left := by
  letI : IsAffineHom f := fieldMapAffine K f
  change IsAffine (pullback V.hom f)
  letI : IsAffineHom (pullback.fst V.hom f) := MorphismProperty.pullback_fst _ _ inferInstance
  letI : IsAffine ((𝟭 Scheme).obj V.left) := ‹IsAffine V.left›
  exact isAffine_of_isAffineHom (pullback.fst V.hom f)

theorem higherLocalGmZero (V : X.Etale) [IsAffine V.left] (hK : IsC1Field K) (n : ℕ) :
    IsZero (((higherDirectImagePresheaf f (n+1)).obj (gmSheaf (Spec (.of K)))).obj (op V)) := by
  let W := (etaleBase f).obj V
  letI : Etale W.hom := W.prop
  letI : IsAffine W.left := affineBaseChange K f V
  letI : IsAffine ((𝟭 Scheme).obj W.left) := ‹IsAffine W.left›
  let e := (higherDirectImageLocalCohomNatIso f V (n+1)).app (gmSheaf (Spec (.of K)))
  let a := (Sheaf.functorH W.left.smallEtaleTopology (n+1)).mapIso
    (gmEtaleInverseIso W.hom)
  exact (AddCommGrpCat.isZero_iff_subsingleton.2 (gm_etale_affine K W.hom hK n)).of_iso (e ≪≫ a)

theorem higherFieldDirectZero_of_affine (F : Sheaf (Spec (.of K)).smallEtaleTopology Ab.{0})
    (q : ℕ)
    (h : ∀ (V : X.Etale) [IsAffine V.left],
      IsZero (((higherDirectImagePresheaf f q).obj F).obj (op V))) :
    IsZero (((etaleDirectImage (C:=Ab.{0}) f).rightDerived q).obj F) := by
  apply zero_of_geometricStalks
  intro Ω _ _ s
  let e := (higherDirectImageStalkIso f s q).app F
  apply IsZero.of_iso _ e
  apply AddCommGrpCat.isZero_iff_subsingleton.2
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  let P := (higherDirectImagePresheaf f q).obj F
  obtain ⟨U,u,y,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective (P:=P) x
  obtain ⟨Q,⟨a⟩⟩ := affineInclusion_exists s ((Φ s).fiber.elementsMk U u)
  let V := (affineInclusion s).obj Q |>.obj
  letI : IsAffine V.left := stageAffine s (op Q)
  have H := (AddCommGrpCat.isZero_iff_subsingleton.1 (h V)).elim (P.map a.hom.op y) 0
  have hv : (Φ s).fiber.map a.hom Q.val = u := a.map_val
  rw [← hv,← Point.toPresheafFiber_w,ConcreteCategory.comp_apply,H,map_zero]

theorem higherFieldDirectGmZero (hK : IsC1Field K) (n : ℕ) :
    IsZero (((etaleDirectImage (C:=Ab.{0}) f).rightDerived (n+1)).obj (gmSheaf (Spec (.of K)))) :=
  higherFieldDirectZero_of_affine K f _ (n+1) (fun V _ => higherLocalGmZero K f V hK n)

end TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGm
end
section
open CategoryTheory AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGm
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleFiniteGmVanishing
variable (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.Etale K A]
theorem gm_etale_algebra (hK : IsC1Field K) (n : ℕ) :
    Subsingleton (etaleH (Spec (.of A)) (gmSheaf (Spec (.of A))) (n+1)) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K A))
  letI : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.mpr inferInstance)
  exact gm_etale_affine K g hK n
end TruthMines.Core.Geometry.EtaleMotives.EtaleFiniteGmVanishing
end


section
open CategoryTheory Limits Opposite Abelian HomologicalComplex AlgebraicGeometry AlgebraicGeometry.Scheme
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.Geometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.FieldGmCohomology
open TruthMines.Core.Geometry.EtaleMotives.AcyclicResolution
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGm

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGlobal
section Generic
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [F.PreservesInjectiveObjects] [EnoughInjectives C]
variable {M : C} (I : InjectiveResolution M) (h : ∀ n : ℕ, IsZero ((F.rightDerived (n+1)).obj M))
def acyclicMappedResolution : InjectiveResolution (F.obj M) where
  cocomplex := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := F.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫
    (F.mapHomologicalComplex (.up ℕ)).map I.ι
  quasiIso := (quasiIso_iff_comp_left
    ((singleMapHomologicalComplex F (.up ℕ) 0).app M).inv _).2
      (TruthMines.Core.CategoryTheory.mapInjectiveResolution_quasiIso_of_vanishing F I h)
end Generic
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X)
local instance directPreservesInjectives : (etaleDirectImage (C:=Ab.{u}) i).PreservesInjectiveObjects := by
  let L := etaleInverseImage i Ab.{u}
  let : PreservesLimitsOfShape WalkingCospan L := (inverseAbPreservesFiniteLimits i).preservesFiniteLimits WalkingCospan
  let : L.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape L
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (etaleInverseAdjunction i Ab.{u})

def directImageAcyclicHiso (G : Sheaf Z.smallEtaleTopology Ab.{u})
    (h : ∀ n : ℕ, IsZero (((etaleDirectImage (C:=Ab.{u}) i).rightDerived (n+1)).obj G))
    (n : ℕ) : Sheaf.H ((etaleDirectImage i).obj G) n ≃+ Sheaf.H G n := by
  let I := injectiveResolution G
  let J := acyclicMappedResolution (etaleDirectImage i) I h
  let E : resolutionSections (T:=terminalEtale X) J.cocomplex ≅
      resolutionSections (T:=terminalEtale Z) I.cocomplex :=
    (Functor.mapHomologicalComplexCompIso (directImageSectionsIso i) (.up ℕ)).app I.cocomplex
  exact ((injectiveResolutionSectionsHIso J (isTerminalEtale X) n).symm ≪≫
    (homologyFunctor Ab.{u} (.up ℕ) n).mapIso E ≪≫
    injectiveResolutionSectionsHIso I (isTerminalEtale Z) n).addCommGroupIsoToAddEquiv

variable (K : Type) [Field K] {T : Scheme.{0}} (f : Spec (.of K) ⟶ T)
theorem fieldDirectGmGlobalZero (hK : IsC1Field K) (n : ℕ) :
    Subsingleton (etaleH T ((etaleDirectImage f).obj (gmSheaf (Spec (.of K)))) (n+1)) := by
  letI := gmEtaleH_subsingleton_of_C1 K hK n
  exact (directImageAcyclicHiso f _ (higherFieldDirectGmZero K f hK) (n+1)).injective.subsingleton

end TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGlobal
end
