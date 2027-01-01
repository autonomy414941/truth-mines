module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImageNeighborhoods
public import Mathlib.CategoryTheory.Abelian.RightDerived
/-!
# Stalk formula and exactness of finite étale-site direct image

Stacks Project, Lemma 59.55.2 (tag 03QP), for abelian sheaves: if a scheme morphism
is finite, its small étale direct-image stalk at an algebraically closed geometric
point is the product of the actual upstairs stalks over the finite set of lifts.
The canonical map is restriction on each pointed neighborhood followed by taking
the germ. Surjectivity and injectivity use simultaneous refinement and the genuine
finite coproduct of affine étale neighborhoods.

The product formula and the conservative family of algebraically closed geometric
points imply exactness and vanishing of every positive right-derived direct image.
The finite morphism need not be étale or unramified. This is not the proper base
change theorem for arbitrary proper morphisms.
-/

@[expose] public section
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open GrothendieckTopology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteAffineNeighborhoods TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImageNeighborhoods
noncomputable section
universe u
set_option maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImage
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X)

section StalkFormula
open ClosedImmersionDirectImage
variable [IsFinite f] [IsAlgClosed Ω]

theorem affineRefinement {V : X.Etale} (v : (Φ s).fiber.obj V) :
    ∃ (U : X.Etale) (_ : IsAffine U.left) (h : U ⟶ V)
      (u : (Φ s).fiber.obj U), (Φ s).fiber.map h u = v := by
  obtain ⟨P,⟨a⟩⟩ := affineInclusion_exists s ((Φ s).fiber.elementsMk V v)
  exact ⟨stageScheme s (op P),stageAffine s (op P),a.hom,P.val,a.map_val⟩

theorem affineRepresentative (F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (x : ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj F) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (v : (Φ s).fiber.obj V) (y : F.obj (op V)),
      (Φ s).toPresheafFiber V v F y = x := by
  obtain ⟨U,u,a,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective x
  obtain ⟨V,hV,h,v,hv⟩ := affineRefinement s u
  refine ⟨V,hV,v,F.map h.op a,?_⟩
  rw [← ConcreteCategory.comp_apply,Point.toPresheafFiber_w,hv]

variable (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})

def directStalkEval (z : Lift s f) :
    ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj ⟶ ((Φ z.left).presheafFiber (A:=AddCommGrpCat.{u})).obj F.obj :=
  (Φ s).presheafFiberDesc (fun V v =>
    (Φ z.left).toPresheafFiber ((etaleBase f).obj V) (baseLift s f v z) F.obj) (by
      intro V W h v
      change F.obj.map ((etaleBase f).map h).op ≫
        (Φ z.left).toPresheafFiber _ (baseLift s f v z) F.obj =
        (Φ z.left).toPresheafFiber _ (baseLift s f ((Φ s).fiber.map h v) z) F.obj
      rw [← baseLift_natural s f v h z]
      exact Point.toPresheafFiber_w _ _ _ _)

@[reassoc] theorem directStalkEval_germ (z : Lift s f)
    {V : X.Etale} (v : (Φ s).fiber.obj V) :
    (Φ s).toPresheafFiber V v ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj ≫ directStalkEval s f F z =
      (Φ z.left).toPresheafFiber ((etaleBase f).obj V) (baseLift s f v z) F.obj :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

/-- The canonical evaluation morphism from the direct-image stalk to the product of the
actual lifted stalks. -/
def finiteDirectImageStalkMap :
    ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj ⟶
      AddCommGrpCat.of (∀ z : Lift s f, ((Φ z.left).presheafFiber (A:=AddCommGrpCat.{u})).obj F.obj) :=
  AddCommGrpCat.ofHom (AddMonoidHom.pi (fun z => (directStalkEval s f F z).hom))

theorem finiteStalkMap_eval (z : Lift s f) {V : X.Etale} (v : (Φ s).fiber.obj V)
    (y : ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj.obj (op V)) :
    finiteDirectImageStalkMap s f F ((Φ s).toPresheafFiber V v ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj y) z =
      (Φ z.left).toPresheafFiber _ (baseLift s f v z) F.obj y := by
  change directStalkEval s f F z ((Φ s).toPresheafFiber V v ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj y) = _
  rw [← ConcreteCategory.comp_apply,directStalkEval_germ]
  rfl

theorem finiteStalkMap_natural {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G)
    (x : ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj) (z : Lift s f) :
    finiteDirectImageStalkMap s f G
      ((Φ s).presheafFiber.map ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).map a).hom x) z =
      (Φ z.left).presheafFiber.map a.hom (finiteDirectImageStalkMap s f F x z) := by
  obtain ⟨V,v,y,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective x
  rw [Point.toPresheafFiber_naturality_apply, finiteStalkMap_eval, finiteStalkMap_eval,
    Point.toPresheafFiber_naturality_apply]
  rfl

end StalkFormula
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImage

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImage
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X)

section StalkFormula
variable [IsFinite f] [IsAlgClosed Ω]
variable (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
-- The actual finite family of lift points indexes sections of a finite coproduct.
theorem finiteStalkMap_surjective : Function.Surjective (finiteDirectImageStalkMap s f F) := by
  classical
  letI : Finite (Lift s f) := finiteGlobalLifts s f
  intro x
  choose W w a ha using fun z : Lift s f => (Φ z.left).toPresheafFiber_jointly_surjective (P:=F.obj) (x z)
  obtain ⟨V,hV,h,v,hv⟩ := affineRefinement s (terminalPoint s)
  letI : IsAffine V.left := hV
  let B := (etaleBase f).obj V
  let T (z : Lift s f) : Y.Etale :=
    Scheme.Etale.mk (pullback.fst (W z).hom B.hom ≫ (W z).hom)
  let t₁ (z : Lift s f) : T z ⟶ W z := MorphismProperty.Over.homMk (pullback.fst _ _) rfl
  let t₂ (z : Lift s f) : T z ⟶ B := MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm
  let p (z : Lift s f) : (Φ z.left).fiber.obj (T z) :=
    Over.homMk (pullback.lift (w z).left (baseLift s f v z).left
      ((Over.w (w z)).trans (Over.w (baseLift s f v z)).symm)) (by
      change pullback.lift (w z).left (baseLift s f v z).left
        ((Over.w (w z)).trans (Over.w (baseLift s f v z)).symm) ≫
          pullback.fst (W z).hom B.hom ≫ (W z).hom = z.left
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (W z).hom) (pullback.lift_fst _ _ _)).trans (Over.w (w z))))
  choose W' hW k w' hw using fun z : Lift s f => affineRefinement z.left (p z)
  letI : ∀ z, IsAffine (W' z).left := hW
  let b (z : Lift s f) := F.obj.map ((k z) ≫ t₁ z).op (a z)
  have hb (z : Lift s f) : (Φ z.left).toPresheafFiber (W' z) (w' z) F.obj (b z) = x z := by
    rw [← ConcreteCategory.comp_apply,Point.toPresheafFiber_w]
    have hw₁ : (Φ z.left).fiber.map (k z ≫ t₁ z) (w' z) = w z := by
      rw [Functor.map_comp,ConcreteCategory.comp_apply,hw]
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    rw [hw₁,ha]
  let C := sigmaEtale W'
  letI : IsAffine C.left := sigmaEtaleAffine W'
  let e : C ⟶ B := sigmaEtaleDesc W' (fun z => k z ≫ t₂ z)
  let r (z : Lift s f) := (Φ z.left).fiber.map (sigmaEtaleInclusion W' z) (w' z)
  have hr (z : Lift s f) : (Φ z.left).fiber.map e (r z) = baseLift s f v z := by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,sigmaEtaleInclusion_desc,
      Functor.map_comp,ConcreteCategory.comp_apply,hw]
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  obtain ⟨U,i,u,g,hu,hg,hpoint⟩ := prolongPointed s f v C e r hr
  let c := (sigmaEtaleSections W' F).symm b
  refine ⟨(Φ s).toPresheafFiber U u ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj (F.obj.map g.op c),?_⟩
  funext z
  rw [finiteStalkMap_eval,← ConcreteCategory.comp_apply,Point.toPresheafFiber_w,hpoint]
  have hrestrict : F.obj.map (sigmaEtaleInclusion W' z).op c = b z :=
    congrFun ((sigmaEtaleSections W' F).apply_symm_apply b) z
  rw [← hb z,← hrestrict,← ConcreteCategory.comp_apply,Point.toPresheafFiber_w]

theorem finiteStalkMap_ker_eq_zero
    (x : ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj)
    (hx : finiteDirectImageStalkMap s f F x = 0) : x = 0 := by
  classical
  letI : Finite (Lift s f) := finiteGlobalLifts s f
  obtain ⟨V,hV,v,y,rfl⟩ := affineRepresentative s ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj x
  letI : IsAffine V.left := hV
  let B := (etaleBase f).obj V
  have hz (z : Lift s f) : (Φ z.left).toPresheafFiber B (baseLift s f v z) F.obj y =
      (Φ z.left).toPresheafFiber B (baseLift s f v z) F.obj 0 := by
    rw [← finiteStalkMap_eval,map_zero,hx]
    rfl
  choose W a w hw hzero using fun z : Lift s f =>
    ((Φ z.left).toPresheafFiber_eq_iff' (P:=F.obj) B (baseLift s f v z) y 0).mp (hz z)
  choose W' hW k w' hw' using fun z : Lift s f => affineRefinement z.left (w z)
  letI : ∀ z, IsAffine (W' z).left := hW
  let C := sigmaEtale W'
  letI : IsAffine C.left := sigmaEtaleAffine W'
  let e : C ⟶ B := sigmaEtaleDesc W' (fun z => k z ≫ a z)
  let r (z : Lift s f) := (Φ z.left).fiber.map (sigmaEtaleInclusion W' z) (w' z)
  have hr (z : Lift s f) : (Φ z.left).fiber.map e (r z) = baseLift s f v z := by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,sigmaEtaleInclusion_desc,
      Functor.map_comp,ConcreteCategory.comp_apply,hw',hw]
  obtain ⟨U,i,u,g,hu,hg,hpoint⟩ := prolongPointed s f v C e r hr
  have he : F.obj.map e.op y = 0 := by
    apply (sigmaEtaleSections W' F).injective
    rw [map_zero]
    funext z
    change F.obj.map (sigmaEtaleInclusion W' z).op (F.obj.map e.op y) = 0
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,sigmaEtaleInclusion_desc,
      op_comp,Functor.map_comp,ConcreteCategory.comp_apply,hzero,map_zero,map_zero]
  have hy : F.obj.map ((etaleBase f).map i).op y = 0 := by
    rw [← hg,op_comp,Functor.map_comp,ConcreteCategory.comp_apply,he,map_zero]
  change (Φ s).toPresheafFiber V v ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj y = 0
  rw [← hu,← Point.toPresheafFiber_w,ConcreteCategory.comp_apply]
  change (Φ s).toPresheafFiber U u ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj (F.obj.map ((etaleBase f).map i).op y) = 0
  rw [hy,map_zero]

theorem finiteStalkMap_isIso : IsIso (finiteDirectImageStalkMap s f F) := by
  have h : Function.Injective (finiteDirectImageStalkMap s f F) := by
    intro a b h
    apply sub_eq_zero.mp
    apply finiteStalkMap_ker_eq_zero s f F
    rw [map_sub,h,sub_self]
  letI : Mono (finiteDirectImageStalkMap s f F) := (AddCommGrpCat.mono_iff_injective _).2 h
  letI : Epi (finiteDirectImageStalkMap s f F) := (AddCommGrpCat.epi_iff_surjective _).2 (finiteStalkMap_surjective s f F)
  exact isIso_of_mono_of_epi _

/-- Stacks 59.55.2, abelian case: for an arbitrary finite morphism and algebraically
closed geometric point, the direct-image stalk is the product of the actual upstairs
stalks over the finite set of geometric lifts. -/
def finiteDirectImageStalkFormula :
    ((Φ s).presheafFiber (A:=AddCommGrpCat.{u})).obj ((etaleDirectImage (C:=AddCommGrpCat.{u}) f).obj F).obj ≅
      AddCommGrpCat.of (∀ z : Lift s f, ((Φ z.left).presheafFiber (A:=AddCommGrpCat.{u})).obj F.obj) := by
  letI := finiteStalkMap_isIso s f F
  exact asIso (finiteDirectImageStalkMap s f F)

end StalkFormula

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImage

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImage
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X)

section Exactness
open ClosedImmersionDirectImage
variable [IsFinite f]

/-- A finite map has finitely many lifts of each algebraically closed geometric point. -/
theorem finiteGeometricLifts [IsAlgClosed Ω] : Finite (Lift s f) :=
  finiteGlobalLifts s f

abbrev algebraicallyClosedPoint (p : X) :
    Spec (.of (AlgebraicClosure (X.residueField p))) ⟶ X :=
  (SpecToEquivOfField (AlgebraicClosure (X.residueField p)) X).symm
    ⟨p,CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩

theorem algebraicallyClosedPointsConservative :
    (ObjectProperty.ofObj (fun p : X => pointSmallEtale (algebraicallyClosedPoint p))).IsConservativeFamilyOfPoints :=
  isConservative_pointSmallEtale _ (by
    ext p
    simp only [Equiv.invFun_as_coe,Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨p,default,by simp [algebraicallyClosedPoint,SpecToEquivOfField]⟩)

theorem finiteDirectImagePreservesEpis : (etaleDirectImage (C:=AddCommGrpCat.{u}) f).PreservesEpimorphisms where
  preserves {F G} a ha := by
    rw [((algebraicallyClosedPointsConservative (X:=X)).jointlyReflectEpimorphisms AddCommGrpCat.{u}).epi_iff]
    rintro ⟨Φ',⟨p⟩⟩
    let t := algebraicallyClosedPoint p
    change Epi ((Φ t).sheafFiber.map ((etaleDirectImage f).map a))
    change Epi ((Φ t).presheafFiber.map ((etaleDirectImage f).map a).hom)
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    choose b hb using fun z : Lift t f =>
      (AddCommGrpCat.epi_iff_surjective ((Φ z.left).sheafFiber.map a)).mp inferInstance
        (finiteDirectImageStalkMap t f G y z)
    obtain ⟨x,hx⟩ := finiteStalkMap_surjective t f F b
    refine ⟨x,?_⟩
    letI := finiteStalkMap_isIso t f G
    apply (AddCommGrpCat.mono_iff_injective (finiteDirectImageStalkMap t f G)).mp inferInstance
    funext z
    rw [finiteStalkMap_natural t f a x z,hx]
    exact hb z

theorem finiteDirectImagePreservesHomology : (etaleDirectImage (C:=AddCommGrpCat.{u}) f).PreservesHomology := by
  letI := finiteDirectImagePreservesEpis f
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Stacks 59.55.2: actual étale direct image under a finite morphism is exact. -/
theorem finiteDirectImage_shortExact {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})}
    (h : S.ShortExact) : (S.map (etaleDirectImage f)).ShortExact := by
  letI := finiteDirectImagePreservesEpis f
  letI := finiteDirectImagePreservesHomology f
  let := h.mono_f
  let := h.epi_g
  refine ShortComplex.ShortExact.mk' (h.exact.map _) ?_ ?_
  · change Mono ((etaleDirectImage f).map S.f)
    infer_instance
  · change Epi ((etaleDirectImage f).map S.g)
    infer_instance

/-- All positive right derived direct images vanish for an arbitrary finite map. -/
theorem higherFiniteDirectImageZero (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    IsZero (((etaleDirectImage (C:=AddCommGrpCat.{u}) f).rightDerived (n+1)).obj F) := by
  letI := finiteDirectImagePreservesHomology f
  let I := injectiveResolution F
  let D := etaleDirectImage (C:=AddCommGrpCat.{u}) f
  have h : IsZero (I.cocomplex.homology (n+1)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (I.cocomplex_exactAt_succ n)
  have h' := D.map_isZero h
  have h'' : IsZero (((D.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology (n+1)) :=
    h'.of_iso ((I.cocomplex.sc (n+1)).mapHomologyIso D)
  exact h''.of_iso (I.isoRightDerivedObj D (n+1))
end Exactness

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteDirectImage
