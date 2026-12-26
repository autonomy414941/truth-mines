module
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.MorphismProperty.CommaSites
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Unramified.LocalStructure
public import TruthMines.Core.Geometry.EtaleMotives.EtaleSite
/-!
# Direct image and geometric stalks for a closed immersion

The base-change functor between the actual small étale sites is continuous.
For a closed immersion, every geometric point of the closed image has a
unique scheme-theoretic lift from the very same spectrum. Base change
of pointed étale neighborhoods is initial there, so the direct image
stalk identifies naturally, by its germ maps, with the stalk at the lift.
Outside the image the stalk is terminal (zero for abelian sheaves).

The local lifting proof uses standard étale presentations over a
surjective ring map and ordinary open restrictions. Parallel pointed
maps are equalized by restricting the open diagonal in the closed
fiber. Thus no lifting or cofinality hypothesis is postulated.
The resulting stalk formula is valid for sets, abelian groups, and
more generally coefficients admitting the relevant small colimits.
For abelian sheaves it also proves preservation of short exact sequences.

References: Stacks Project, Lemmas 10.143.10 and 59.46.2--3
(tags 04FW and 04FX).
-/

@[expose] public section
open Polynomial
open scoped TensorProduct
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Lift a standard étale presentation across a surjective ring map, allowing an equivalent presentation on the closed fiber. -/
theorem liftEtalePair (hs : Function.Surjective (algebraMap R S)) (P : StandardEtalePair S) :
    ∃ Q : StandardEtalePair R, Nonempty ((Q.map (algebraMap R S)).Ring ≃ₐ[S] P.Ring) := by
  obtain ⟨F, hF, _, hFm⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap R S)
    (p := P.f) (by
      rw [lifts_iff_coeff_lifts]
      exact fun n => hs _) P.monic_f
  obtain ⟨G, hG⟩ := (Polynomial.map_surjective _ hs) P.g
  let Q : StandardEtalePair R :=
    { f := F, monic_f := hFm, g := F.derivative * G
      cond := ⟨G, 0, 1, by simp⟩ }
  let Q' := Q.map (algebraMap R S)
  have hf : Q'.f = P.f := hF
  have hg : Q'.g = P.f.derivative * P.g := by
    dsimp [Q', Q]
    rw [StandardEtalePair.map_g, Polynomial.map_mul, ← Polynomial.derivative_map, hF, hG]
  have h1 : Q'.HasMap P.X := by
    constructor
    · rw [hf]; exact P.hasMap_X.1
    · rw [hg, map_mul]
      exact P.hasMap_X.isUnit_derivative_f.mul P.hasMap_X.2
  have h2 : P.HasMap Q'.X := by
    constructor
    · rw [← hf]; exact Q'.hasMap_X.1
    · have hu := Q'.hasMap_X.2
      rw [hg, map_mul] at hu
      exact isUnit_of_mul_isUnit_right hu
  let a := Q'.lift P.X h1
  let b := P.lift Q'.X h2
  refine ⟨Q, ⟨AlgEquiv.ofAlgHom a b ?_ ?_⟩⟩
  · apply P.hom_ext
    simp [a, b]
  · apply Q'.hom_ext
    simp [a, b]; rfl

/-- A standard étale algebra over the quotient is a genuine base change of one over the source. -/
theorem liftStandardEtale {A : Type u} [CommRing A] [Algebra S A]
    [Algebra.IsStandardEtale S A] (hs : Function.Surjective (algebraMap R S)) :
    ∃ Q : StandardEtalePair R, Nonempty ((S ⊗[R] Q.Ring) ≃ₐ[S] A) := by
  let P := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := S) (S := A) |>.some
  obtain ⟨Q, ⟨e⟩⟩ := liftEtalePair hs P.P
  let D : StandardEtalePresentation R Q.Ring :=
    ⟨Q, Q.X, Q.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  exact ⟨Q, ⟨(D.baseChange (T := S)).equivRing.trans (e.trans P.equivRing.symm)⟩⟩

open AlgebraicGeometry CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- An affine pointed étale neighborhood has a smaller neighborhood lifted across the closed quotient. -/
theorem affineEtaleNeighborhoodLift {A Ω : Type u} [CommRing A] [Field Ω]
    [Algebra S A] [Algebra.Etale S A]
    (hs : Function.Surjective (algebraMap R S)) (y : Spec (.of Ω) ⟶ Spec (.of A)) :
    ∃ (W : Scheme.{u}) (w : W ⟶ Spec (.of R)) (_ : Etale w)
      (b : pullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) w ⟶ Spec (.of A))
      (y' : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) w),
      IsOpenImmersion b ∧
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) = pullback.fst _ _ ∧
      y' ≫ b = y := by
  let x : PrimeSpectrum A := y default
  let : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨f, hf, hE⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := S) x.asIdeal
  let := hE
  let v := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))
  have hv : Set.range y ⊆ Set.range v := by
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a default]
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away f)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact hf
  let y₀ := IsOpenImmersion.lift v y hv
  obtain ⟨Q, ⟨e⟩⟩ := liftStandardEtale (A := Localization.Away f) hs
  let w := Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))
  have hw : Etale w := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    change RingHom.Etale (algebraMap R Q.Ring)
    rw [RingHom.etale_algebraMap]
    infer_instance
  let j := pullbackSpecIso R S Q.Ring
  let k := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have : IsIso (CommRingCat.ofHom e.symm.toRingHom) := by
    exact inferInstanceAs (IsIso (e.symm.toRingEquiv.toCommRingCatIso.hom))
  have : IsIso k := inferInstanceAs (IsIso (Spec.map _))
  refine ⟨_, w, hw, j.hom ≫ k ≫ v, y₀ ≫ inv k ≫ j.inv, inferInstance, ?_, ?_⟩
  · have he : k ≫ v ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) =
        Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] Q.Ring))) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      change e.symm (algebraMap A (Localization.Away f) (algebraMap S A a)) = _
      rw [← IsScalarTower.algebraMap_apply S A (Localization.Away f)]
      exact e.symm.commutes a
    simp only [Category.assoc, he]
    exact pullbackSpecIso_hom_fst' R S Q.Ring
  · simp [y₀, IsOpenImmersion.lift_fac]

open TopologicalSpace
/-- Local lifting of an étale neighborhood over a closed immersion of arbitrary schemes. -/
theorem etaleNeighborhoodLift {X Z V : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (v : V ⟶ Z) [Etale v] {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ V) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (_ : Etale w)
      (b : pullback i w ⟶ V) (y' : Spec (.of Ω) ⟶ pullback i w),
      IsOpenImmersion b ∧ b ≫ v = pullback.fst _ _ ∧ y' ≫ b = y := by
  obtain ⟨R, u, huO, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := i (v (y default))) (U := ⊤) (by simp)
  obtain ⟨I, e, hq⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.snd i u))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let p := e.inv ≫ pullback.fst i u
  have hq' : e.inv ≫ pullback.snd i u = q := by rw [hq, Iso.inv_hom_id_assoc]
  have hp : IsPullback p q i u :=
    (IsPullback.of_hasPullback i u).of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [p]) (by simpa using hq') (by simp) (by simp)
  have : IsOpenImmersion p := inferInstance
  have hp' : v (y default) ∈ p.opensRange := by
    change v (y default) ∈ Set.range p
    have h : Set.range p = Set.range (pullback.fst i u) := by
      change Set.range ((pullback.fst i u) ∘ e.inv) = _
      rw [Set.range_comp, Set.range_eq_univ.mpr (e.inv.surjective), Set.image_univ]
    rw [h, IsOpenImmersion.range_pullbackFst]
    exact hx
  obtain ⟨A, a, haO, hy, ha⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y default) (U := v ⁻¹ᵁ p.opensRange) hp'
  have hab : Set.range (a ≫ v) ⊆ Set.range p := by
    rintro _ ⟨t,rfl⟩
    have h := ha (Set.mem_range_self t)
    exact h
  let b := IsOpenImmersion.lift p (a ≫ v) hab
  have hb : b ≫ p = a ≫ v := IsOpenImmersion.lift_fac _ _ _
  have : Etale (b ≫ p) := hb ▸ inferInstanceAs (Etale (a ≫ v))
  have : Etale b := Etale.of_comp b p
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective b
  let : Algebra (R ⧸ I) A := ψ.hom.toAlgebra
  have : Algebra.Etale (R ⧸ I) A := by
    have h : Etale (Spec.map ψ) := hψ ▸ (inferInstance : Etale b)
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h
    exact h
  have hy' : Set.range y ⊆ Set.range a := by
    rintro _ ⟨t,rfl⟩
    rwa [Subsingleton.elim t default]
  let y₀ := IsOpenImmersion.lift a y hy'
  obtain ⟨W,w,hw,b₀,y₁,hb₁,hb₂,hb₃⟩ := affineEtaleNeighborhoodLift
    (R := R) (S := R ⧸ I) (A := A) (Ideal.Quotient.mk_surjective) y₀
  have he : IsPullback (pullback.fst q w ≫ p) (pullback.snd q w) i (w ≫ u) :=
    (IsPullback.of_hasPullback q w).paste_horiz hp
  let j := he.isoPullback
  refine ⟨W,w ≫ u,inferInstance, j.inv ≫ b₀ ≫ a, y₁ ≫ j.hom, inferInstance, ?_, ?_⟩
  · have h : b₀ ≫ a ≫ v = pullback.fst q w ≫ p := by
      have h' : b₀ ≫ Spec.map ψ = pullback.fst q w := hb₂
      rw [← hb, ← Category.assoc, ← hψ, h']
    simp only [Category.assoc, h]
    exact he.isoPullback_inv_fst
  · simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hb₃]
    exact IsOpenImmersion.lift_fac _ _ _

/-- Every point of an étale scheme over the closed subscheme belongs to
an open neighborhood obtained by base change: Stacks 59.46.2. -/
theorem etaleNeighborhoodCover {X Z V : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (v : V ⟶ Z) [Etale v] (p : V) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (_ : Etale w)
      (b : pullback i w ⟶ V), IsOpenImmersion b ∧
      b ≫ v = pullback.fst _ _ ∧ p ∈ Set.range b := by
  obtain ⟨W,w,hw,b,y',hb,hcomp,hy⟩ := etaleNeighborhoodLift i v (V.fromSpecResidueField p)
  refine ⟨W,w,hw,b,hb,hcomp, y' default, ?_⟩
  change (y' ≫ b) default = p
  rw [hy]
  apply Scheme.fromSpecResidueField_apply

end TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped ZeroObject
noncomputable section
universe u v w
namespace TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- Base change on the actual small étale sites. -/
abbrev etaleBase : X.Etale ⥤ Z.Etale :=
  MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{u}) ⊤ i

private def forgetIso :
    etaleBase i ⋙ Scheme.Etale.forget Z ≅ Scheme.Etale.forget X ⋙ Over.pullback i :=
  MorphismProperty.Over.pullbackCompForgetIso (P := (@Etale : MorphismProperty Scheme.{u})) (Q := ⊤) i

instance : PreservesFiniteLimits (etaleBase i) := by
  have : PreservesFiniteLimits (etaleBase i ⋙ Scheme.Etale.forget Z) :=
    preservesFiniteLimits_of_natIso (forgetIso i).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (etaleBase i) (Scheme.Etale.forget Z)

instance : RepresentablyFlat (etaleBase i) := flat_of_preservesFiniteLimits _

private lemma topo_eq_restricted (X : Scheme.{u}) :
    X.smallEtaleTopology = (Scheme.Etale.forget X).restrictedTopology (Scheme.etaleTopology.over X) := by
  rfl

instance : (etaleBase i).IsContinuous X.smallEtaleTopology Z.smallEtaleTopology := by
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro U S h
  have : (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) :=
    Scheme.locallyCoverDense_of_le (P := @Etale.{u}) (Q := @Etale.{u}) X le_rfl
  have : (Scheme.Etale.forget Z).LocallyCoverDense (Scheme.etaleTopology.over Z) :=
    Scheme.locallyCoverDense_of_le (P := @Etale.{u}) (Q := @Etale.{u}) Z le_rfl
  rw [topo_eq_restricted] at h ⊢
  rw [Functor.mem_restrictedTopology_iff] at h ⊢
  rw [← Sieve.functorPushforward_comp]
  have hF : S.functorPushforward (Scheme.Etale.forget X ⋙ Over.pullback i) ∈
      (Scheme.etaleTopology.over Z) ((Scheme.Etale.forget X ⋙ Over.pullback i).obj U) := by
    rw [Sieve.functorPushforward_comp]
    exact (GrothendieckTopology.coverPreserving_overPullback (J := Scheme.etaleTopology) i).cover_preserve h
  exact hF

/-- Direct image of sheaves by restriction along étale base change. -/
abbrev etaleDirectImage {C : Type w} [Category.{v} C] :
    Sheaf Z.smallEtaleTopology C ⥤ Sheaf X.smallEtaleTopology C :=
  (etaleBase i).sheafPushforwardContinuous C X.smallEtaleTopology Z.smallEtaleTopology

def etaleEmptyValue {C : Type w} [Category.{v} C] {W : Z.Etale} [IsEmpty W.left]
    (F : Sheaf Z.smallEtaleTopology C) : IsTerminal (F.obj.obj (op W)) := by
  have h : (⊥ : Sieve W) ∈ Z.smallEtaleTopology W := by
    have eq : (Sieve.ofArrows (fun e : Empty => e.elim : Empty → Z.Etale)
        (fun e => e.elim : ∀ e : Empty, e.elim ⟶ W)) = ⊥ := by
      rw [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty]
      simp
    rw [← eq, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_iff_forall.2 (fun t => isEmptyElim t)
  exact F.isTerminalOfBotCover W h

section Point
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)

/-- Base change preserves the geometric-point fiber functor at any fixed lift. -/
def pointBaseFiberIso :
    etaleBase i ⋙ (Scheme.pointSmallEtale z).fiber ≅
      (Scheme.pointSmallEtale (z ≫ i)).fiber :=
  NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun a => Over.homMk (a.left ≫ pullback.fst V.hom i) (by
        have ha : a.left ≫ pullback.snd V.hom i = z := Over.w a
        change (a.left ≫ pullback.fst V.hom i) ≫ V.hom = z ≫ i
        rw [Category.assoc, pullback.condition, ← Category.assoc, ha])
      invFun := fun b => Over.homMk (pullback.lift b.left z (Over.w b)) (by simp)
      left_inv := by
        intro a
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · simp
        · have ha : a.left ≫ pullback.snd V.hom i = z := Over.w a
          simpa using ha.symm
      right_inv := by
        intro b
        apply Over.OverMorphism.ext
        simp }) (by
    intro V W f
    apply ConcreteCategory.hom_ext
    intro a
    apply Over.OverMorphism.ext
    change (a.left ≫ ((etaleBase i).map f).left) ≫ pullback.fst W.hom i =
      (a.left ≫ pullback.fst V.hom i) ≫ f.left
    rw [MorphismProperty.Over.pullback_map_left]
    simp [Category.assoc])

/-- The induced functor of genuine pointed étale neighborhoods. -/
def pointedBase :
    (Scheme.pointSmallEtale (z ≫ i)).fiber.Elements ⥤
      (Scheme.pointSmallEtale z).fiber.Elements :=
  (pointBaseFiberIso i z).inv.mapElements ⋙ Functor.Elements.precomp
    (etaleBase i) (Scheme.pointSmallEtale z).fiber

end Point

open TopologicalSpace

/-- The direct image stalk off the closed image is terminal (Stacks 59.46.3). -/
def outsideStalkTerminal [IsClosedImmersion i] {C : Type w} [Category.{v} C]
    [HasColimitsOfSize.{u,u} C] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (hs : s default ∉ Set.range i)
    (F : Sheaf Z.smallEtaleTopology C) :
    IsTerminal ((Scheme.pointSmallEtale s).sheafFiber.obj ((etaleDirectImage i).obj F)) := by
  let Φ := Scheme.pointSmallEtale s
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V0 := Scheme.Etale.mk U.ι
  have hs' : Set.range s ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    obtain rfl : p = default := Subsingleton.elim _ _
    exact hs
  let y0 : Φ.fiber.obj V0 := Over.homMk (IsOpenImmersion.lift U.ι s hs')
    (IsOpenImmersion.lift_fac _ _ _)
  have hd0 : Disjoint (Set.range V0.hom) (Set.range i) := by
    change Disjoint (Set.range U.ι) _
    rw [Scheme.Opens.range_ι]
    exact Set.disjoint_left.2 (fun _ h1 h2 => h1 h2)
  letI : IsEmpty ((etaleBase i).obj V0).left := Scheme.isEmpty_pullback _ _ hd0
  let P := ((etaleDirectImage i).obj F).obj
  let H0 : IsTerminal (P.obj (op V0)) := etaleEmptyValue F
  let e := Φ.toPresheafFiber V0 y0 P
  have h : H0.from (Φ.presheafFiber.obj P) ≫ e = 𝟙 _ := by
    apply Φ.presheafFiber_hom_ext
    intro V y
    obtain ⟨W, g, g0, -⟩ := IsCofilteredOrEmpty.cone_objs
      (Φ.fiber.elementsMk V y) (Φ.fiber.elementsMk V0 y0)
    have hd : Disjoint (Set.range W.obj.hom) (Set.range i) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, rfl⟩ hi
      have e' : g0.hom.left ≫ U.ι = W.obj.hom := MorphismProperty.Over.w g0.hom
      have he : W.obj.hom t ∈ Set.range U.ι := ⟨g0.hom.left t, by erw [← Scheme.Hom.comp_apply, e']; rfl⟩
      rw [Scheme.Opens.range_ι] at he
      exact he hi
    let : IsEmpty ((etaleBase i).obj W.obj).left := Scheme.isEmpty_pullback _ _ hd
    let H : IsTerminal (P.obj (op W.obj)) := etaleEmptyValue F
    have hg : Φ.fiber.map g.hom W.val = y := g.map_val
    have hg0 : Φ.fiber.map g0.hom W.val = y0 := g0.map_val
    have hger := Φ.toPresheafFiber_w g.hom W.val P
    have hger0 := Φ.toPresheafFiber_w g0.hom W.val P
    rw [hg] at hger
    rw [hg0] at hger0
    have hcomp : H0.from (P.obj (op W.obj)) ≫ P.map g0.hom.op = 𝟙 _ := H.hom_ext _ _
    have he : H0.from (P.obj (op W.obj)) ≫ e = Φ.toPresheafFiber W.obj W.val P := by
      change P.map g0.hom.op ≫ Φ.toPresheafFiber W.obj W.val P = e at hger0
      rw [← hger0, ← Category.assoc, hcomp, Category.id_comp]
    rw [← hger, Category.comp_id]
    have hmor : (P.map g.hom.op ≫ Φ.toPresheafFiber W.obj W.val P) ≫
        H0.from (Φ.presheafFiber.obj P) = P.map g.hom.op ≫ H0.from (P.obj (op W.obj)) :=
      H0.hom_ext _ _
    rw [← Category.assoc, hmor, Category.assoc, he]
  change IsTerminal (Φ.presheafFiber.obj P)
  refine IsTerminal.ofUniqueHom (fun Y => H0.from Y ≫ e) (fun Y f => ?_)
  rw [← Category.comp_id f, ← h, ← Category.assoc]
  congr 1
  apply H0.hom_ext

/-- The abelian direct image stalk off the closed image is zero. -/
theorem outsideStalkZero [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (hs : s default ∉ Set.range i) (F : Sheaf Z.smallEtaleTopology Ab.{u}) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((etaleDirectImage i).obj F)) :=
  (isZero_zero Ab.{u}).of_iso
    ((outsideStalkTerminal i s hs F).uniqueUpToIso (HasZeroObject.zeroIsTerminal (C := Ab.{u})))

private def restrictPullbackMap {W : Scheme.{u}} (w : W ⟶ X) (U : W.Opens) :
    pullback (U.ι ≫ w) i ⟶ pullback w i :=
  pullback.lift (pullback.fst (U.ι ≫ w) i ≫ U.ι) (pullback.snd (U.ι ≫ w) i)
    (by simp [Category.assoc, pullback.condition])

private theorem equalizerNeighborhood [IsPreimmersion i] {W V : Scheme.{u}}
    (w : W ⟶ X) (v : V ⟶ Z) [Etale v] {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ pullback w i) (a b : pullback w i ⟶ V)
    (hab : a ≫ v = b ≫ v) (hy : y ≫ a = y ≫ b) :
    ∃ U : W.Opens, (y ≫ pullback.fst w i) default ∈ U ∧
      restrictPullbackMap i w U ≫ a = restrictPullbackMap i w U ≫ b := by
  let d := pullback.lift a b hab
  let m := pullback.fst d (pullback.diagonal v)
  let E := pullback d (pullback.diagonal v)
  have hm : m ≫ a = m ≫ b := by
    have h : m ≫ d ≫ pullback.fst v v =
        pullback.snd d (pullback.diagonal v) ≫ pullback.diagonal v ≫ pullback.fst v v := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    have h' : m ≫ d ≫ pullback.snd v v =
        pullback.snd d (pullback.diagonal v) ≫ pullback.diagonal v ≫ pullback.snd v v := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    simp [d] at h h'
    exact h.trans h'.symm
  have hdiag : y ≫ d = (y ≫ a) ≫ pullback.diagonal v := by
    apply pullback.hom_ext
    · simp [d]
    · simpa [d, Category.assoc] using hy.symm
  let q := pullback.fst w i
  obtain ⟨T,hT,hpre⟩ := (q.isEmbedding.isInducing.isOpen_iff).1
    (m.isOpenEmbedding.isOpen_range)
  let U : W.Opens := ⟨T,hT⟩
  have hU : (y ≫ q) default ∈ U := by
    change y default ∈ q ⁻¹' T
    rw [hpre]
    exact ⟨(pullback.lift y (y ≫ a) hdiag) default, by
      change (pullback.lift y (y ≫ a) hdiag ≫ m) default = _
      simp [m]⟩
  let r := restrictPullbackMap i w U
  have hr : Set.range r ⊆ Set.range m := by
    rintro _ ⟨t,rfl⟩
    rw [← hpre]
    change (r ≫ q) t ∈ U
    have hh : r ≫ q = pullback.fst (U.ι ≫ w) i ≫ U.ι := by simp [r, q, restrictPullbackMap]
    rw [hh, Scheme.Hom.comp_apply]
    change _ ∈ (U : Set W)
    rw [← Scheme.Opens.range_ι U]
    exact Set.mem_range_self _
  let k := IsOpenImmersion.lift m r hr
  have hk : k ≫ m = r := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U,hU,?_⟩
  change r ≫ a = r ≫ b
  rw [← hk, Category.assoc, hm, ← Category.assoc]

section Pointed
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)

/-- Every pointed neighborhood admits an arrow from a base-changed neighborhood. -/
theorem pointedBase_nonempty_hom [IsClosedImmersion i]
    (V : (Scheme.pointSmallEtale z).fiber.Elements) :
    ∃ W : (Scheme.pointSmallEtale (z ≫ i)).fiber.Elements,
      Nonempty ((pointedBase i z).obj W ⟶ V) := by
  let y : Spec (.of Ω) ⟶ V.obj.left := V.val.left
  have hy : y ≫ V.obj.hom = z := Over.w V.val
  obtain ⟨W,w,hw,b,y',_,hb,hy'⟩ := etaleNeighborhoodLift i V.obj.hom y
  let x := y' ≫ pullback.snd i w
  have hx : x ≫ w = z ≫ i := by
    rw [show z = y' ≫ pullback.fst i w by rw [← hy, ← hy', Category.assoc, hb]]
    simp [x, Category.assoc, pullback.condition]
  let W0 := Scheme.Etale.mk w
  let Wp := (Scheme.pointSmallEtale (z ≫ i)).fiber.elementsMk W0 (Over.homMk x hx)
  let m : pullback w i ⟶ V.obj.left := (pullbackSymmetry w i).hom ≫ b
  let f : (etaleBase i).obj W0 ⟶ V.obj :=
    MorphismProperty.Over.homMk m (by
      change m ≫ V.obj.hom = pullback.snd w i
      simp [m,hb]) (by simp)
  refine ⟨Wp, ⟨⟨f, ?_⟩⟩⟩
  apply Over.OverMorphism.ext
  change pullback.lift x z hx ≫ m = y
  have h : pullback.lift x z hx ≫ (pullbackSymmetry w i).hom = y' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
      rw [← hy, ← hy', Category.assoc, hb]
    · simp [x]
  change pullback.lift x z hx ≫ (pullbackSymmetry w i).hom ≫ b = y
  rw [← Category.assoc, h, hy']

private theorem pointedBase_parallel [IsPreimmersion i]
    {W : (Scheme.pointSmallEtale (z ≫ i)).fiber.Elements}
    {V : (Scheme.pointSmallEtale z).fiber.Elements}
    (a b : (pointedBase i z).obj W ⟶ V) :
    ∃ (W' : (Scheme.pointSmallEtale (z ≫ i)).fiber.Elements) (g : W' ⟶ W),
      (pointedBase i z).map g ≫ a = (pointedBase i z).map g ≫ b := by
  let w := W.obj.hom
  let v := V.obj.hom
  let t : Spec (.of Ω) ⟶ W.obj.left := W.val.left
  have ht : t ≫ w = z ≫ i := Over.w W.val
  let y : Spec (.of Ω) ⟶ pullback w i := pullback.lift t z ht
  let a₀ : pullback w i ⟶ V.obj.left := a.hom.left
  let b₀ : pullback w i ⟶ V.obj.left := b.hom.left
  have hab : a₀ ≫ v = b₀ ≫ v := (MorphismProperty.Over.w a.hom).trans
    (MorphismProperty.Over.w b.hom).symm
  have ha : y ≫ a₀ = V.val.left := congrArg Over.Hom.left a.map_val
  have hb : y ≫ b₀ = V.val.left := congrArg Over.Hom.left b.map_val
  obtain ⟨U,hU,h⟩ := equalizerNeighborhood i w v y a₀ b₀ hab (ha.trans hb.symm)
  have htU : Set.range t ⊆ Set.range U.ι := by
    rintro _ ⟨q,rfl⟩
    rw [Subsingleton.elim q default, Scheme.Opens.range_ι]
    simpa [y] using hU
  let t' := IsOpenImmersion.lift U.ι t htU
  have ht' : t' ≫ U.ι = t := IsOpenImmersion.lift_fac _ _ _
  let W0 := Scheme.Etale.mk (U.ι ≫ w)
  let Wp := (Scheme.pointSmallEtale (z ≫ i)).fiber.elementsMk W0
    (Over.homMk t' (by change t' ≫ U.ι ≫ w = z ≫ i; rw [← Category.assoc, ht', ht]))
  let g₀ : W0 ⟶ W.obj := MorphismProperty.Over.homMk U.ι rfl (by simp)
  let g : Wp ⟶ W := ⟨g₀, by
    apply Over.OverMorphism.ext
    exact ht'⟩
  refine ⟨Wp,g,?_⟩
  apply Functor.Elements.hom_ext
  apply MorphismProperty.Over.Hom.ext
  change ((etaleBase i).map g₀).left ≫ a₀ = ((etaleBase i).map g₀).left ≫ b₀
  have hg : ((etaleBase i).map g₀).left = restrictPullbackMap i w U := by
    rw [MorphismProperty.Over.pullback_map_left]
    apply pullback.hom_ext <;> simp [restrictPullbackMap, g₀, W0, w]
  rw [hg, h]

-- The parallel-arrow refinement uses only the topological embedding
-- of the pullback; existence of neighborhoods gives the other half
-- of the initiality criterion.
/-- Initiality of base change on pointed étale neighborhoods of a
preimmersion, from the existence of base-changed neighborhoods. -/
theorem pointedBase_initial_of_nonempty_hom [IsPreimmersion i]
    (h : ∀ V : (Scheme.pointSmallEtale z).fiber.Elements,
      ∃ W : (Scheme.pointSmallEtale (z ≫ i)).fiber.Elements,
        Nonempty ((pointedBase i z).obj W ⟶ V)) :
    (pointedBase i z).Initial where
  out V := by
    let B := pointedBase i z
    obtain ⟨W, ⟨a⟩⟩ := h V
    let : Nonempty (CostructuredArrow B V) := ⟨CostructuredArrow.mk a⟩
    apply isConnected_of_zigzag
    intro A C
    obtain ⟨W₀,g,h,-⟩ := IsCofilteredOrEmpty.cone_objs A.left C.left
    obtain ⟨W',q,hq⟩ := pointedBase_parallel i z (B.map g ≫ A.hom) (B.map h ≫ C.hom)
    let K := CostructuredArrow.mk (B.map (q ≫ g) ≫ A.hom)
    let f : K ⟶ A := CostructuredArrow.homMk (q ≫ g) rfl
    let f' : K ⟶ C := CostructuredArrow.homMk (q ≫ h) (by
      change B.map (q ≫ h) ≫ C.hom = B.map (q ≫ g) ≫ A.hom
      simpa only [Functor.map_comp, Category.assoc] using hq.symm)
    refine ⟨[K,C], ?_, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨Zag.of_inv f, Zag.of_hom f'⟩

/-- Actual base change of geometric neighborhoods is initial for a closed immersion. -/
instance pointedBase_initial [IsClosedImmersion i] : (pointedBase i z).Initial :=
  pointedBase_initial_of_nonempty_hom i z (pointedBase_nonempty_hom i z)

/-- Initiality of the actual pointed base change identifies the direct image
stalk with the original stalk (in particular Stacks 59.46.3 for closed immersions). -/
def insideStalkIso [(pointedBase i z).Initial] {C : Type w} [Category.{v} C]
    [HasColimitsOfSize.{u,u} C] (F : Sheaf Z.smallEtaleTopology C) :
    (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.obj ((etaleDirectImage i).obj F) ≅
      (Scheme.pointSmallEtale z).sheafFiber.obj F :=
  Functor.Final.colimitIso (pointedBase i z).op
    ((Functor.Elements.π (Scheme.pointSmallEtale z).fiber).op ⋙ F.obj)

/-- The isomorphism sends a germ on a base-changed neighborhood to its corresponding upstairs germ. -/
lemma insideStalkIso_germ [(pointedBase i z).Initial] {C : Type w} [Category.{v} C]
    [HasColimitsOfSize.{u,u} C] (F : Sheaf Z.smallEtaleTopology C)
    (V : X.Etale) (x : (Scheme.pointSmallEtale (z ≫ i)).fiber.obj V) :
    (Scheme.pointSmallEtale (z ≫ i)).toPresheafFiber V x ((etaleDirectImage i).obj F).obj ≫
      (insideStalkIso i z F).hom =
    (Scheme.pointSmallEtale z).toPresheafFiber ((etaleBase i).obj V)
      ((pointBaseFiberIso i z).inv.app V x) F.obj := by
  exact Functor.Final.ι_colimitIso_hom (pointedBase i z).op
    ((Functor.Elements.π (Scheme.pointSmallEtale z).fiber).op ⋙ F.obj)
    (op ((Scheme.pointSmallEtale (z ≫ i)).fiber.elementsMk V x))

/-- Natural in the coefficient sheaf. -/
lemma insideStalkIso_natural [(pointedBase i z).Initial] {C : Type w} [Category.{v} C]
    [HasColimitsOfSize.{u,u} C] {F G : Sheaf Z.smallEtaleTopology C} (a : F ⟶ G) :
    (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map ((etaleDirectImage i).map a) ≫
      (insideStalkIso i z G).hom =
    (insideStalkIso i z F).hom ≫ (Scheme.pointSmallEtale z).sheafFiber.map a := by
  let Φ := Scheme.pointSmallEtale (z ≫ i)
  let Ψ := Scheme.pointSmallEtale z
  change Φ.presheafFiber.map ((etaleDirectImage i).map a).hom ≫ (insideStalkIso i z G).hom =
    (insideStalkIso i z F).hom ≫ Ψ.presheafFiber.map a.hom
  apply Φ.presheafFiber_hom_ext
  intro V x
  let y := (pointBaseFiberIso i z).inv.app V x
  calc
    _ = a.hom.app (op ((etaleBase i).obj V)) ≫
        Φ.toPresheafFiber V x ((etaleDirectImage i).obj G).obj ≫ (insideStalkIso i z G).hom := by
      rw [← Category.assoc, Φ.toPresheafFiber_naturality, Category.assoc]
      rfl
    _ = a.hom.app (op ((etaleBase i).obj V)) ≫
        Ψ.toPresheafFiber ((etaleBase i).obj V) y G.obj := by
      rw [insideStalkIso_germ i z G V x]
    _ = (Ψ.toPresheafFiber ((etaleBase i).obj V) y F.obj) ≫ Ψ.presheafFiber.map a.hom :=
      (Ψ.toPresheafFiber_naturality a.hom _ y).symm
    _ = _ := by
      rw [← insideStalkIso_germ i z F V x, Category.assoc]

end Pointed

/-- A point of the closed image has a unique lift from the same field spectrum. -/
theorem existsUnique_geometricLift [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ X) (hs : s default ∈ Set.range i) :
    ∃! z : Spec (.of Ω) ⟶ Z, z ≫ i = s := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨t, _, _⟩ := Scheme.Pullback.exists_preimage_pullback p default hp
  obtain ⟨I,e,h⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.snd i s))
  let : Nontrivial (Ω ⧸ I) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨e.hom t⟩
  let f := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2
    ⟨(Ideal.Quotient.mk I).injective, Ideal.Quotient.mk_surjective⟩
  have : IsIso (pullback.snd i s) := h ▸ inferInstanceAs (IsIso (e.hom ≫ Spec.map f))
  refine ⟨inv (pullback.snd i s) ≫ pullback.fst i s, ?_, ?_⟩
  · simp [Category.assoc, pullback.condition]
  · intro y hy
    apply (cancel_mono i).1
    simpa [Category.assoc, pullback.condition] using hy

section Exactness

instance : PreservesFiniteLimits (etaleDirectImage (C := Ab.{u}) i) := by
  have : PreservesFiniteLimits (etaleDirectImage (C := Ab.{u}) i ⋙ sheafToPresheaf _ _) := by
    change PreservesFiniteLimits (sheafToPresheaf Z.smallEtaleTopology Ab.{u} ⋙
      (Functor.whiskeringLeft _ _ _).obj (etaleBase i).op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (etaleDirectImage i)
    (sheafToPresheaf X.smallEtaleTopology Ab.{u})

instance [IsClosedImmersion i] : (etaleDirectImage (C := Ab.{u}) i).PreservesEpimorphisms where
  preserves {F G} a ha := by
    rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectEpimorphisms
      Ab.{u}).epi_iff]
    rintro ⟨Φ, ⟨p⟩⟩
    let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
      ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
    change Epi ((Scheme.pointSmallEtale s).sheafFiber.map ((etaleDirectImage i).map a))
    by_cases hs : s default ∈ Set.range i
    · obtain ⟨z,hz,_⟩ := existsUnique_geometricLift i s hs
      rw [← hz]
      have h := insideStalkIso_natural i z a
      have : Epi ((insideStalkIso i z F).hom ≫ (Scheme.pointSmallEtale z).sheafFiber.map a) :=
        inferInstance
      have : Epi ((Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map ((etaleDirectImage i).map a) ≫
          (insideStalkIso i z G).hom) := h ▸ inferInstance
      exact (epi_comp_iff_of_isIso
        ((Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map ((etaleDirectImage i).map a))
        (insideStalkIso i z G).hom).1 inferInstance
    · have h := outsideStalkZero i s hs G
      exact h.epi _

instance [IsClosedImmersion i] : (etaleDirectImage (C := Ab.{u}) i).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Direct image along a closed immersion is exact on abelian sheaves. -/
theorem etaleDirectImage_shortExact [IsClosedImmersion i]
    {S : ShortComplex (Sheaf Z.smallEtaleTopology Ab.{u})} (h : S.ShortExact) :
    (S.map (etaleDirectImage i)).ShortExact := by
  let := h.mono_f
  let := h.epi_g
  refine ShortComplex.ShortExact.mk' (h.exact.map _) ?_ ?_
  · change Mono ((etaleDirectImage i).map S.f)
    infer_instance
  · change Epi ((etaleDirectImage i).map S.g)
    infer_instance

end Exactness

end TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
