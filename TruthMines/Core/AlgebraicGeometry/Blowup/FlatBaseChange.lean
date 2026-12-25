/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.AffineUniversal

/-! # Flat base change of the Rees blowup

Stacks 31.33.3, using the native fibre product and the Cartier universal property. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped nonZeroDivisors
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem local_cartier_comp {A B : CommRingCat.{u}} (f : Spec A ⟶ Spec (.of R))
    (v : Spec B ⟶ Spec A) (hv : Flat v) (t : A) (ht : t ∈ A⁰)
    (e : I.map (Spec.preimage f).hom = Ideal.span {t}) :
    ∃ t' : B, t' ∈ B⁰ ∧ I.map (Spec.preimage (v ≫ f)).hom = Ideal.span {t'} := by
  let φ := Spec.preimage v
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp ((Spec.map_preimage v).symm ▸ hv)
  refine ⟨φ.hom t,flat_regular φ.hom hflat ht,?_⟩
  rw [Spec.preimage_comp]
  change I.map (φ.hom.comp (Spec.preimage f).hom) = _
  rw [←Ideal.map_map,e,Ideal.map_span,Set.image_singleton]

set_option backward.isDefEq.respectTransparency.types false in
/-- Effective Cartier tests are stable under flat maps, including
nonaffine maps into nonseparated schemes. -/
theorem CartierTest.comp_flat {Z Y : Scheme.{u}} {p : Y ⟶ Spec (.of R)}
    (hp : CartierTest I p) (q : Z ⟶ Y) [Flat q] : CartierTest I (q ≫ p) := by
  obtain ⟨U,h⟩ := hp
  let V : Z.OpenCover := U.openCover.pullback₁ q
  refine ⟨V.affineRefinement,?_⟩
  rintro ⟨i,j⟩
  let W := V.X i
  let a := W.affineOpenCover.f j
  let v : Spec (W.affineOpenCover.X j) ⟶ Spec (U.X i) := a ≫ U.openCover.pullbackHom q i
  have hv : Flat v := by
    change Flat (a ≫ pullback.snd q (U.f i))
    have ha : Flat a := inferInstanceAs (Flat (W.affineOpenCover.f j))
    have hs : Flat (pullback.snd q (U.f i)) := inferInstance
    exact @Flat.comp _ _ _ a (pullback.snd q (U.f i)) ha hs
  obtain ⟨t,ht,e⟩ := h i
  have leg : V.affineRefinement.f ⟨i,j⟩ ≫ q ≫ p = v ≫ U.f i ≫ p := by
    change (a ≫ V.f i) ≫ q ≫ p = (a ≫ U.openCover.pullbackHom q i) ≫ U.f i ≫ p
    simp only [Category.assoc]
    exact congrArg (a ≫ ·) (U.openCover.pullbackHom_map_assoc q i p).symm
  have H := local_cartier_comp I (U.f i ≫ p) v hv t ht e
  exact leg.symm ▸ H

/-- Functorial comparison of blowups for arbitrary change of affine base.
This comparison is an isomorphism onto the fibre product only under
additional hypotheses such as flatness. -/
def compare {S : Type u} [CommRing S] (f : R →+* S) :
    overAffine (I.map f) ⟶ overAffine I :=
  (universal I _ ((cartierTest_base_comp I f _).mp (exceptional_cartier (I.map f)))).choose

@[reassoc (attr := simp)]
theorem compare_projection {S : Type u} [CommRing S] (f : R →+* S) :
    compare I f ≫ blowupProjection I =
      blowupProjection (I.map f) ≫ Spec.map (CommRingCat.ofHom f) :=
  (universal I _ ((cartierTest_base_comp I f _).mp (exceptional_cartier (I.map f)))).choose_spec.1

/-- A test for a cartesian square by terminality: lift the actual fibre
product back, use uniqueness over each base to verify the two inverse
equations. This is used for both affine and global flat base change. -/
theorem cartesian_of_terminal_lifts {A B X Y : Scheme.{u}}
    {i : A ⟶ B} {a : A ⟶ Y} {b : B ⟶ X} {y : Y ⟶ X} (w : i ≫ b = a ≫ y)
    (hlift : ∃ r : pullback b y ⟶ A, r ≫ a = pullback.snd b y)
    (hun : ∀ {g h : pullback b y ⟶ B}, g ≫ b = pullback.fst b y ≫ b →
      h ≫ b = pullback.fst b y ≫ b → g = h)
    (hid : ∀ g : A ⟶ A, g ≫ a = a → g = 𝟙 A) : IsPullback i a b y := by
  obtain ⟨back,hback⟩ := hlift
  let toT := pullback.lift i a w
  have eq : back ≫ i = pullback.fst b y := hun
    (by rw [Category.assoc,w,←Category.assoc,hback]; exact pullback.condition.symm) rfl
  let e : pullback b y ≅ A :=
    { hom := back
      inv := toT
      hom_inv_id := by
        apply pullback.hom_ext
        · simpa only [Category.assoc,toT,pullback.lift_fst,Category.id_comp] using eq
        · simpa only [Category.assoc,toT,pullback.lift_snd,Category.id_comp] using hback
      inv_hom_id := hid _ (by rw [Category.assoc,hback]; exact pullback.lift_snd ..) }
  apply (IsPullback.of_hasPullback b y).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (Category.comp_id _).trans eq.symm
  · exact (Category.comp_id _).trans hback.symm
  · simp
  · simp

set_option backward.isDefEq.respectTransparency.types false in
/-- Stacks 31.33.3: the genuine Rees blowup commutes with any flat
change of affine base, with arbitrary centre. -/
theorem cartesian_of_flat {S : Type u} [CommRing S] (f : R →+* S) (hf : f.Flat) :
    IsPullback (compare I f) (blowupProjection (I.map f))
      (blowupProjection I) (Spec.map (CommRingCat.ofHom f)) := by
  let B := I.map f
  let π := blowupProjection I
  let σ := Spec.map (CommRingCat.ofHom f)
  let T := pullback π σ
  let q : T ⟶ overAffine I := pullback.fst π σ
  let p : T ⟶ Spec (.of S) := pullback.snd π σ
  have hs : Flat σ := Flat.SpecMap_iff.mpr hf
  have hq : Flat q := inferInstanceAs (Flat (pullback.fst π σ))
  have h1 : CartierTest I (q ≫ π) := (exceptional_cartier I).comp_flat I q
  have eq : q ≫ π = p ≫ σ := pullback.condition
  have h2 : CartierTest B p := (cartierTest_base_comp I f p).mpr (eq ▸ h1)
  apply cartesian_of_terminal_lifts (compare_projection I f) (universal B p h2).exists
  · exact (universal I _ h1).unique
  · intro g hg; exact (universal B _ (exceptional_cartier B)).unique hg (Category.id_comp _)

/-- The canonical comparison when the extended ideal is named in advance. -/
def compareTo {S : Type u} [CommRing S] (f : R →+* S) (J : Ideal S) (e : I.map f = J) :
    overAffine J ⟶ overAffine I := e ▸ compare I f

@[reassoc (attr := simp)]
theorem compareTo_projection {S : Type u} [CommRing S] (f : R →+* S) (J : Ideal S) (e : I.map f = J) :
    compareTo I f J e ≫ blowupProjection I = blowupProjection J ≫ Spec.map (CommRingCat.ofHom f) := by
  subst J; exact compare_projection I f

theorem cartesian_compareTo {S : Type u} [CommRing S] (f : R →+* S) (hf : f.Flat) (J : Ideal S)
    (e : I.map f = J) : IsPullback (compareTo I f J e) (blowupProjection J)
      (blowupProjection I) (Spec.map (CommRingCat.ofHom f)) := by
  subst J; exact cartesian_of_flat I f hf

/-- Over a test on which the centre is Cartier, equality over the affine
base already determines equality of maps into the blowup. -/
theorem ext_of_cartier {Y : Scheme.{u}} {p : Y ⟶ Spec (.of R)} (hp : CartierTest I p)
    {g h : Y ⟶ overAffine I} (hg : g ≫ blowupProjection I = p) (hh : h ≫ blowupProjection I = p) :
    g = h := (universal I p hp).unique hg hh

theorem compareTo_cartier {S : Type u} [CommRing S] (f : R →+* S) (J : Ideal S) (e : I.map f = J) :
    CartierTest I (blowupProjection J ≫ Spec.map (CommRingCat.ofHom f)) := by
  subst J; exact (cartierTest_base_comp I f _).mp (exceptional_cartier _)

end TruthMines.Core.AlgebraicGeometry.Blowup
