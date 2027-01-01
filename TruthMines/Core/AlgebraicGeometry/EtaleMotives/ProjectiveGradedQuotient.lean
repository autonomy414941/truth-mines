/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Closed immersions of projective spectra induced by graded quotients

A surjective graded ring homomorphism induces a closed immersion on the actual
scheme-valued Proj. This will realize the coordinate hyperplane over any ring. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)

include hf

private theorem lift_homogeneous {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    ∃ a ∈ 𝒜 n, f a = b := by
  obtain ⟨a,ha⟩ := hf b
  refine ⟨(DirectSum.decompose 𝒜 a n).val,(DirectSum.decompose 𝒜 a n).property,?_⟩
  rw [f.map_directSumDecompose,ha,DirectSum.decompose_of_mem_same ℬ hb]

theorem quotient_irrelevant : irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  apply (irrelevant_le ℬ).mpr
  intro n hn b hb
  obtain ⟨a,ha,rfl⟩ := lift_homogeneous f hf hb
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem 𝒜 hn ha)

private theorem away_surjective {s : A} {n : ℕ} (hs : s ∈ 𝒜 n) :
    Function.Surjective (Away.map f s) := by
  intro y
  obtain ⟨k,b,hb,rfl⟩ := Away.mk_surjective ℬ (f.2 hs) y
  obtain ⟨a,ha,rfl⟩ := lift_homogeneous f hf hb
  exact ⟨Away.mk 𝒜 hs k a ha,Away.map_mk f s hs k a ha⟩

omit hf in
/-- A target-local property of a projective morphism is detected on all its
ordinary positive-degree affine charts. -/
theorem of_projMap_charts (hirr : irrelevant ℬ ≤ (irrelevant 𝒜).map f)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hchart : ∀ {d : ℕ} (a : A), a ∈ 𝒜 d → 0 < d →
      P (Spec.map (CommRingCat.ofHom (Away.map f a)))) : P (Proj.map f hirr) := by
  let g := Proj.map f (hirr)
  let U (t : Σ n : PNat, 𝒜 n) := Proj.basicOpen 𝒜 t.2.val
  have hU : ⨆ t, U t = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    apply (toIdeal_irrelevant_le 𝒜).mpr
    intro n hn a ha
    exact Ideal.subset_span ⟨⟨⟨n,hn⟩,a,ha⟩,rfl⟩
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) U hU).mpr
  intro t
  let a := t.2.val
  let e := Proj.basicOpenIsoSpec 𝒜 a t.2.property t.1.property
  let d := Proj.basicOpenIsoSpec ℬ (f a) (f.2 t.2.property) t.1.property
  have h : d.inv ≫ (g ∣_ U t) = Spec.map (CommRingCat.ofHom (Away.map f a)) ≫ e.inv := by
    apply (cancel_mono (U t).ι).mp
    erw [Category.assoc d.inv (g ∣_ U t) (U t).ι,morphismRestrict_ι,Category.assoc (Spec.map _) e.inv (U t).ι]
    change d.inv ≫ (Proj.basicOpen ℬ (f a)).ι ≫ g =
      Spec.map _ ≫ e.inv ≫ (Proj.basicOpen 𝒜 a).ι
    rw [← Category.assoc]
    exact Proj.awayι_comp_map f (hirr) t.1.property a t.2.property
  apply (MorphismProperty.cancel_left_of_respectsIso P d.inv _).mp
  rw [h]
  exact (MorphismProperty.cancel_right_of_respectsIso P _ e.inv).mpr (hchart t.2.val t.2.property t.1.property)

/-- The closed immersion induced by a surjective graded ring map on projective spectra. -/
theorem isClosedImmersion_projMap : IsClosedImmersion (Proj.map f (quotient_irrelevant f hf)) := by
  apply of_projMap_charts f (quotient_irrelevant f hf) @IsClosedImmersion
  intro d a ha _
  exact IsClosedImmersion.spec_of_surjective _ (away_surjective f hf ha)

/-- The underlying space is precisely the projective zero set of the kernel. -/
theorem mem_range_projMap (x : Proj 𝒜) :
    x ∈ Set.range (Proj.map f (quotient_irrelevant f hf)) ↔ RingHom.ker f.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨y,rfl⟩
    exact Ideal.ker_le_comap _
  · intro h
    let J := x.asHomogeneousIdeal.map f
    have hJ : J.comap f = x.asHomogeneousIdeal := by
      apply (HomogeneousIdeal.toIdeal_injective _)
      change (x.asHomogeneousIdeal.toIdeal.map f.toRingHom).comap f.toRingHom = _
      rw [Ideal.comap_map_of_surjective f.toRingHom hf,← RingHom.ker_eq_comap_bot,sup_of_le_left h]
    have hprime : J.toIdeal.IsPrime := by
      have := x.isPrime
      exact Ideal.map_isPrime_of_surjective (f := f.toRingHom) hf h
    have hrel : ¬ irrelevant ℬ ≤ J := by
      intro hbad
      apply x.not_irrelevant_le
      rw [← hJ]
      apply (irrelevant_le 𝒜).mpr
      intro n hn a ha
      exact hbad (mem_irrelevant_of_mem ℬ hn (f.2 ha))
    refine ⟨⟨J,hprime,hrel⟩,?_⟩
    exact ProjectiveSpectrum.ext hJ

omit hf

section
variable {R : Type u} [CommRing R] (e : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
  (a : R →+* 𝒜 0) (b : R →+* ℬ 0) (hs : ∀ r, f (a r).val = (b r).val)

include hs in
private theorem scalar_on_chart (z : A) (r : R) :
    HomogeneousLocalization.Away.map f z
      (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (a r)) =
    HomogeneousLocalization.fromZeroRingHom ℬ _ (b r) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f (a r).val) _ = Localization.mk (b r).val _
  rw [hs]; congr 1; exact Subtype.ext (map_one _)

set_option backward.isDefEq.respectTransparency false in
include hs in
/-- Functoriality of the structural map to a common affine base when the
graded map identifies its chosen scalar maps into the true degree-zero rings. -/
theorem projMap_over_scalars :
    Proj.map f e ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a)) =
    Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom b) := by
  apply (Proj.mapAffineOpenCover f e).openCover.hom_ext
  intro z
  let w : A := z.2.val
  change Proj.awayι _ (f w) (f.2 z.2.property) z.1.property ≫
    Proj.map f e ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a)) =
    Proj.awayι _ (f w) (f.2 z.2.property) z.1.property ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom b)
  rw [Proj.awayι_comp_map_assoc f e z.1.property w z.2.property,Proj.awayι_toSpecZero_assoc,Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
  exact RingHom.ext fun r ↦ scalar_on_chart f a b hs w r
end

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
