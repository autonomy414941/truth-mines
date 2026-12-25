/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveGradedQuotient
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveTwistIsomorphism

/-! # Change of coefficients of polarised projective space

The map is induced by coefficient change in the homogeneous polynomial algebra,
and it takes the positive twisting sheaf to the positive twisting sheaf. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal HomogeneousLocalization
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
universe u
variable (ι : Type u) {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Change of polynomial coefficients, with its actual homogeneous grading. -/
def coefficients : homogeneous R ι →+*ᵍ homogeneous S ι where
  __ := MvPolynomial.map φ
  map_mem := fun {_ _} ha ↦ MvPolynomial.IsHomogeneous.map ha φ

@[simp] theorem coefficients_X (i : ι) : coefficients ι φ (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _

theorem coefficients_irrelevant :
    irrelevant (homogeneous S ι) ≤ (irrelevant (homogeneous R ι)).map (coefficients ι φ) := by
  let J := ((irrelevant (homogeneous R ι)).map (coefficients ι φ)).toIdeal
  have h₁ : MvPolynomial.homogeneousSubmodule ι S 1 ≤ J.restrictScalars S := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.X i ∈ J
    rw [← coefficients_X ι φ i]
    exact Ideal.mem_map_of_mem (coefficients ι φ).toRingHom
      (mem_irrelevant_of_mem (homogeneous R ι) zero_lt_one (MvPolynomial.isHomogeneous_X R i))
  apply (irrelevant_le _).mpr
  intro n hn a ha
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change a ∈ MvPolynomial.homogeneousSubmodule ι S (m+1) at ha
  rw [← MvPolynomial.homogeneousSubmodule_one_pow,pow_succ] at ha
  have hp : (MvPolynomial.homogeneousSubmodule ι S 1)^m * MvPolynomial.homogeneousSubmodule ι S 1 ≤ J.restrictScalars S :=
    Submodule.mul_le.mpr fun x _ y hy ↦ J.mul_mem_left x (h₁ hy)
  exact hp ha

def coefficientsMap : scheme ι S ⟶ scheme ι R :=
  Proj.map (coefficients ι φ) (coefficients_irrelevant ι φ)

theorem coefficientsMap_projection : coefficientsMap ι φ ≫ projection ι R =
    projection ι S ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold projection
  rw [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply projMap_over_scalars
  exact MvPolynomial.map_C φ

theorem coefficientsMap_preimage (i : ι) :
    coefficientsMap ι φ ⁻¹ᵁ openChart R i = openChart S i := by
  unfold coefficientsMap openChart
  rw [Proj.map_preimage_basicOpen,coefficients_X]

def coefficientsTwistIso :
    (Scheme.Modules.pullback (coefficientsMap ι φ)).obj (twistOne ι R) ≅ twistOne ι S := by
  let f := coefficients ι φ
  let e := coefficients_irrelevant ι φ
  have h : ⨆ i : ι, Proj.basicOpen (homogeneous S ι) (f (coordinate ι R i).val) = ⊤ := by
    simpa only [f,coordinate,coefficients_X] using cover (ι := ι) S
  exact @asIso (scheme ι S).Modules _ _ _ (ProjTwist.mapPullback f e 1)
    (ProjTwist.isIso_mapPullback_of_cover f e 1 (coordinate ι R) h)

/-- Dehomogenizing then changing coefficients equals changing coefficients
then evaluating the homogeneous polynomial on the distinguished chart. -/
theorem evaluateChart_change [DecidableEq ι] (i : ι) (p : MvPolynomial ι R) :
    MvPolynomial.map φ (evaluateChart R i p) = evaluateChart S i (MvPolynomial.map φ p) := by
  let e : (MvPolynomial.map φ).comp (evaluateChart R i) =
      (evaluateChart S i).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evaluateChart]
    · intro j
      by_cases h : j = i
      · subst j; simp [evaluateChart]
      · simp [evaluateChart,h]
  exact RingHom.congr_fun e p

section charts
variable {ι} [Fintype ι] [DecidableEq ι]

private theorem chartMap_as_away (T : Type u) [CommRing T] (i : ι) :
    chartMap T i = Spec.map (CommRingCat.ofHom (chartEquiv T i).toRingHom) ≫
      Proj.awayι (homogeneous T ι) _ (MvPolynomial.isHomogeneous_X T i) zero_lt_one := by
  simp only [chartMap,openChartIso,Iso.trans_inv,Iso.symm_inv,Proj.awayι,Category.assoc]
  rfl

/-- Verify a map between two dehomogenized affine charts on homogeneous numerators. -/
theorem square_on_away {A B σ τ D E : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f)
    {a : A} {b : B} {d : ℕ} (ha : a ∈ 𝒜 d) (hb : b ∈ ℬ d) (hd : 0 < d) (he : f a = b)
    [CommRing D] [CommRing E] (c : Away 𝒜 a →+* D) (t : Away ℬ b →+* E) (u : D →+* E)
    (hc : ∀ (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)),
      t (Away.mk ℬ hb n (f x) (f.map_mem hx)) = u (c (Away.mk 𝒜 ha n x hx))) :
    Spec.map (CommRingCat.ofHom t) ≫ Proj.awayι ℬ b hb hd ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom u) ≫ Spec.map (CommRingCat.ofHom c) ≫ Proj.awayι 𝒜 a ha hd := by
  subst b
  rw [Proj.awayι_comp_map f hf hd a ha,← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  change t.comp (Away.map f a) = u.comp c
  apply RingHom.ext
  intro v
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective 𝒜 ha v
  simp only [RingHom.comp_apply,Away.map_mk]
  exact hc n x hx

/-- The map on each ordinary affine chart changes just the coefficients of
the dehomogenized polynomial coordinates. -/
theorem chartMap_coefficientsMap (i : ι) :
    chartMap S i ≫ coefficientsMap ι φ = Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := {j : ι // j ≠ i}) φ)) ≫ chartMap R i := by
  rw [chartMap_as_away,chartMap_as_away,Category.assoc]
  apply square_on_away (coefficients ι φ) (coefficients_irrelevant ι φ) _ _ _ (coefficients_X ι φ i)
  intro n x hx
  change dehomogenize S i (Away.mk _ _ _ (MvPolynomial.map φ x) _) =
    MvPolynomial.map φ (dehomogenize R i (Away.mk _ _ _ x _))
  exact (dehomogenize_mk S i n _ _).trans <| (evaluateChart_change ι φ i x).symm.trans <|
    congrArg (MvPolynomial.map φ) (dehomogenize_mk R i n x hx).symm

private theorem polynomial_cartesian (I : Type u) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I) φ)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial I S)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial I R)))
      (Spec.map (CommRingCat.ofHom φ)) := by
  apply (AffineSpace.isPullback_map (n := I) (Spec.map (CommRingCat.ofHom φ))).of_iso'
    (AffineSpace.SpecIso I (.of S)).symm (AffineSpace.SpecIso I (.of R)).symm (.refl _) (.refl _)
  · simp [AffineSpace.map_SpecMap]
  · simp [AffineSpace.SpecIso_inv_over]
  · simp [AffineSpace.SpecIso_inv_over]
  · simp

private def coordinateCover (T : Type u) [CommRing T] : (scheme ι T).OpenCover where
  I₀ := ι
  X i := Spec (.of (chartRing T i))
  f i := chartMap T i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,fun i ↦ inferInstance⟩
    have hx : x ∈ ⨆ i : ι, openChart T i := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i,show x ∈ (chartMap T i).opensRange from (chartMap_range T i).symm ▸ hi⟩

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary projective space of every finite rank is Cartesian under arbitrary
coefficient change; the degree-zero coordinate ring statement alone is not assumed. -/
theorem coefficientsCartesian :
    IsPullback (coefficientsMap ι φ) (projection ι S) (projection ι R)
      (Spec.map (CommRingCat.ofHom φ)) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (coordinateCover (ι := ι) R)
  intro i
  let j : ι := i
  let v := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := {i : ι // i ≠ j}) φ))
  have e : coefficientsMap ι φ ⁻¹ᵁ (chartMap R j).opensRange = (chartMap S j).opensRange := by
    rw [chartMap_range,chartMap_range,coefficientsMap_preimage]
  let H := (IsOpenImmersion.isPullback v (chartMap S j) (chartMap R j) (coefficientsMap ι φ)
    (chartMap_coefficientsMap φ j) e).flip
  have L : IsPullback v (chartMap S j ≫ projection ι S) (chartMap R j ≫ projection ι R)
      (Spec.map (CommRingCat.ofHom φ)) := by
    rw [chartMap_projection,chartMap_projection]
    exact polynomial_cartesian φ _
  apply L.of_iso H.isoPullback (.refl _) (.refl _) (.refl _)
  · simp only [Iso.refl_hom,Category.comp_id]
    exact H.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change chartMap S j ≫ projection ι S = H.isoPullback.hom ≫ pullback.fst _ _ ≫ projection ι S
    rw [← Category.assoc,H.isoPullback_hom_fst]
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]; rfl
  · simp

end charts

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
