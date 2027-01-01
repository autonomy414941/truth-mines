/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGradedQuotient
public import Mathlib.RingTheory.Localization.BaseChange

/-! # Localizing a graded algebra at a scalar of degree zero

Homogeneous numerators can be chosen in their actual homogeneous pieces even
when the degree-zero element is a zero divisor. This gives the canonical map
of projective schemes over the corresponding principal open. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (q : 𝒜 0)

variable [Algebra A B] (hf : algebraMap A B = f.toRingHom) [hLoc : IsLocalization.Away q.val B]

include hf hLoc

/-- Clear a scalar denominator without mixing the original homogeneous degrees. -/
theorem exists_homogeneous_scalar_multiple {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    ∃ (a : 𝒜 n) (m : ℕ), f a.val = b * (f q.val)^m := by
  obtain ⟨⟨v,⟨_,m,rfl⟩⟩,hv⟩ := IsLocalization.surj (Submonoid.powers q.val) b
  change b * algebraMap A B (q.val ^ m) = algebraMap A B v at hv
  rw [hf,map_pow] at hv
  change b * (f q.val)^m = f v at hv
  have hm : (f q.val)^m ∈ ℬ 0 := by
    simpa only [smul_zero] using SetLike.pow_mem_graded m (show f q.val ∈ ℬ 0 from f.map_mem q.property)
  have hn : b * (f q.val)^m ∈ ℬ n := by simpa only [add_zero] using SetLike.mul_mem_graded hb hm
  refine ⟨DirectSum.decompose 𝒜 v n,m,?_⟩
  rw [f.map_directSumDecompose,← hv,DirectSum.decompose_of_mem_same ℬ hn]

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
private theorem scalarUnit : IsUnit (f q.val) := by
  change IsUnit (f.toRingHom q.val)
  rw [← hf]; exact IsLocalization.Away.algebraMap_isUnit q.val

theorem scalar_localization_irrelevant : irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  apply (irrelevant_le ℬ).mpr
  intro n hn b hb
  obtain ⟨a,m,h⟩ := exists_homogeneous_scalar_multiple f q hf hb
  have hmem : f a.val ∈ (irrelevant 𝒜).map f := Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem 𝒜 hn a.property)
  rw [h] at hmem
  exact (((irrelevant 𝒜).map f).toIdeal.mul_unit_mem_iff_mem ((scalarUnit f q hf).pow m)).mp hmem

/-- The induced morphism of the genuine projective spectra. -/
def scalarLocalizationMap : Proj ℬ ⟶ Proj 𝒜 := Proj.map f (scalar_localization_irrelevant f q hf)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The degree-zero value is a unit already in the degree-zero ring. -/
private theorem scalarUnitZero : IsUnit (⟨f q.val, f.2 q.property⟩ : ℬ 0) := by
  let t : ℬ 0 := ⟨f q.val, f.2 q.property⟩
  have h : IsUnit (GradedRing.projZeroRingHom' ℬ t.val) :=
    (scalarUnit f q hf).map (GradedRing.projZeroRingHom' ℬ)
  simpa only [GradedRing.projZeroRingHom'_apply_coe] using h

omit hf hLoc [Algebra A B] in
private theorem scalarVal (s : A) :
    (fromZeroRingHom 𝒜 (Submonoid.powers s) q).val = Localization.mk q.val 1 := rfl

omit hf hLoc [Algebra A B] in
private theorem mapScalarOnChart (s : A) :
    Away.map f s (fromZeroRingHom 𝒜 _ q) = fromZeroRingHom ℬ _ (⟨f q.val,f.2 q.property⟩ : ℬ 0) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f q.val) _ = Localization.mk (f q.val) _
  congr 1
  exact Subtype.ext (map_one _)

/-- Localizing the degree-zero scalars commutes with a positive-degree
projective chart. The proof keeps the denominator exponents explicit. -/
theorem chart_isLocalization {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) :
    let := (Away.map f s).toAlgebra
    IsLocalization.Away (fromZeroRingHom 𝒜 (Submonoid.powers s) q) (Away ℬ (f s)) := by
  let := (Away.map f s).toAlgebra
  let t : Away 𝒜 s := fromZeroRingHom 𝒜 _ q
  let u : ℬ 0 := ⟨f q.val,f.2 q.property⟩
  constructor; constructor
  · rintro ⟨_,m,rfl⟩
    change IsUnit (Away.map f s (t^m))
    rw [map_pow,show Away.map f s t = fromZeroRingHom ℬ _ u from mapScalarOnChart f q s]
    exact ((scalarUnitZero f q hf).map (fromZeroRingHom ℬ _)).pow _
  · intro y
    obtain ⟨d',b,hb,rfl⟩ := Away.mk_surjective ℬ (f.2 hs) y
    obtain ⟨a,m,ha⟩ := exists_homogeneous_scalar_multiple f q hf hb
    refine ⟨⟨Away.mk 𝒜 hs d' a.val a.property,⟨t^m,⟨m,rfl⟩⟩⟩,?_⟩
    change _ * Away.map f s (t^m) = Away.map f s _
    rw [map_pow,show Away.map f s t = fromZeroRingHom ℬ _ u from mapScalarOnChart f q s,Away.map_mk]
    apply HomogeneousLocalization.val_injective
    simp only [val_mul,val_pow,Away.val_mk,scalarVal,Localization.mk_pow,Localization.mk_mul,
      one_pow,mul_one]
    change Localization.mk (b * (f q.val)^m) _ = Localization.mk (f a.val) _
    rw [ha]
    congr 1
  · intro x y he
    obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hs x
    obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective 𝒜 hs y
    change Away.map f s _ = Away.map f s _ at he
    rw [Away.map_mk,Away.map_mk] at he
    have e := congrArg HomogeneousLocalization.val he
    simp only [Away.val_mk,Localization.mk_eq_mk_iff,Localization.r_iff_exists] at e
    obtain ⟨⟨_,k,rfl⟩,e⟩ := e
    change (f s)^k * ((f s)^n * f a) = (f s)^k * ((f s)^m * f b) at e
    have eq : algebraMap A B (s^k * (s^n*a)) = algebraMap A B (s^k * (s^m*b)) := by
      rw [hf]
      change f (s^k * (s^n*a)) = f (s^k * (s^m*b))
      simpa only [map_mul,map_pow] using e
    obtain ⟨⟨_,v,rfl⟩,hv⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers q.val) B).mp eq
    refine ⟨⟨t^v,⟨v,rfl⟩⟩,?_⟩
    apply HomogeneousLocalization.val_injective
    simp only [val_mul,val_pow,Away.val_mk,t,scalarVal,Localization.mk_pow,Localization.mk_mul,
      one_pow,one_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    refine ⟨⟨s^k,⟨k,rfl⟩⟩,?_⟩
    simpa [mul_comm,mul_left_comm,mul_assoc] using hv

/-- Localization at a degree-zero scalar gives an open immersion of projective schemes. -/
instance isOpenImmersion_scalarLocalizationMap : IsOpenImmersion (scalarLocalizationMap f q hf) := by
  apply ProjectiveSpace.of_projMap_charts f (scalar_localization_irrelevant f q hf) @IsOpenImmersion
  intro d a ha _
  let := (Away.map f a).toAlgebra
  have := chart_isLocalization f q hf ha
  exact IsOpenImmersion.of_isLocalization (fromZeroRingHom 𝒜 (Submonoid.powers a) q)

/-- Its image is exactly the principal open where the original scalar is a unit. -/
theorem scalarLocalizationMap_opensRange : (scalarLocalizationMap f q hf).opensRange =
    Proj.basicOpen 𝒜 q.val := by
  ext x
  change x ∈ Set.range (scalarLocalizationMap f q hf) ↔ q.val ∉ x.asHomogeneousIdeal.toIdeal
  constructor
  · rintro ⟨y,rfl⟩ h
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (scalarUnit f q hf))
  · intro hq
    let J := x.asHomogeneousIdeal.map f
    have hp : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hd : Disjoint (Submonoid.powers q.val : Set A) (x.asHomogeneousIdeal.toIdeal : Set A) :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime q.val).mpr hq
    have hJ : J.comap f = x.asHomogeneousIdeal := by
      apply HomogeneousIdeal.toIdeal_injective _
      change (x.asHomogeneousIdeal.toIdeal.map f.toRingHom).comap f.toRingHom = _
      rw [← hf]
      exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers q.val) B hp hd
    have hprime : J.toIdeal.IsPrime := by
      change (x.asHomogeneousIdeal.toIdeal.map f.toRingHom).IsPrime
      rw [← hf]
      exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers q.val) B _ hp hd
    have hrel : ¬ irrelevant ℬ ≤ J := by
      intro hbad
      apply x.not_irrelevant_le
      rw [← hJ]
      apply (irrelevant_le 𝒜).mpr
      intro n hn a ha
      exact hbad (mem_irrelevant_of_mem ℬ hn (f.map_mem ha))
    exact ⟨⟨J,hprime,hrel⟩,ProjectiveSpectrum.ext hJ⟩

omit hf hLoc [Algebra A B] in
/-- On underlying points the structural map contracts a homogeneous prime to
its degree-zero part. -/
theorem toSpecZero_preimage (r : 𝒜 0) :
    (Proj.toSpecZero 𝒜) ⁻¹ᵁ PrimeSpectrum.basicOpen r = Proj.basicOpen 𝒜 r.val := by
  let g := (Scheme.topIso (Proj 𝒜)).inv ≫ (Scheme.isoOfEq _ (Proj.basicOpen_one 𝒜)).inv
  have hg : g ≫ (Proj.basicOpen 𝒜 1).ι = 𝟙 _ := by
    simp [g]
  have he : (Proj.basicOpenToSpec 𝒜 1).toLRSHom = ProjectiveSpectrum.Proj.toSpec 𝒜 1 := by
    refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
    dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
    simp only [Category.assoc, ← Spec.map_comp]
    rfl
  ext x
  let y := g x
  let z : NumDenSameDeg 𝒜 (Submonoid.powers (1 : A)) := ⟨0,r,1,one_mem _⟩
  have h := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 y z
  rw [← he] at h
  have hy : y.val = x := congrArg (fun u : Proj 𝒜 ⟶ Proj 𝒜 ↦ u x) hg
  change (mk z ∉ ((Proj.basicOpenToSpec 𝒜 1) y).asIdeal) ↔ r.val ∉ x.asHomogeneousIdeal
  rw [← hy]
  exact not_congr h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
