import CasselsWeierstrassVerticalGenericSecantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalTranslationLiftScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassIntegralGenericFieldScratch CasselsWeierstrassVerticalDvrScratch
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalSecantScratch
open CasselsWeierstrassVerticalReductionScratch CasselsWeierstrassVerticalGenericSecantScratch
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassAnyTranslationScratch
open scoped Polynomial.Bivariate

section CoordinateLifting

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]
variable (W : WeierstrassCurve.Affine R)
local notation "A" => W.CoordinateRing

private def cX : A := AdjoinRoot.of W.polynomial X
private def cY : A := AdjoinRoot.root W.polynomial

private theorem coordHom_ext {f g : A →+* S}
    (hC : ∀ a : R, f (algebraMap R A a) = g (algebraMap R A a))
    (hX : f (cX W) = g (cX W)) (hY : f (cY W) = g (cY W)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hY
  apply Polynomial.ringHom_ext
  · intro a
    exact hC a
  · exact hX

/-- Lift the coordinate map once its scalar and two variable images
lift. Generic injectivity certifies the actual Weierstrass equation. -/
private theorem coords_liftable (j : S →+* F) (hj : Function.Injective j)
    (g : A →+* F) (f : R →+* S) (x y : S)
    (hC : ∀ a : R, j (f a) = g (algebraMap R A a))
    (hX : j x = g (cX W)) (hY : j y = g (cY W)) :
    ∃ h : A →+* S, (∀ a : R, h (algebraMap R A a) = f a) ∧
      h (cX W) = x ∧ h (cY W) = y := by
  let c := Polynomial.eval₂RingHom f x
  have h₀ : j.comp c = g.comp (AdjoinRoot.of W.polynomial) := by
    apply Polynomial.ringHom_ext
    · intro a
      change j (Polynomial.eval₂ f x (C a)) = _
      rw [Polynomial.eval₂_C]
      exact hC a
    · change j (Polynomial.eval₂ f x X) = _
      rw [Polynomial.eval₂_X]
      exact hX
  have hz := congrArg g (AdjoinRoot.eval₂_root W.polynomial)
  rw [Polynomial.hom_eval₂,map_zero] at hz
  have hp : W.polynomial.eval₂ c y = 0 := by
    apply hj
    rw [Polynomial.hom_eval₂,h₀,hY,map_zero]
    exact hz
  let h : A →+* S := AdjoinRoot.lift c y hp
  refine ⟨h,?_,?_,AdjoinRoot.lift_root hp⟩
  · intro a
    change h ((AdjoinRoot.of W.polynomial) (C a)) = f a
    rw [AdjoinRoot.lift_of hp]
    exact Polynomial.eval₂_C ..
  · change h ((AdjoinRoot.of W.polynomial) X) = x
    rw [AdjoinRoot.lift_of hp]
    exact Polynomial.eval₂_X ..

end CoordinateLifting

section Vertical

variable {R K k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field K] [Field k] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)

local notation "A" => W.CoordinateRing
local notation "T" => verticalRing W φ
local notation "Wg" => W.map (algebraMap R K)
local notation "Ws" => W.map φ

variable [WeierstrassCurve.IsElliptic (W.map (algebraMap R K))]
variable [WeierstrassCurve.IsElliptic (W.map φ)]
variable (a b : R)
variable (hg : WeierstrassCurve.Affine.Nonsingular (W.map (algebraMap R K))
  (algebraMap R K a) (algebraMap R K b))
variable (hs : WeierstrassCurve.Affine.Nonsingular (W.map φ) (φ a) (φ b))

private abbrev Tg := translationHom Wg (Affine.Point.some (algebraMap R K a) (algebraMap R K b) hg)
private abbrev Ts := translationHom Ws (Affine.Point.some (φ a) (φ b) hs)

private theorem vX_on_cX : algebraMap A T (cX W) = vX W φ := by
  unfold cX vX CoordinateRing.mk
  rw [AdjoinRoot.mk_C]
private theorem vY_on_cY : algebraMap A T (cY W) = vY W φ := rfl

include hg in
/-- Evaluate integral coordinates on the genuine translation by the
point with integral coordinates (a,b), in the actual vertical ring. -/
private theorem exists_translated_coord :
    ∃ f : A →+* T, (∀ c : R, f (algebraMap R A c) = verticalCoeff W φ c) ∧
      f (cX W) = verticalTranslateX W φ a b ∧ f (cY W) = verticalTranslateY W φ a b := by
  let j := verticalGenericImage (K := K) W φ
  let g := (Tg W a b hg).toRingHom.comp (j.comp (algebraMap A T))
  apply coords_liftable W j (verticalGenericImage_injective W φ) g (verticalCoeff W φ)
  · intro c
    change j (verticalCoeff W φ c) = Tg W a b hg (j (verticalCoeff W φ c))
    rw [verticalGenericImage_coeff,AlgHom.commutes]
  · change j (verticalTranslateX W φ a b) = Tg W a b hg (j (algebraMap A T (cX W)))
    rw [vX_on_cX,verticalGenericImage_vX,verticalGenericImage_translateX W φ a b hg]
  · change j (verticalTranslateY W φ a b) = Tg W a b hg (j (algebraMap A T (cY W)))
    rw [vY_on_cY,verticalGenericImage_vY,verticalGenericImage_translateY W φ a b hg]

private def translatedCoord : A →+* T :=
  Classical.choose (exists_translated_coord W φ a b hg)

private theorem translatedCoord_generic :
    (verticalGenericImage (K := K) W φ).comp (translatedCoord W φ a b hg) =
      (Tg W a b hg).toRingHom.comp ((verticalGenericImage (K := K) W φ).comp (algebraMap A T)) := by
  have hf : (∀ c : R, translatedCoord W φ a b hg (algebraMap R A c) = verticalCoeff W φ c) ∧
      translatedCoord W φ a b hg (cX W) = verticalTranslateX W φ a b ∧
      translatedCoord W φ a b hg (cY W) = verticalTranslateY W φ a b :=
    Classical.choose_spec (exists_translated_coord W φ a b hg)
  obtain ⟨hC,hX,hY⟩ := hf
  apply coordHom_ext W
  · intro c
    simp only [RingHom.comp_apply]
    change _ = Tg W a b hg (verticalGenericImage (K := K) W φ (verticalCoeff W φ c))
    rw [hC,verticalGenericImage_coeff,AlgHom.commutes]
  · simp only [RingHom.comp_apply]
    rw [hX,vX_on_cX,verticalGenericImage_vX,verticalGenericImage_translateX W φ a b hg]
    rfl
  · simp only [RingHom.comp_apply]
    rw [hY,vY_on_cY,verticalGenericImage_vY,verticalGenericImage_translateY W φ a b hg]
    rfl

private theorem translatedCoord_residue :
    (verticalReduction W φ).comp (translatedCoord W φ a b hg) =
      (Ts W φ a b hs).toRingHom.comp ((verticalReduction W φ).comp (algebraMap A T)) := by
  have hf : (∀ c : R, translatedCoord W φ a b hg (algebraMap R A c) = verticalCoeff W φ c) ∧
      translatedCoord W φ a b hg (cX W) = verticalTranslateX W φ a b ∧
      translatedCoord W φ a b hg (cY W) = verticalTranslateY W φ a b :=
    Classical.choose_spec (exists_translated_coord W φ a b hg)
  obtain ⟨hC,hX,hY⟩ := hf
  apply coordHom_ext W
  · intro c
    simp only [RingHom.comp_apply]
    change _ = Ts W φ a b hs (verticalReduction W φ (verticalCoeff W φ c))
    rw [hC,verticalReduction_coeff]
    change algebraMap k (Affine.FunctionField Ws) (φ c) =
      Ts W φ a b hs (algebraMap k (Affine.FunctionField Ws) (φ c))
    rw [AlgHom.commutes]
  · simp only [RingHom.comp_apply]
    rw [hX,vX_on_cX,verticalReduction_vX,verticalReduction_translateX_isTranslation W φ a b hs]
    rfl
  · simp only [RingHom.comp_apply]
    rw [hY,vY_on_cY,verticalReduction_vY,verticalReduction_translateY_isTranslation W φ a b hs]
    rfl

include hs in
private theorem translatedCoord_denominator (hφ : Function.Surjective φ)
    (s : (verticalPrime W φ).primeCompl) : IsUnit (translatedCoord W φ a b hg s.val) := by
  by_contra hn
  have hmax : translatedCoord W φ a b hg s.val ∈ IsLocalRing.maximalIdeal T := hn
  rw [← verticalReduction_ker W φ hφ] at hmax
  have hz : ((verticalReduction W φ).comp (translatedCoord W φ a b hg)) s.val = 0 := hmax
  rw [translatedCoord_residue W φ a b hg hs] at hz
  change Ts W φ a b hs (verticalReduction W φ (algebraMap A T s.val)) = 0 at hz
  rw [verticalReduction_on_integral] at hz
  have hzz := (Ts W φ a b hs).injective (hz.trans (Ts W φ a b hs).map_zero.symm)
  exact (show specializeCoordinate W φ s.val ≠ 0 from s.prop)
    ((IsFractionRing.injective _ _) (hzz.trans (map_zero _).symm))

/-- Integral translation preserves the local ring at the generic point
of the actual special fibre. -/
def verticalTranslate (hφ : Function.Surjective φ) : T →+* T :=
  IsLocalization.lift (M := (verticalPrime W φ).primeCompl)
    (translatedCoord_denominator W φ a b hg hs hφ)

theorem verticalTranslate_generic (hφ : Function.Surjective φ) :
    (verticalGenericImage (K := K) W φ).comp (verticalTranslate W φ a b hg hs hφ) =
      (Tg W a b hg).toRingHom.comp (verticalGenericImage (K := K) W φ) := by
  apply IsLocalization.ringHom_ext (M := (verticalPrime W φ).primeCompl)
  apply RingHom.ext
  intro c
  change verticalGenericImage (K := K) W φ
      (IsLocalization.lift (translatedCoord_denominator W φ a b hg hs hφ)
        (algebraMap A T c)) = _
  rw [IsLocalization.lift_eq]
  exact DFunLike.congr_fun (translatedCoord_generic W φ a b hg) c

theorem verticalTranslate_residue (hφ : Function.Surjective φ) :
    (verticalReduction W φ).comp (verticalTranslate W φ a b hg hs hφ) =
      (Ts W φ a b hs).toRingHom.comp (verticalReduction W φ) := by
  apply IsLocalization.ringHom_ext (M := (verticalPrime W φ).primeCompl)
  apply RingHom.ext
  intro c
  change verticalReduction W φ
      (IsLocalization.lift (translatedCoord_denominator W φ a b hg hs hφ)
        (algebraMap A T c)) = _
  rw [IsLocalization.lift_eq]
  exact DFunLike.congr_fun (translatedCoord_residue W φ a b hg hs) c

end Vertical

#print axioms verticalTranslate_generic
#print axioms verticalTranslate_residue

end CasselsWeierstrassVerticalTranslationLiftScratch
