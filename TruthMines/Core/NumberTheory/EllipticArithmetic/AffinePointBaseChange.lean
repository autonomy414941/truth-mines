module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange

/-!
# Base-change homomorphism of actual Weierstrass point groups

The original elliptic height users operate on Mathlib's affine points.
This module retains their base-change interface without a height dependency.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Base-change ellipticity instance for `(W.baseChange L).IsElliptic`. -/
instance baseChange_isElliptic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange S).IsElliptic := by
  unfold WeierstrassCurve.baseChange
  infer_instance

/-- Base-change additive homomorphism `W(K) →+ (W.baseChange L)(L)` for any number-field
extension `K ⊆ L`. -/
def baseChangePointHom {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) :
    W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  (affineCurveEqPointEquiv (F := L) (rfl : Affine.baseChange W.toAffine L =
      (W.baseChange L).toAffine)).toAddMonoidHom.comp
    ((Point.map (W' := W.toAffine) (Algebra.ofId K L)).comp
      (affineCurveEqPointEquiv (F := K)
        (by ext <;> simp [Affine.baseChange] :
          W.toAffine = Affine.baseChange W.toAffine K)).toAddMonoidHom)

/-- The Core base-change map and the native Mathlib map have the same image.
The source coordinate transport is an equivalence, and the target transport
along the definitional equality does not change the point. -/
theorem baseChangePointHom_range_eq {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) :
    (baseChangePointHom L W).range = (Point.baseChange (W' := W.toAffine) K L).range := by
  let E := affineCurveEqPointEquiv (F := K)
    (by ext <;> simp [Affine.baseChange] :
      W.toAffine = Affine.baseChange W.toAffine K)
  let f := Point.baseChange (W' := W.toAffine) K L
  have he (P : W.toAffine.Point) : baseChangePointHom L W P = f (E P) := by
    change affineCurveEqPointEquiv (F := L)
      (rfl : (W.baseChange L).toAffine = (W.baseChange L).toAffine) (f (E P)) = f (E P)
    cases f (E P) <;> rfl
  ext P
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨E Q, (he Q).symm.trans hQ⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨E.symm Q, ?_⟩
    rw [he, AddEquiv.apply_symm_apply]
    exact hQ

theorem baseChangePointHom_some {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) {x y : K} (hns : W.toAffine.Nonsingular x y) :
    ∃ hnsL : (W.baseChange L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y),
      baseChangePointHom L W (Point.some x y hns) =
        Point.some (algebraMap K L x) (algebraMap K L y) hnsL := by
  have heqK : W.toAffine = Affine.baseChange W.toAffine K := by ext <;> simp [Affine.baseChange]
  have h1 : affineCurveEqPointEquiv (F := K) heqK (Point.some x y hns) =
      Point.some x y (heqK ▸ hns) := rfl
  have h2 := Point.map_some (W' := W.toAffine) (f := Algebra.ofId K L) (heqK ▸ hns)
  exact ⟨_, h2⟩

theorem baseChangePointHom_injective {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) :
    Function.Injective (baseChangePointHom L W) := by
  exact (affineCurveEqPointEquiv (F := L)
    (rfl : Affine.baseChange W.toAffine L = (W.baseChange L).toAffine)).injective.comp
    ((Point.map_injective (W' := W.toAffine) (Algebra.ofId K L)).comp
      (affineCurveEqPointEquiv (F := K)
        (by ext <;> simp [Affine.baseChange] :
          W.toAffine = Affine.baseChange W.toAffine K)).injective)

/-- Native base-point maps commute with a homomorphism of extension fields. -/
theorem point_map_baseChangePointHom {K L M : Type*} [Field K] [DecidableEq K]
    [Field L] [DecidableEq L] [Field M] [DecidableEq M]
    [Algebra K L] [Algebra K M]
    (W : WeierstrassCurve K) (f : L →ₐ[K] M) (P : W.toAffine.Point) :
    Point.map (W' := W.toAffine) f (baseChangePointHom L W P) = baseChangePointHom M W P := by
  cases P with
  | zero =>
    change Point.map f (baseChangePointHom L W 0) = baseChangePointHom M W 0
    rw [map_zero, map_zero, map_zero]
  | some x y h =>
    obtain ⟨_, hL⟩ := baseChangePointHom_some L W h
    obtain ⟨_, hM⟩ := baseChangePointHom_some M W h
    rw [hL, hM, Point.map_some, Point.some.injEq]
    exact ⟨f.commutes x, f.commutes y⟩

/-- The actual point map induced by a field homomorphism. The algebra
structure induced by the ring homomorphism gives the native base-change
map on the same equation. -/
def ringHomPointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) :
    W.toAffine.Point →+ (W.map f).toAffine.Point :=
  letI : Algebra F K := f.toAlgebra
  baseChangePointHom K W

/-- This map preserves the actual affine coordinates. -/
theorem ringHomPointMap_some {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    ringHomPointMap W f (Point.some x y h) =
      Point.some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).mpr h) := by
  let : Algebra F K := f.toAlgebra
  obtain ⟨_, hp⟩ := baseChangePointHom_some K W h
  exact hp

theorem ringHomPointMap_injective {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) :
    Function.Injective (ringHomPointMap W f) := by
  let : Algebra F K := f.toAlgebra
  exact baseChangePointHom_injective K W

/-- If the two coordinates of a nonsingular point over the extension
are in the image of the base field, the point itself comes from the base
field. The field-embedding and fixed-field arguments are separate. -/
theorem exists_baseChangePoint_some_of_coordinate_range
    {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [Algebra K L] (W : WeierstrassCurve.Affine K)
    {x y : L} (h : (W⁄L).Nonsingular x y)
    (hx : x ∈ Set.range (algebraMap K L)) (hy : y ∈ Set.range (algebraMap K L)) :
    ∃ Q : (W⁄K).Point, Point.baseChange (W' := W) K L Q = Point.some x y h := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hn : (W⁄K).Nonsingular a b := by
    apply (W.baseChange_nonsingular (Algebra.ofId K L).injective a b).1
    simpa only [Algebra.ofId_apply, ha, hb] using h
  refine ⟨Point.some a b hn, ?_⟩
  simp only [Point.baseChange, Point.map_some, Algebra.ofId_apply, ha, hb]

/-- The point bijection induced by a field isomorphism. -/
def weierstrassPointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point where
  toFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e x) (e y)
          ((W.toAffine.map_nonsingular (f := e.toRingHom) e.injective x y).2 h)
  invFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e.symm x) (e.symm y)
          ((W.toAffine.map_nonsingular (f := e.toRingHom) e.injective
            (e.symm x) (e.symm y)).1 (by simpa using h))
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp

/-- Additive equivalence on nonsingular affine points induced by a field equivalence `e : F ≃+* L`. -/
def pointAddEquivOfFieldEquiv {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (e : F ≃+* L) (V : WeierstrassCurve F) :
    V.toAffine.Point ≃+ (V.map e.toRingHom).toAffine.Point where
  __ := weierstrassPointEquivOfRingEquiv e V
  map_add' P Q := by
    let : Algebra F L := e.toRingHom.toAlgebra
    have hm (R : V.toAffine.Point) :
        weierstrassPointEquivOfRingEquiv e V R = baseChangePointHom L V R := by
      cases R with
      | zero => exact (map_zero (baseChangePointHom L V)).symm
      | some x y h =>
        obtain ⟨h', he⟩ := baseChangePointHom_some L V h
        rw [he]
        rfl
    change weierstrassPointEquivOfRingEquiv e V (P + Q) =
      weierstrassPointEquivOfRingEquiv e V P +
        weierstrassPointEquivOfRingEquiv e V Q
    simp only [hm, map_add]
    rfl

/-- Additive equivalence `C₁.Point ≃+ C₂.Point` induced by an `F`-algebra equivalence
`e : E₁ ≃ₐ[F] E₂` between extensions whose affine curves `C₁` and `C₂` agree with
`(W.baseChange E₁).toAffine` and `(W.baseChange E₂).toAffine`. -/
def baseChangeAlgEquivPointEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [DecidableEq E₁] [DecidableEq E₂] [Algebra F E₁] [Algebra F E₂]
    (W : WeierstrassCurve F) (e : E₁ ≃ₐ[F] E₂)
    {C₁ : WeierstrassCurve.Affine E₁} {C₂ : WeierstrassCurve.Affine E₂}
    (h₁ : C₁ = (W.baseChange E₁).toAffine) (h₂ : (W.baseChange E₂).toAffine = C₂) :
    C₁.Point ≃+ C₂.Point :=
  (affineCurveEqPointEquiv h₁).trans
    ((pointAddEquivOfFieldEquiv e.toRingEquiv (W.baseChange E₁)).trans
      (affineCurveEqPointEquiv <| by
        have hmap : ((W.baseChange E₁).map e.toRingHom).toAffine =
            (W.baseChange E₂).toAffine := by
          ext <;> simp [WeierstrassCurve.baseChange, e.commutes]
        exact hmap.trans h₂))

theorem baseChangeAlgEquivPointEquiv_some {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [DecidableEq E₁] [DecidableEq E₂] [Algebra F E₁] [Algebra F E₂]
    (W : WeierstrassCurve F) (e : E₁ ≃ₐ[F] E₂)
    {C₁ : WeierstrassCurve.Affine E₁} {C₂ : WeierstrassCurve.Affine E₂}
    (h₁ : C₁ = (W.baseChange E₁).toAffine) (h₂ : (W.baseChange E₂).toAffine = C₂)
    {x y : E₁} (h : C₁.Nonsingular x y) :
    ∃ h' : C₂.Nonsingular (e x) (e y),
      baseChangeAlgEquivPointEquiv W e h₁ h₂ (.some x y h) = .some (e x) (e y) h' :=
  ⟨_, rfl⟩

theorem baseChangeAlgEquivPointEquiv_comm_map
    {F E₁ E₂ B₁ B₂ : Type*} [Field F] [Field E₁] [Field E₂] [CommRing B₁] [CommRing B₂]
    [DecidableEq E₁] [DecidableEq E₂] [Algebra F E₁] [Algebra F E₂]
    [Algebra B₁ E₁] [Algebra B₂ E₂]
    (W : WeierstrassCurve F) (e : E₁ ≃ₐ[F] E₂)
    {V₁ : WeierstrassCurve.Affine B₁} {V₂ : WeierstrassCurve.Affine B₂}
    (h₁ : (V₁ ⁄ E₁) = (W.baseChange E₁).toAffine)
    (h₂ : (W.baseChange E₂).toAffine = (V₂ ⁄ E₂))
    (σ₁ : E₁ →ₐ[B₁] E₁) (σ₂ : E₂ →ₐ[B₂] E₂)
    (hσ : ∀ x : E₁, e (σ₁ x) = σ₂ (e x)) (Q : (V₁ ⁄ E₁).Point) :
    baseChangeAlgEquivPointEquiv W e h₁ h₂ (Point.map (W' := V₁) σ₁ Q) =
      Point.map (W' := V₂) σ₂ (baseChangeAlgEquivPointEquiv W e h₁ h₂ Q) := by
  cases Q with
  | zero => rfl
  | some x y h =>
    rw [Point.map_some]
    obtain ⟨_, hT₁⟩ := baseChangeAlgEquivPointEquiv_some W e h₁ h₂ _
    obtain ⟨_, hT₂⟩ := baseChangeAlgEquivPointEquiv_some W e h₁ h₂ h
    rw [hT₁, hT₂, Point.map_some]
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hσ x, hσ y⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic
