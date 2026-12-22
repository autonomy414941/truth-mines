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
  intro P₁ P₂ h
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ hns₂ =>
      obtain ⟨hnsL₂, hs₂⟩ := baseChangePointHom_some L W hns₂
      change baseChangePointHom L W 0 = _ at h
      rw [map_zero, hs₂] at h
      exact absurd h (by simp)
  | some x₁ y₁ hns₁ =>
    obtain ⟨hnsL₁, hs₁⟩ := baseChangePointHom_some L W hns₁
    cases P₂ with
    | zero =>
      change _ = baseChangePointHom L W 0 at h
      rw [hs₁, map_zero] at h
      exact absurd h (by simp)
    | some x₂ y₂ hns₂ =>
      obtain ⟨hnsL₂, hs₂⟩ := baseChangePointHom_some L W hns₂
      have hinj := Point.some.inj (hs₁.symm.trans (h.trans hs₂))
      rw [Point.some.injEq]
      exact ⟨(algebraMap K L).injective hinj.1, (algebraMap K L).injective hinj.2⟩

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

end TruthMines.Core.NumberTheory.EllipticArithmetic
