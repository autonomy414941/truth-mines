module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.PadicGaugeMeasure
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineTranslation
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Target statement: p-adic Tamagawa Haar normalization

The target is comparison of the existing residue-atlas gauge measure with
a finite translation-invariant measure on the ambient Weierstrass Borel space.
The normalization uses the actual smooth reduction subgroup and index, and the
existing local Euler polynomial. The final comparison below is a proposition,
not a proved theorem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Classical ENNReal

/-- The usual affine chart, with the one point outside it. This representation
is for the Borel structure, not a topology in which infinity is isolated. -/
def nativePointAffineBorelCoordinates {K : Type*} [Field K]
    (W : WeierstrassCurve K) : W.toAffine.Point → PUnit.{1} ⊕ (K × K)
  | .zero => Sum.inl PUnit.unit
  | .some x y _ => Sum.inr (x, y)

theorem nativePointAffineBorelCoordinates_injective {K : Type*} [Field K]
    (W : WeierstrassCurve K) : Function.Injective (nativePointAffineBorelCoordinates W) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · cases hPQ
  · cases hPQ
  · obtain ⟨hx, hy⟩ : x = x' ∧ y = y' := by
      simpa only [nativePointAffineBorelCoordinates, Sum.inr.injEq, Prod.mk.injEq] using hPQ
    subst x'
    subst y'
    rfl

/-- The Borel structure of the ordinary affine chart and the Borel
singleton at infinity, independently of the integral residue atlas. -/
@[instance_reducible]
def nativePointAmbientBorel {K : Type*} [Field K] [TopologicalSpace K]
    (W : WeierstrassCurve K) : MeasurableSpace W.toAffine.Point :=
  letI : MeasurableSpace K := borel K
  .comap (nativePointAffineBorelCoordinates W) inferInstance

/-- The local Tamagawa measure assertion on the native p-adic curve.
All existence, subgroup, invariance and atlas comparison requirements
are included in the assertion rather than taken as assumptions. -/
def PadicTamagawaHaarNormalization (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal (integers ℚ_[p])] : Prop :=
  letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  ∃ (E₀ E₁ : AddSubgroup W.toAffine.Point) (μ : Measure W.toAffine.Point),
    (E₀ : Set W.toAffine.Point) = {P | ∃ Q, nativeSmoothSpecializes W P Q} ∧
    (E₁ : Set W.toAffine.Point) = {P | nativeSmoothSpecializes W P 0} ∧
    0 < E₀.index ∧
    MeasurableSet (E₀ : Set W.toAffine.Point) ∧ MeasurableSet (E₁ : Set W.toAffine.Point) ∧
    μ Set.univ < ∞ ∧
    (∀ P, Measurable (fun Q => P + Q) ∧ Measure.map (fun Q => P + Q) μ = μ) ∧
    μ (E₁ : Set W.toAffine.Point) = ENNReal.ofReal ((p : ℝ)⁻¹) ∧
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val) ∧
    μ.restrict (E₀ : Set W.toAffine.Point) =
      Measure.map (fun P : NativeSmoothDomain W => P.val) (nativeSmoothGaugeMeasure W valuationIntegerHaar) ∧
    μ Set.univ = (E₀.index : ℝ≥0∞) * ENNReal.ofReal
      (((W.localPolynomial (integers ℚ_[p])).eval₂ (Int.castRingHom ℚ)
        ((p : ℚ)⁻¹) : ℚ) : ℝ)


end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
