module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Local Néron heights on the actual completions

The local Tate series transports term by term along an absolute-value
preserving extension, including every Core place completion of a number
field. No alternate curve or point group is needed.
-/

@[expose] public section

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Algebra K L]

private theorem logDuplicationRatio_baseChange_eq (v : AbsoluteValue K ℝ)
    (vL : AbsoluteValue L ℝ) (hv : ∀ x, vL (algebraMap K L x) = v x)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    logDuplicationRatio vL (W.baseChange L) (baseChangePointHom L W P) =
      logDuplicationRatio v W P := by
  cases P with
  | zero =>
    change logDuplicationRatio vL (W.baseChange L) (baseChangePointHom L W 0) =
      logDuplicationRatio v W 0
    rw [map_zero, logDuplicationRatio_zero, logDuplicationRatio_zero]
  | some x y h =>
    obtain ⟨h', hb⟩ := baseChangePointHom_some L W h
    rw [hb, logDuplicationRatio_some, logDuplicationRatio_some]
    have hg : (W.baseChange L).b₄ = algebraMap K L W.b₄ := W.map_b₄ (algebraMap K L)
    have hf : (W.baseChange L).b₆ = algebraMap K L W.b₆ := W.map_b₆ (algebraMap K L)
    have hi : (W.baseChange L).b₈ = algebraMap K L W.b₈ := W.map_b₈ (algebraMap K L)
    have hj : (W.baseChange L).b₂ = algebraMap K L W.b₂ := W.map_b₂ (algebraMap K L)
    have hG := hv (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈)
    have hF := hv (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    simp only [map_pow, map_mul, map_add, map_sub, map_ofNat] at hG hF
    rw [hg, hf, hi, hj, hG, hF, hv]

/-- The local Tate series uses the same absolute value along the entire doubling orbit. -/
theorem localTateHeight_baseChange_eq (v : AbsoluteValue K ℝ)
    (vL : AbsoluteValue L ℝ) (hv : ∀ x, vL (algebraMap K L x) = v x)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    localNumberFieldNeronTateHeight vL (W.baseChange L) (baseChangePointHom L W P) =
      localNumberFieldNeronTateHeight v W P := by
  have hterm (n : ℕ) :
      localTateSeriesTerm vL (W.baseChange L) (baseChangePointHom L W P) n =
        localTateSeriesTerm v W P n := by
    rw [localTateSeriesTerm, localTateSeriesTerm, ← map_nsmul,
      logDuplicationRatio_baseChange_eq v vL hv]
  have hx : (⨆ j, vL ((baseChangePointHom L W P).xRep j)) = ⨆ j, v (P.xRep j) := by
    congr 1
    funext j
    cases P with
    | zero =>
      change vL ((baseChangePointHom L W 0).xRep j) = v ((0 : W.toAffine.Point).xRep j)
      rw [map_zero]
      fin_cases j <;> simp
    | some x y h =>
      obtain ⟨h', hb⟩ := baseChangePointHom_some L W h
      rw [hb]
      fin_cases j <;> simp [hv]
  simp only [localNumberFieldNeronTateHeight, hx, hterm]

/-- The normalized local height commutes with absolute-value-preserving base change. -/
theorem localNeronHeight_baseChange_eq (v : AbsoluteValue K ℝ)
    (vL : AbsoluteValue L ℝ) (hv : ∀ x, vL (algebraMap K L x) = v x)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) :
    localNeronHeight vL (W.baseChange L)
      ⟨baseChangePointHom L W P.1, fun h ↦
        P.2 (baseChangePointHom_injective L W (h.trans (map_zero (baseChangePointHom L W)).symm))⟩ =
      localNeronHeight v W P := by
  have hΔ : (W.baseChange L).Δ = algebraMap K L W.Δ := W.map_Δ (algebraMap K L)
  simp only [localNeronHeight, localTateHeight_baseChange_eq v vL hv W, hΔ, hv]

open scoped Classical

/-- The weighted all-place sum uses the Néron expression on native completed point groups. -/
theorem numberFieldNeronTateHeight_eq_sum_completion [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) :
    numberFieldNeronTateHeight W P.1 / (Module.finrank ℚ K : ℝ) =
      ∑ᶠ v : Place K, v.weight * localNeronHeight (NormedField.toAbsoluteValue v.Completion)
        (W.baseChange v.Completion)
        ⟨baseChangePointHom v.Completion W P.1, fun h ↦
          P.2 (baseChangePointHom_injective _ W (h.trans (map_zero (baseChangePointHom v.Completion W)).symm))⟩ := by
  rw [numberFieldNeronTateHeight_eq_sum_localNeronHeight]
  congr 1
  funext v
  rw [localNeronHeight_baseChange_eq v.abv (NormedField.toAbsoluteValue v.Completion)
    (fun t ↦ v.norm_algebraMap t) W P]

end
end TruthMines.Core.NumberTheory.EllipticArithmetic
