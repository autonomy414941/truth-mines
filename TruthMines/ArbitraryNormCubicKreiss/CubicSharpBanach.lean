import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.ArbitraryNormQuadraticKreiss.QuadraticSharpBanach
import TruthMines.ArbitraryNormCubicKreiss.Defs
import TruthMines.ArbitraryNormCubicKreiss.SecondPower
import TruthMines.ArbitraryNormCubicKreiss.NilpotentLowerBounds
import TruthMines.ArbitraryNormCubicKreiss.LargeU

/-!
# Sharp Arbitrary-Norm Cubic Kreiss Reduction and Banach Power Bound (`C(3) = 27 / 4`)

Assembles the Banach-space operator reduction for the three-dimensional arbitrary-norm Kreiss matrix
constant problem originating from LeVeque–Trefethen (*BIT* 24, 1984, 584–591) and Spijker
(*BIT* 31, 1991, 551–555):

- **`BoundedCubicResolventCoverHolds`**: scalar two-point and three-point exterior resolvent-probe
  envelope condition on the remaining bounded normalized regime `3 ≤ k`, `0 < ρ < 1`,
  `k * (1 - ρ) / ρ < 28`, `a = ρ`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`, `c.im ≤ 0`, `‖a - b‖ ≤ ‖a - c‖`
  (discharged by the directed-rounding and exact rational verifiers in
  `certificates/three-dim-kreiss-constant/`).
- **`norm_pow_le_twentySeven_div_four_mul_banach_cubic`**: on any complex Banach space `E`, every
  bounded linear operator `A` annihilated by a nonzero polynomial of degree at most `3` with
  `IsKreissBounded A K` (`1 ≤ K`) satisfies `‖A ^ k‖ ≤ (27 / 4) * K` for all `k : ℕ`.
- **`normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three`**: `C_{‖·‖}(E) = 27 / 4` on
  every three-dimensional complex normed space `E`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open TruthMines.QuadraticKreissPowerBounds
open TruthMines.ArbitraryNormQuadraticKreiss

namespace TruthMines.ArbitraryNormCubicKreiss

/-! ### Scalar Two-Point and Three-Point Resolvent Envelope Bounds -/

/-- Two-point scalar resolvent-interpolant `L¹` multiplier envelope at exterior probes `z₁, z₂`. -/
noncomputable def cubicTwoPointEnvelope (a b c : ℂ) (k : ℕ) (z₁ z₂ : ℂ) : ℝ :=
  ‖cubicPsi a b c k z₁ z₂‖ +
    ‖cubicPhi a b c k z₂‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) / ((‖z₁‖ - 1) * ‖z₁ - z₂‖) +
    ‖cubicPhi a b c k z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) / ((‖z₂‖ - 1) * ‖z₁ - z₂‖)

/-- Three-point scalar resolvent-interpolant `L¹` multiplier envelope at exterior probes
`z₁, z₂, z₃`. -/
noncomputable def cubicThreePointEnvelope (a b c : ℂ) (k : ℕ) (z₁ z₂ z₃ : ℂ) : ℝ :=
  ‖cubicPsi a b c k z₂ z₃‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
      ((‖z₁‖ - 1) * ‖z₁ - z₂‖ * ‖z₁ - z₃‖) +
    ‖cubicPsi a b c k z₃ z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
      ((‖z₂‖ - 1) * ‖z₂ - z₃‖ * ‖z₂ - z₁‖) +
    ‖cubicPsi a b c k z₁ z₂‖ * (‖z₃ - a‖ * ‖z₃ - b‖ * ‖z₃ - c‖) /
      ((‖z₃‖ - 1) * ‖z₃ - z₁‖ * ‖z₃ - z₂‖)

/-- Scalar exterior resolvent-interpolant covering property on the bounded normalized regime
`3 ≤ k`, `0 < ρ < 1`, `(k : ℝ) * (1 - ρ) / ρ < 28`, `a = (ρ : ℂ)`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`,
`c.im ≤ 0`, and `‖(ρ : ℂ) - b‖ ≤ ‖(ρ : ℂ) - c‖`. -/
def BoundedCubicResolventCoverHolds : Prop :=
  ∀ (k : ℕ) (ρ : ℝ) (b c : ℂ),
    3 ≤ k → 0 < ρ → ρ < 1 → (k : ℝ) * (1 - ρ) / ρ < 28 →
    ‖b‖ ≤ ρ → ‖c‖ ≤ ρ → c.im ≤ 0 → ‖(ρ : ℂ) - b‖ ≤ ‖(ρ : ℂ) - c‖ →
    (∃ z₁ z₂ : ℂ, 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ∧ z₁ ≠ z₂ ∧
      cubicTwoPointEnvelope (ρ : ℂ) b c k z₁ z₂ ≤ 27 / 4) ∨
    (∃ z₁ z₂ z₃ : ℂ, 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ∧ 1 < ‖z₃‖ ∧
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      cubicThreePointEnvelope (ρ : ℂ) b c k z₁ z₂ z₃ ≤ 27 / 4)

/-- Any valid two-point exterior probe pair `(z₁, z₂)` bounds `‖A ^ k‖` on every complex normed
space `E` by `cubicTwoPointEnvelope a b c k z₁ z₂ * K`. -/
theorem norm_pow_le_of_cubicTwoPointEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c z₁ z₂ : ℂ} {K : ℝ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ)
    (hz₁ : 1 < ‖z₁‖) (hz₂ : 1 < ‖z₂‖) (h12 : z₁ ≠ z₂) :
    ‖A ^ k‖ ≤ cubicTwoPointEnvelope a b c k z₁ z₂ * K := by
  obtain ⟨hres₁, hb₁⟩ := hA z₁ hz₁
  obtain ⟨hres₂, hb₂⟩ := hA z₂ hz₂
  have h1_le_K : ‖(1 : E →L[ℂ] E)‖ ≤ K := ContinuousLinearMap.norm_id_le.trans hK1
  have hr₁ : ‖resolvent A z₁‖ ≤ K / (‖z₁‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb₁
  have hr₂ : ‖resolvent A z₂‖ ≤ K / (‖z₂‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb₂
  rw [cubic_resolvent_two_point hfac k h12 hres₁ hres₂]
  have htri1 := norm_add_le
    (cubicPsi a b c k z₁ z₂ • (1 : E →L[ℂ] E) +
      (cubicPhi a b c k z₂ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) / (z₁ - z₂)) • resolvent A z₁)
    ((cubicPhi a b c k z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) / (z₂ - z₁)) • resolvent A z₂)
  have htri2 := norm_add_le
    (cubicPsi a b c k z₁ z₂ • (1 : E →L[ℂ] E))
    ((cubicPhi a b c k z₂ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) / (z₁ - z₂)) • resolvent A z₁)
  have ht0 : ‖cubicPsi a b c k z₁ z₂ • (1 : E →L[ℂ] E)‖ ≤ ‖cubicPsi a b c k z₁ z₂‖ * K := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h1_le_K (norm_nonneg _)
  have ht1 : ‖(cubicPhi a b c k z₂ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) / (z₁ - z₂)) •
      resolvent A z₁‖ ≤
      (‖cubicPhi a b c k z₂‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
        ((‖z₁‖ - 1) * ‖z₁ - z₂‖)) * K := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul]
    calc (‖cubicPhi a b c k z₂‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) / ‖z₁ - z₂‖) *
          ‖resolvent A z₁‖
        ≤ (‖cubicPhi a b c k z₂‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) / ‖z₁ - z₂‖) *
            (K / (‖z₁‖ - 1)) :=
          mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ = (‖cubicPhi a b c k z₂‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
            ((‖z₁‖ - 1) * ‖z₁ - z₂‖)) * K := by
          rw [div_mul_div_comm, mul_comm ‖z₁ - z₂‖ (‖z₁‖ - 1), mul_div_right_comm]
  have ht2 : ‖(cubicPhi a b c k z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) / (z₂ - z₁)) •
      resolvent A z₂‖ ≤
      (‖cubicPhi a b c k z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
        ((‖z₂‖ - 1) * ‖z₁ - z₂‖)) * K := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul, norm_sub_rev z₂ z₁]
    calc (‖cubicPhi a b c k z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) / ‖z₁ - z₂‖) *
          ‖resolvent A z₂‖
        ≤ (‖cubicPhi a b c k z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) / ‖z₁ - z₂‖) *
            (K / (‖z₂‖ - 1)) :=
          mul_le_mul_of_nonneg_left hr₂ (by positivity)
      _ = (‖cubicPhi a b c k z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
            ((‖z₂‖ - 1) * ‖z₁ - z₂‖)) * K := by
          rw [div_mul_div_comm, mul_comm ‖z₁ - z₂‖ (‖z₂‖ - 1), mul_div_right_comm]
  dsimp only [cubicTwoPointEnvelope]
  linarith

/-- Any valid three-point exterior probe triple `(z₁, z₂, z₃)` bounds `‖A ^ k‖` on every complex
normed space `E` by `cubicThreePointEnvelope a b c k z₁ z₂ z₃ * K`. -/
theorem norm_pow_le_of_cubicThreePointEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c z₁ z₂ z₃ : ℂ} {K : ℝ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hA : IsKreissBounded A K) (k : ℕ)
    (hz₁ : 1 < ‖z₁‖) (hz₂ : 1 < ‖z₂‖) (hz₃ : 1 < ‖z₃‖)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    ‖A ^ k‖ ≤ cubicThreePointEnvelope a b c k z₁ z₂ z₃ * K := by
  obtain ⟨hres₁, hb₁⟩ := hA z₁ hz₁
  obtain ⟨hres₂, hb₂⟩ := hA z₂ hz₂
  obtain ⟨hres₃, hb₃⟩ := hA z₃ hz₃
  have hr₁ : ‖resolvent A z₁‖ ≤ K / (‖z₁‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb₁
  have hr₂ : ‖resolvent A z₂‖ ≤ K / (‖z₂‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb₂
  have hr₃ : ‖resolvent A z₃‖ ≤ K / (‖z₃‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb₃
  rw [cubic_resolvent_three_point hfac k h12 h13 h23 hres₁ hres₂ hres₃]
  have htri1 := norm_add_le
    ((cubicPsi a b c k z₂ z₃ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) /
        ((z₁ - z₂) * (z₁ - z₃))) • resolvent A z₁ +
      (cubicPsi a b c k z₃ z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) /
        ((z₂ - z₃) * (z₂ - z₁))) • resolvent A z₂)
    ((cubicPsi a b c k z₁ z₂ * ((z₃ - a) * (z₃ - b) * (z₃ - c)) /
        ((z₃ - z₁) * (z₃ - z₂))) • resolvent A z₃)
  have htri2 := norm_add_le
    ((cubicPsi a b c k z₂ z₃ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) /
        ((z₁ - z₂) * (z₁ - z₃))) • resolvent A z₁)
    ((cubicPsi a b c k z₃ z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) /
        ((z₂ - z₃) * (z₂ - z₁))) • resolvent A z₂)
  have ht1 : ‖(cubicPsi a b c k z₂ z₃ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) /
      ((z₁ - z₂) * (z₁ - z₃))) • resolvent A z₁‖ ≤
      (‖cubicPsi a b c k z₂ z₃‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
        ((‖z₁‖ - 1) * ‖z₁ - z₂‖ * ‖z₁ - z₃‖)) * K := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    calc (‖cubicPsi a b c k z₂ z₃‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
          (‖z₁ - z₂‖ * ‖z₁ - z₃‖)) * ‖resolvent A z₁‖
        ≤ (‖cubicPsi a b c k z₂ z₃‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
            (‖z₁ - z₂‖ * ‖z₁ - z₃‖)) * (K / (‖z₁‖ - 1)) :=
          mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ = (‖cubicPsi a b c k z₂ z₃‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
            ((‖z₁‖ - 1) * ‖z₁ - z₂‖ * ‖z₁ - z₃‖)) * K := by
          rw [div_mul_div_comm, show (‖z₁ - z₂‖ * ‖z₁ - z₃‖) * (‖z₁‖ - 1) =
            (‖z₁‖ - 1) * ‖z₁ - z₂‖ * ‖z₁ - z₃‖ by ring, mul_div_right_comm]
  have ht2 : ‖(cubicPsi a b c k z₃ z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) /
      ((z₂ - z₃) * (z₂ - z₁))) • resolvent A z₂‖ ≤
      (‖cubicPsi a b c k z₃ z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
        ((‖z₂‖ - 1) * ‖z₂ - z₃‖ * ‖z₂ - z₁‖)) * K := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    calc (‖cubicPsi a b c k z₃ z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
          (‖z₂ - z₃‖ * ‖z₂ - z₁‖)) * ‖resolvent A z₂‖
        ≤ (‖cubicPsi a b c k z₃ z₁‖ * (‖z₂ - a‖ * (‖z₂ - b‖) * ‖z₂ - c‖) /
            (‖z₂ - z₃‖ * ‖z₂ - z₁‖)) * (K / (‖z₂‖ - 1)) :=
          mul_le_mul_of_nonneg_left hr₂ (by positivity)
      _ = (‖cubicPsi a b c k z₃ z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
            ((‖z₂‖ - 1) * ‖z₂ - z₃‖ * ‖z₂ - z₁‖)) * K := by
          rw [div_mul_div_comm, show (‖z₂ - z₃‖ * ‖z₂ - z₁‖) * (‖z₂‖ - 1) =
            (‖z₂‖ - 1) * ‖z₂ - z₃‖ * ‖z₂ - z₁‖ by ring, mul_div_right_comm, mul_assoc ‖z₂ - a‖]
  have ht3 : ‖(cubicPsi a b c k z₁ z₂ * ((z₃ - a) * (z₃ - b) * (z₃ - c)) /
      ((z₃ - z₁) * (z₃ - z₂))) • resolvent A z₃‖ ≤
      (‖cubicPsi a b c k z₁ z₂‖ * (‖z₃ - a‖ * ‖z₃ - b‖ * ‖z₃ - c‖) /
        ((‖z₃‖ - 1) * ‖z₃ - z₁‖ * ‖z₃ - z₂‖)) * K := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    calc (‖cubicPsi a b c k z₁ z₂‖ * (‖z₃ - a‖ * ‖z₃ - b‖ * ‖z₃ - c‖) /
          (‖z₃ - z₁‖ * ‖z₃ - z₂‖)) * ‖resolvent A z₃‖
        ≤ (‖cubicPsi a b c k z₁ z₂‖ * (‖z₃ - a‖ * ‖z₃ - b‖ * ‖z₃ - c‖) /
            (‖z₃ - z₁‖ * ‖z₃ - z₂‖)) * (K / (‖z₃‖ - 1)) :=
          mul_le_mul_of_nonneg_left hr₃ (by positivity)
      _ = (‖cubicPsi a b c k z₁ z₂‖ * (‖z₃ - a‖ * ‖z₃ - b‖ * ‖z₃ - c‖) /
            ((‖z₃‖ - 1) * ‖z₃ - z₁‖ * ‖z₃ - z₂‖)) * K := by
          rw [div_mul_div_comm, show (‖z₃ - z₁‖ * ‖z₃ - z₂‖) * (‖z₃‖ - 1) =
            (‖z₃‖ - 1) * ‖z₃ - z₁‖ * ‖z₃ - z₂‖ by ring, mul_div_right_comm]
  dsimp only [cubicThreePointEnvelope]
  linarith

/-! ### Root Symmetry, Radial Dilation, Conjugation, and Degeneracy Reduction -/

section BanachReduction

private theorem cubic_factor_swap12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (a b c : ℂ) :
    (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) =
      (A - b • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) := by
  rw [linear_factor_comm A a b]

private theorem cubic_factor_swap23 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (a b c : ℂ) :
    (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) =
      (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) := by
  rw [mul_assoc, linear_factor_comm A b c, ← mul_assoc]

private theorem cubic_factor_swap13 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (a b c : ℂ) :
    (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) =
      (A - c • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) := by
  rw [cubic_factor_swap23 A a b c, cubic_factor_swap12 A a c b, cubic_factor_swap23 A c a b]

private theorem le_of_mul_pow_le_for_Ioo_cubic {x M : ℝ} (k : ℕ) (hM : 0 ≤ M)
    (h : ∀ η : ℝ, 0 < η → η < 1 → η ^ k * x ≤ M) : x ≤ M := by
  by_contra hgt
  push Not at hgt
  have hxpos : 0 < x := by linarith
  rcases k with _ | m
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    simp only [pow_zero, one_mul] at hhalf; linarith
  · set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    set ε : ℝ := min (1 / 2) ((x - M) / (2 * (n : ℝ) * x))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_rhs : ε ≤ (x - M) / (2 * (n : ℝ) * x) := min_le_right _ _
    have hbound := h (1 - ε) (by linarith) (by linarith)
    have hbern' : 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
      clear hbound hε_le_rhs hn_pos h
      induction n with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hj := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - ε)
        have hnn : 0 ≤ (j : ℝ) * ε ^ 2 := by positivity
        linarith [show (1 - (j : ℝ) * ε) * (1 - ε) = 1 - ((j : ℝ) + 1) * ε + (j : ℝ) * ε ^ 2 by ring]
    have hstep1 : (1 - (n : ℝ) * ε) * x ≤ (1 - ε) ^ n * x :=
      mul_le_mul_of_nonneg_right hbern' hxpos.le
    have hmul_ε : (n : ℝ) * ε * x ≤ (x - M) / 2 := by
      have hden : 0 < 2 * (n : ℝ) * x := by positivity
      have h1 : ε * (2 * (n : ℝ) * x) ≤ x - M := (le_div_iff₀ hden).mp hε_le_rhs
      linarith
    linarith

/-- Normalized strict-disk reduction (`a = (ρ : ℂ)`, `0 < ρ < 1`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`,
`c.im ≤ 0`, `‖a - b‖ ≤ ‖a - c‖`, `3 ≤ k`), combining `norm_pow_le_of_large_u` for `28 ≤ u` with
`BoundedCubicResolventCoverHolds` for `u < 28`. -/
private theorem norm_pow_le_of_normalized_strict_disk
    (hCert : BoundedCubicResolventCoverHolds)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - (ρ : ℂ) • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) (hcim : c.im ≤ 0)
    (hab_le : ‖(ρ : ℂ) - b‖ ≤ ‖(ρ : ℂ) - c‖) (hk3 : 3 ≤ k) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  by_cases hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ
  · exact norm_pow_le_of_large_u hfac hK1 hA hρ0 hρ1 rfl hb hc hab_le hk3 hu28
  · have hu_lt : (k : ℝ) * (1 - ρ) / ρ < 28 := lt_of_not_ge hu28
    rcases hCert k ρ b c hk3 hρ0 hρ1 hu_lt hb hc hcim hab_le with
      ⟨z₁, z₂, hz₁, hz₂, h12, henv2⟩ | ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, h12, h13, h23, henv3⟩
    · exact (norm_pow_le_of_cubicTwoPointEnvelope hfac hK1 hA k hz₁ hz₂ h12).trans
        (mul_le_mul_of_nonneg_right henv2 hK0)
    · exact (norm_pow_le_of_cubicThreePointEnvelope hfac hA k hz₁ hz₂ hz₃ h12 h13 h23).trans
        (mul_le_mul_of_nonneg_right henv3 hK0)

/-- Strict-disk reduction (`‖a‖ < 1`, `‖b‖ ≤ ‖a‖`, `‖c‖ ≤ ‖a‖`, `‖a - b‖ ≤ ‖a - c‖`, `3 ≤ k`),
rotating `a` to `(‖a‖ : ℂ)` via `isKreissBounded_unit_smul` and conjugating via `ConjSpace` when
`0 < c.im`. -/
private theorem norm_pow_le_of_ordered_lt_one
    (hCert : BoundedCubicResolventCoverHolds)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) (ha1 : ‖a‖ < 1)
    (hab_le : ‖a - b‖ ≤ ‖a - c‖) (hk3 : 3 ≤ k) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  set ρ : ℝ := ‖a‖
  rcases eq_or_lt_of_le (norm_nonneg a) with hρ0 | hρpos
  · have ha0 : a = 0 := norm_eq_zero.mp hρ0.symm
    have hb0 : b = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg b))
    have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg c))
    have hcube : A ^ 3 = 0 := by
      have h3 : A ^ 3 = A * A * A := by rw [pow_succ, pow_succ, pow_one]
      rw [h3]
      simpa [ha0, hb0, hc0] using hfac
    have hpow0 : A ^ k = 0 := by
      rw [← Nat.add_sub_of_le hk3, pow_add, hcube, zero_mul]
    rw [hpow0, norm_zero]; positivity
  · have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp hρpos.ne'
    let u : ℂ := (ρ : ℂ) / a
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρpos.le, div_self hρpos.ne']
    let A₂ : E →L[ℂ] E := u • A
    let b₂ : ℂ := u * b
    let c₂ : ℂ := u * c
    have hA₂ : IsKreissBounded A₂ K := isKreissBounded_unit_smul hu_norm hA
    have hua : u * a = (ρ : ℂ) := div_mul_cancel₀ (ρ : ℂ) ha_ne
    have hfac₂ : (A₂ - (ρ : ℂ) • (1 : E →L[ℂ] E)) * (A₂ - b₂ • (1 : E →L[ℂ] E)) *
        (A₂ - c₂ • (1 : E →L[ℂ] E)) = 0 := by
      have hf1 : A₂ - (ρ : ℂ) • (1 : E →L[ℂ] E) = u • (A - a • (1 : E →L[ℂ] E)) := by
        dsimp only [A₂]; rw [smul_sub, smul_smul, hua]
      have hf2 : A₂ - b₂ • (1 : E →L[ℂ] E) = u • (A - b • (1 : E →L[ℂ] E)) := by
        dsimp only [A₂, b₂]; rw [smul_sub, smul_smul]
      have hf3 : A₂ - c₂ • (1 : E →L[ℂ] E) = u • (A - c • (1 : E →L[ℂ] E)) := by
        dsimp only [A₂, c₂]; rw [smul_sub, smul_smul]
      rw [hf1, hf2, hf3, smul_mul_smul_comm, smul_mul_smul_comm, hfac, smul_zero]
    have hb₂ : ‖b₂‖ ≤ ρ := by dsimp only [b₂]; rw [norm_mul, hu_norm, one_mul]; exact hb
    have hc₂ : ‖c₂‖ ≤ ρ := by dsimp only [c₂]; rw [norm_mul, hu_norm, one_mul]; exact hc
    have hab₂ : ‖(ρ : ℂ) - b₂‖ ≤ ‖(ρ : ℂ) - c₂‖ := by
      have h1 : (ρ : ℂ) - b₂ = u * (a - b) := by dsimp only [b₂]; rw [mul_sub, hua]
      have h2 : (ρ : ℂ) - c₂ = u * (a - c) := by dsimp only [c₂]; rw [mul_sub, hua]
      rw [h1, h2, norm_mul, norm_mul, hu_norm, one_mul, one_mul]
      exact hab_le
    have hA₂_pow : ‖A₂ ^ k‖ = ‖A ^ k‖ := by
      dsimp only [A₂]
      rw [smul_pow, norm_smul, norm_pow, hu_norm, one_pow, one_mul]
    rw [← hA₂_pow]
    rcases le_or_gt c₂.im 0 with hcim | hcim
    · exact norm_pow_le_of_normalized_strict_disk hCert hfac₂ hK1 hA₂ hρpos ha1 hb₂ hc₂ hcim hab₂ hk3
    · let A₃ : ConjSpace E →L[ℂ] ConjSpace E := ConjSpace.conjCLM A₂
      let b₃ : ℂ := starRingEnd ℂ b₂
      let c₃ : ℂ := starRingEnd ℂ c₂
      have hA₃ : IsKreissBounded A₃ K := ConjSpace.isKreissBounded_conjCLM hA₂
      have hfac₃ : (A₃ - (ρ : ℂ) • (1 : ConjSpace E →L[ℂ] ConjSpace E)) *
          (A₃ - b₃ • (1 : ConjSpace E →L[ℂ] ConjSpace E)) *
          (A₃ - c₃ • (1 : ConjSpace E →L[ℂ] ConjSpace E)) = 0 := by
        have h0 := congrArg ConjSpace.conjCLM hfac₂
        simp only [ConjSpace.conjCLM_zero, ConjSpace.conjCLM_mul, ConjSpace.conjCLM_sub,
          ConjSpace.conjCLM_smul, ConjSpace.conjCLM_one, Complex.conj_ofReal] at h0
        exact h0
      have hb₃ : ‖b₃‖ ≤ ρ := by dsimp only [b₃]; rw [Complex.norm_conj]; exact hb₂
      have hc₃ : ‖c₃‖ ≤ ρ := by dsimp only [c₃]; rw [Complex.norm_conj]; exact hc₂
      have hcim₃ : c₃.im ≤ 0 := by
        dsimp only [c₃]; rw [Complex.conj_im]; linarith
      have hab₃ : ‖(ρ : ℂ) - b₃‖ ≤ ‖(ρ : ℂ) - c₃‖ := by
        have h1 : (ρ : ℂ) - b₃ = starRingEnd ℂ ((ρ : ℂ) - b₂) := by
          dsimp only [b₃]; rw [map_sub, Complex.conj_ofReal]
        have h2 : (ρ : ℂ) - c₃ = starRingEnd ℂ ((ρ : ℂ) - c₂) := by
          dsimp only [c₃]; rw [map_sub, Complex.conj_ofReal]
        rw [h1, h2, Complex.norm_conj, Complex.norm_conj]
        exact hab₂
      have hA₃_pow : ‖A₃ ^ k‖ = ‖A₂ ^ k‖ := by
        dsimp only [A₃]
        rw [← ConjSpace.conjCLM_pow, ConjSpace.norm_conjCLM]
      rw [← hA₃_pow]
      exact norm_pow_le_of_normalized_strict_disk hCert hfac₃ hK1 hA₃ hρpos ha1 hb₃ hc₃ hcim₃ hab₃ hk3

/-- **Sharp arbitrary-dimension Banach cubic Kreiss theorem**: assuming
`BoundedCubicResolventCoverHolds` on the bounded normalized regime, every bounded linear operator `A`
on an arbitrary complex Banach space `E` annihilated by a nonzero polynomial of degree at most `3`
with `IsKreissBounded A K` (`1 ≤ K`) satisfies `‖A ^ k‖ ≤ (27 / 4) * K` for all `k : ℕ`. -/
theorem norm_pow_le_twentySeven_div_four_mul_banach_cubic
    (hCert : BoundedCubicResolventCoverHolds)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ}
    (hcubic : IsAnnihilatedByCubic A) (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  match k with
  | 0 =>
    rw [pow_zero]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  | 1 =>
    rw [pow_one]
    have h4 := norm_le_four_mul_of_banach hK1 hA
    linarith
  | 2 =>
    exact norm_sq_le_twentySeven_div_four_mul_of_banach hK1 hA
  | m + 3 =>
    obtain ⟨a, b, c, hfac⟩ := (isAnnihilatedByCubic_iff_exists_roots A).mp hcubic
    have hquad_le : IsAnnihilatedByQuadratic A → ‖A ^ (m + 3)‖ ≤ (27 / 4) * K := fun hq => by
      have h4 := norm_pow_le_four_mul_banach_quadratic hq hK1 hA (m + 3)
      linarith
    by_cases hab0 : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) = 0
    · exact hquad_le ((isAnnihilatedByQuadratic_iff_exists_roots A).mpr ⟨a, b, hab0⟩)
    · by_cases hac0 : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0
      · exact hquad_le ((isAnnihilatedByQuadratic_iff_exists_roots A).mpr ⟨a, c, hac0⟩)
      · by_cases hbc0 : (A - b • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0
        · exact hquad_le ((isAnnihilatedByQuadratic_iff_exists_roots A).mpr ⟨b, c, hbc0⟩)
        · have hmem_spec : ∀ r s t : ℂ,
              (A - r • (1 : E →L[ℂ] E)) * (A - s • (1 : E →L[ℂ] E)) *
                (A - t • (1 : E →L[ℂ] E)) = 0 →
              (A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E)) ≠ 0 → ‖r‖ ≤ 1 := by
            intro r s t hfst hst_ne
            have hex : ∃ x : E, ((A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E))) x ≠ 0 := by
              by_contra hall; push Not at hall
              exact hst_ne (ContinuousLinearMap.ext hall)
            obtain ⟨x, hx⟩ := hex
            have heig : A (((A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E))) x) =
                r • (((A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E))) x) := by
              have hfst' : (A - r • (1 : E →L[ℂ] E)) *
                  ((A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E))) = 0 := by
                rw [← mul_assoc]; exact hfst
              have h0 := congrArg (fun (L : E →L[ℂ] E) => L x) hfst'
              change A (((A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E))) x) -
                r • (((A - s • (1 : E →L[ℂ] E)) * (A - t • (1 : E →L[ℂ] E))) x) = 0 at h0
              exact sub_eq_zero.mp h0
            exact norm_le_one_of_mem_spectrum_of_isKreissBounded hA
              (TruthMines.Core.mem_spectrum_of_eigenvector A hx heig)
          have ha_le1 : ‖a‖ ≤ 1 := hmem_spec a b c hfac hbc0
          have hfac_bac : (A - b • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) *
              (A - c • (1 : E →L[ℂ] E)) = 0 := by
            rw [← cubic_factor_swap12 A a b c]; exact hfac
          have hb_le1 : ‖b‖ ≤ 1 := hmem_spec b a c hfac_bac hac0
          have hfac_cba : (A - c • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
              (A - a • (1 : E →L[ℂ] E)) = 0 := by
            rw [← cubic_factor_swap13 A a b c]; exact hfac
          have hba0 : (A - b • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) ≠ 0 := by
            rw [linear_factor_comm A b a]; exact hab0
          have hc_le1 : ‖c‖ ≤ 1 := hmem_spec c b a hfac_cba hba0
          have hmax : ∃ a₁ b₁ c₁ : ℂ, ‖b₁‖ ≤ ‖a₁‖ ∧ ‖c₁‖ ≤ ‖a₁‖ ∧ ‖a₁‖ ≤ 1 ∧
              (A - a₁ • (1 : E →L[ℂ] E)) * (A - b₁ • (1 : E →L[ℂ] E)) *
                (A - c₁ • (1 : E →L[ℂ] E)) = 0 := by
            rcases le_total ‖b‖ ‖a‖ with hba | hab
            · rcases le_total ‖c‖ ‖a‖ with hca | hac
              · exact ⟨a, b, c, hba, hca, ha_le1, hfac⟩
              · exact ⟨c, b, a, hba.trans hac, hac, hc_le1, hfac_cba⟩
            · rcases le_total ‖c‖ ‖b‖ with hcb | hbc
              · exact ⟨b, a, c, hab, hcb, hb_le1, hfac_bac⟩
              · exact ⟨c, b, a, hbc, hab.trans hbc, hc_le1, hfac_cba⟩
          obtain ⟨a₁, b₁, c₁, hb₁, hc₁, ha₁_le1, hfac₁⟩ := hmax
          have hord : ∃ a₀ b₀ c₀ : ℂ, ‖b₀‖ ≤ ‖a₀‖ ∧ ‖c₀‖ ≤ ‖a₀‖ ∧ ‖a₀‖ ≤ 1 ∧
              ‖a₀ - b₀‖ ≤ ‖a₀ - c₀‖ ∧
              (A - a₀ • (1 : E →L[ℂ] E)) * (A - b₀ • (1 : E →L[ℂ] E)) *
                (A - c₀ • (1 : E →L[ℂ] E)) = 0 := by
            rcases le_total ‖a₁ - b₁‖ ‖a₁ - c₁‖ with hle | hle
            · exact ⟨a₁, b₁, c₁, hb₁, hc₁, ha₁_le1, hle, hfac₁⟩
            · refine ⟨a₁, c₁, b₁, hc₁, hb₁, ha₁_le1, hle, ?_⟩
              rw [← cubic_factor_swap23 A a₁ b₁ c₁]; exact hfac₁
          obtain ⟨a₀, b₀, c₀, hb₀, hc₀, ha₀_le1, habc₀, hfac₀⟩ := hord
          refine le_of_mul_pow_le_for_Ioo_cubic (m + 3) (by positivity) fun η hη0 hη1 => ?_
          have hηA : IsKreissBounded ((η : ℂ) • A) K :=
            isKreissBounded_smul_of_mem_Ioo hη0 hη1 hA
          have hfac' : ((η : ℂ) • A - ((η : ℂ) * a₀) • (1 : E →L[ℂ] E)) *
              ((η : ℂ) • A - ((η : ℂ) * b₀) • (1 : E →L[ℂ] E)) *
              ((η : ℂ) • A - ((η : ℂ) * c₀) • (1 : E →L[ℂ] E)) = 0 := by
            have h1 : (η : ℂ) • A - ((η : ℂ) * a₀) • (1 : E →L[ℂ] E) =
                (η : ℂ) • (A - a₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
            have h2 : (η : ℂ) • A - ((η : ℂ) * b₀) • (1 : E →L[ℂ] E) =
                (η : ℂ) • (A - b₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
            have h3 : (η : ℂ) • A - ((η : ℂ) * c₀) • (1 : E →L[ℂ] E) =
                (η : ℂ) • (A - c₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
            rw [h1, h2, h3, smul_mul_smul_comm, smul_mul_smul_comm, hfac₀, smul_zero]
          have hb' : ‖(η : ℂ) * b₀‖ ≤ ‖(η : ℂ) * a₀‖ := by
            rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left hb₀ (norm_nonneg _)
          have hc' : ‖(η : ℂ) * c₀‖ ≤ ‖(η : ℂ) * a₀‖ := by
            rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left hc₀ (norm_nonneg _)
          have ha1' : ‖(η : ℂ) * a₀‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]; nlinarith
          have habc' : ‖(η : ℂ) * a₀ - (η : ℂ) * b₀‖ ≤ ‖(η : ℂ) * a₀ - (η : ℂ) * c₀‖ := by
            rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left habc₀ (norm_nonneg _)
          have hbound := norm_pow_le_of_ordered_lt_one hCert hfac' hK1 hηA hb' hc' ha1' habc'
            (by omega : 3 ≤ m + 3)
          rw [smul_pow, norm_smul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hη0.le] at hbound
          exact hbound

end BanachReduction

/-! ### Finite-Dimensional Norm-Universal Cubic Kreiss Multiplier Theorems -/

section FiniteDimensionalCubic

/-- On any finite-dimensional complex normed space `E` with `Module.finrank ℂ E ≤ 3`, every
finite-Kreiss-constant operator satisfies `M(A) / 𝒦(A) ≤ 27 / 4`. -/
theorem powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three
    (hCert : BoundedCubicResolventCoverHolds)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 3) (A : E →L[ℂ] E) (hfin : kreissConstant A ≠ ⊤) :
    powerSup A / kreissConstant A ≤ (27 / 4 : ℝ≥0∞) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  by_cases hnt : Nontrivial E
  · set K : ℝ := (kreissConstant A).toReal
    have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
    have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
    have hKpos : 0 < K := by linarith
    have hcubic : IsAnnihilatedByCubic A :=
      isAnnihilatedByCubic_of_finrank_le_three hdim A
    have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
    have hpow_le : powerSup A ≤ ENNReal.ofReal ((27 / 4) * K) :=
      iSup_le fun k => ENNReal.ofReal_le_ofReal
        (norm_pow_le_twentySeven_div_four_mul_banach_cubic hCert hcubic hK1 hA k)
    have h274 : ENNReal.ofReal (27 / 4 : ℝ) = (27 / 4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    calc powerSup A / kreissConstant A
        ≤ ENNReal.ofReal ((27 / 4) * K) / ENNReal.ofReal K := by
          rw [hKA_eq]; exact ENNReal.div_le_div_right hpow_le (ENNReal.ofReal K)
      _ = ENNReal.ofReal (((27 / 4) * K) / K) := (ENNReal.ofReal_div_of_pos hKpos).symm
      _ = ENNReal.ofReal (27 / 4 : ℝ) := by rw [mul_div_cancel_right₀ _ hKpos.ne']
      _ = (27 / 4 : ℝ≥0∞) := h274
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hpow0 : powerSup A = 0 := by
      unfold powerSup
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have h0 : A ^ k = 0 := Subsingleton.elim _ _
      simp [h0]
    rw [hpow0, ENNReal.zero_div]
    exact bot_le

/-- On any finite-dimensional complex normed space `E` with `Module.finrank ℂ E ≤ 3`,
`normKreissMultiplier E ≤ 27 / 4`. -/
theorem normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three
    (hCert : BoundedCubicResolventCoverHolds)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 3) :
    normKreissMultiplier E ≤ (27 / 4 : ℝ≥0∞) :=
  iSup_le fun A => iSup_le fun hfin =>
    powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three hCert hdim A hfin

/-- **Exact three-dimensional arbitrary-norm Kreiss multiplier theorem (`C_{‖·‖}(E) = 27 / 4`)**: on
every three-dimensional complex normed space `E`, the supremum `normKreissMultiplier E` equals
`27 / 4`. -/
theorem normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three
    (hCert : BoundedCubicResolventCoverHolds)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 3) :
    normKreissMultiplier E = (27 / 4 : ℝ≥0∞) :=
  le_antisymm
    (normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three hCert (by omega))
    (twentySeven_div_four_le_normKreissMultiplier_of_three_le_finrank (by omega))

end FiniteDimensionalCubic

end TruthMines.ArbitraryNormCubicKreiss
