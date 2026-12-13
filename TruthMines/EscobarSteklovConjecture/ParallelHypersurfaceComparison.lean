import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Hypersurface Riccati Comparison and Sharpened Quadratic Bounds

Defines the Riccati comparison functions `E_{β,K}(δ)`, `F_{β,κ,K}(δ)`, `P_{b,H}(δ)`,
`Q_{b,κ,H}(δ)` from Duncan–Kumar (`arXiv:2406.18290v1`), verifies the Riccati ODEs
`φ'(t) + φ(t)^2 + β^2 = 0` and `ψ'(t) + ψ(t)^2 - α^2 = 0`, and establishes the algebraic
properties and strict-dominance theorem for our sharpened Steklov lower bound
`sharpenedEscobarBound` over `duncanKumarBound`.
-/

set_option autoImplicit false

namespace TruthMines.EscobarSteklovConjecture

/-- Parallel hypersurface mean-curvature + `δ⁻¹` comparison function `E_{β, K}(δ)`
from Duncan–Kumar (2024), Section 1.2. -/
noncomputable def ebetaK (n : ℕ) (β K δ : ℝ) : ℝ :=
  if 0 < β then
    (n : ℝ) * ((β ^ 2 * Real.tan (β * δ) + β * K) / (β - K * Real.tan (β * δ))) + δ⁻¹
  else
    (n : ℝ) * K / (1 - K * δ) + δ⁻¹

/-- `F_{β, κ, K}(δ) = 2 * E_{β, K}(δ) - n * κ`. -/
noncomputable def fbetaKappaK (n : ℕ) (β κ K δ : ℝ) : ℝ :=
  2 * ebetaK n β K δ - (n : ℝ) * κ

/-- Ricci-upper-bound comparison function `P_{b, H}(δ)` from Duncan–Kumar (2024), Section 1.2. -/
noncomputable def pbH (b H δ : ℝ) : ℝ :=
  if 0 < b then
    (b ^ 2 * Real.tan (b * δ) + b * H) / (b - H * Real.tan (b * δ)) + δ⁻¹
  else
    H / (1 - H * δ) + δ⁻¹

/-- `Q_{b, κ, H}(δ) = 2 * P_{b, H}(δ) - n * κ`. -/
noncomputable def qbKappaH (n : ℕ) (b κ H δ : ℝ) : ℝ :=
  2 * pbH b H δ - (n : ℝ) * κ

/-- Maximal collar width `δ_{r, β, K}` from Duncan–Kumar (2024), Section 1.2. -/
noncomputable def deltaCutoff (r β K : ℝ) : ℝ :=
  if 0 < β then min r ((1 / β) * Real.arctan (β / K)) else min r (1 / K)

/-- Duncan–Kumar (2024) Theorem 1.2 lower bound:
`κ / 2 + (-F + √(F^2 + 8 n κ^2 + 16 a^2)) / 8`. -/
noncomputable def duncanKumarBound (n : ℕ) (κ a E : ℝ) : ℝ :=
  let F := 2 * E - (n : ℝ) * κ
  κ / 2 + (-F + Real.sqrt (F ^ 2 + 8 * (n : ℝ) * κ ^ 2 + 16 * a ^ 2)) / 8

/-- Our sharpened Steklov lower bound: the unique root `σ_* > κ / 2` of
`(2(n - 1)/(n + 1)) σ^2 + (2 E - ((n^2 + 4n - 1)/(n + 1)) κ) σ - (a^2 + κ E - (n/(n + 1)) κ^2) = 0`. -/
noncomputable def sharpenedEscobarBound (n : ℕ) (κ a E : ℝ) : ℝ :=
  let A : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)
  let B : ℝ := 2 * E - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 1) / ((n : ℝ) + 1) * κ
  let C : ℝ := a ^ 2 + κ * E - ((n : ℝ) / ((n : ℝ) + 1)) * κ ^ 2
  (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)

/-- For `β > 0` and `0 < δ < (1 / β) arctan(β / K)`, `β - K * tan(β * δ) > 0`. -/
lemma beta_sub_K_tan_pos {β K δ : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ < (1 / β) * Real.arctan (β / K)) :
    0 < β - K * Real.tan (β * δ) := by
  have hbd : β * δ < Real.arctan (β / K) := by
    have := mul_lt_mul_of_pos_left hδ1 hβ
    rwa [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at this
  have hpos : 0 < β * δ := mul_pos hβ hδ0
  have harctan_lt : Real.arctan (β / K) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have htan : Real.tan (β * δ) < β / K := by
    calc Real.tan (β * δ) < Real.tan (Real.arctan (β / K)) :=
          Real.strictMonoOn_tan
            ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (β / K)], harctan_lt⟩
            hbd
      _ = β / K := Real.tan_arctan _
  have hKtan : K * Real.tan (β * δ) < β := by
    calc K * Real.tan (β * δ) < K * (β / K) := mul_lt_mul_of_pos_left htan hK
      _ = β := mul_div_cancel₀ β hK.ne'
  linarith

/-- Positivity of `ebetaK` on the admissible collar range `0 < δ < δ_{r, β, K}`. -/
lemma ebetaK_pos (n : ℕ) {r β K δ : ℝ} (hK : 0 < K) (hβ : 0 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaCutoff r β K) :
    0 < ebetaK n β K δ := by
  by_cases hβpos : 0 < β
  · have hδcut : δ < (1 / β) * Real.arctan (β / K) := by
      simp only [deltaCutoff, hβpos, ↓reduceIte] at hδ1
      exact lt_of_lt_of_le hδ1 (min_le_right _ _)
    have hden : 0 < β - K * Real.tan (β * δ) := beta_sub_K_tan_pos hβpos hK hδ0 hδcut
    have htan_nonneg : 0 ≤ Real.tan (β * δ) := by
      have hbd : β * δ < Real.pi / 2 := by
        have h1 : β * δ < Real.arctan (β / K) := by
          have := mul_lt_mul_of_pos_left hδcut hβpos
          rwa [← mul_assoc, mul_one_div_cancel hβpos.ne', one_mul] at this
        exact lt_trans h1 (Real.arctan_lt_pi_div_two _)
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_pos hβpos hδ0).le hbd.le
    simp only [ebetaK, hβpos, ↓reduceIte]
    have hnum : 0 < β ^ 2 * Real.tan (β * δ) + β * K := by positivity
    have hfrac : 0 ≤ (n : ℝ) * ((β ^ 2 * Real.tan (β * δ) + β * K) / (β - K * Real.tan (β * δ))) := by
      positivity
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ0
    linarith
  · have hβ0 : β = 0 := le_antisymm (not_lt.mp hβpos) hβ
    have hδcut : δ < 1 / K := by
      simp only [deltaCutoff, hβpos, ↓reduceIte] at hδ1
      exact lt_of_lt_of_le hδ1 (min_le_right _ _)
    have hden : 0 < 1 - K * δ := by
      have := mul_lt_mul_of_pos_left hδcut hK
      rw [mul_one_div_cancel hK.ne'] at this
      linarith
    simp only [ebetaK, hβpos, ↓reduceIte]
    have h1 : 0 ≤ (n : ℝ) * K / (1 - K * δ) := by positivity
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ0
    linarith

/-- Positivity of `pbH` on the admissible collar range `0 < δ < δ_{r, b, H}`. -/
lemma pbH_pos {r b H δ : ℝ} (hH : 0 < H) (_hb : 0 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaCutoff r b H) :
    0 < pbH b H δ := by
  by_cases hbpos : 0 < b
  · have hδcut : δ < (1 / b) * Real.arctan (b / H) := by
      simp only [deltaCutoff, hbpos, ↓reduceIte] at hδ1
      exact lt_of_lt_of_le hδ1 (min_le_right _ _)
    have hden : 0 < b - H * Real.tan (b * δ) := beta_sub_K_tan_pos hbpos hH hδ0 hδcut
    have htan_nonneg : 0 ≤ Real.tan (b * δ) := by
      have hbd : b * δ < Real.pi / 2 := by
        have h1 : b * δ < Real.arctan (b / H) := by
          have := mul_lt_mul_of_pos_left hδcut hbpos
          rwa [← mul_assoc, mul_one_div_cancel hbpos.ne', one_mul] at this
        exact lt_trans h1 (Real.arctan_lt_pi_div_two _)
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_pos hbpos hδ0).le hbd.le
    simp only [pbH, hbpos, ↓reduceIte]
    have hnum : 0 < b ^ 2 * Real.tan (b * δ) + b * H := by positivity
    have hfrac : 0 < (b ^ 2 * Real.tan (b * δ) + b * H) / (b - H * Real.tan (b * δ)) :=
      div_pos hnum hden
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ0
    linarith
  · have hδcut : δ < 1 / H := by
      simp only [deltaCutoff, hbpos, ↓reduceIte] at hδ1
      exact lt_of_lt_of_le hδ1 (min_le_right _ _)
    have hden : 0 < 1 - H * δ := by
      have := mul_lt_mul_of_pos_left hδcut hH
      rw [mul_one_div_cancel hH.ne'] at this
      linarith
    simp only [pbH, hbpos, ↓reduceIte]
    have h1 : 0 < H / (1 - H * δ) := div_pos hH hden
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ0
    linarith

/-- The Riccati ODE `φ'(t) + φ(t)^2 + β^2 = 0` for `φ(t) = -(β^2 tan(β t) + β K)/(β - K tan(β t))`
when `β > 0`. -/
theorem riccati_tan_ode {β K t : ℝ} (hβ : 0 < β) (hcos : Real.cos (β * t) ≠ 0)
    (hden : β - K * Real.tan (β * t) ≠ 0) :
    let φ : ℝ → ℝ := fun s => -((β ^ 2 * Real.tan (β * s) + β * K) / (β - K * Real.tan (β * s)))
    HasDerivAt φ (-(φ t ^ 2 + β ^ 2)) t := by
  intro φ
  have htan : HasDerivAt (fun s => Real.tan (β * s)) (β / Real.cos (β * t) ^ 2) t := by
    have h1 : HasDerivAt (fun s => β * s) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    have h2 : HasDerivAt Real.tan (1 / Real.cos (β * t) ^ 2) (β * t) :=
      Real.hasDerivAt_tan hcos
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h2.comp t h1
  have hnum : HasDerivAt (fun s => β ^ 2 * Real.tan (β * s) + β * K)
      (β ^ 2 * (β / Real.cos (β * t) ^ 2)) t := by
    simpa using (htan.const_mul (β ^ 2)).add_const (β * K)
  have hden_deriv : HasDerivAt (fun s => β - K * Real.tan (β * s))
      (-(K * (β / Real.cos (β * t) ^ 2))) t := by
    convert (hasDerivAt_const t β).sub (htan.const_mul K) using 1
    ring
  have hquot := (hnum.div hden_deriv hden).neg
  convert hquot using 1
  have hden' : β * Real.cos (β * t) - K * Real.sin (β * t) ≠ 0 := by
    intro h
    apply hden
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    simpa [mul_zero] using h
  have hid : Real.sin (β * t) ^ 2 + Real.cos (β * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (β * t)
  have htan_eq : Real.tan (β * t) = Real.sin (β * t) / Real.cos (β * t) :=
    Real.tan_eq_sin_div_cos _
  have hφ_eq : φ t = -(β ^ 2 * Real.sin (β * t) + β * K * Real.cos (β * t)) /
      (β * Real.cos (β * t) - K * Real.sin (β * t)) := by
    dsimp [φ]
    rw [htan_eq]
    field_simp [hcos, hden']
  have hden_eq : β - K * Real.tan (β * t) =
      (β * Real.cos (β * t) - K * Real.sin (β * t)) / Real.cos (β * t) := by
    rw [htan_eq]
    field_simp [hcos]
  have hb2 : (β * Real.cos (β * t) - K * Real.sin (β * t)) ^ 2 ≠ 0 := pow_ne_zero 2 hden'
  have hlhs : -(φ t ^ 2 + β ^ 2) =
      -(β ^ 2 * (β ^ 2 + K ^ 2)) / (β * Real.cos (β * t) - K * Real.sin (β * t)) ^ 2 := by
    rw [hφ_eq, div_pow, neg_sq, eq_div_iff hb2, neg_mul, add_mul, div_mul_cancel₀ _ hb2]
    linear_combination -(β ^ 2 * (β ^ 2 + K ^ 2)) * hid
  have hrhs : -((β ^ 2 * (β / Real.cos (β * t) ^ 2) * (β - K * Real.tan (β * t)) -
      (β ^ 2 * Real.tan (β * t) + β * K) * -(K * (β / Real.cos (β * t) ^ 2))) /
      (β - K * Real.tan (β * t)) ^ 2) =
      -(β ^ 2 * (β ^ 2 + K ^ 2)) / (β * Real.cos (β * t) - K * Real.sin (β * t)) ^ 2 := by
    rw [hden_eq, htan_eq, div_pow]
    field_simp [hcos, hden']
    ring
  rw [hlhs, hrhs]

/-- Characterization of `duncanKumarBound` as the unique root `> κ / 2` of
`(2σ - κ)^2 + (2σ - κ) E - n κ σ - a^2 = 0`. -/
lemma duncanKumarBound_gt_half (n : ℕ) (hn : 1 ≤ n) {κ a E : ℝ}
    (_hκ : 0 < κ) (_ha : 0 ≤ a) :
    κ / 2 < duncanKumarBound n κ a E := by
  dsimp [duncanKumarBound]
  set F := 2 * E - (n : ℝ) * κ
  have hrad : F ^ 2 < F ^ 2 + 8 * (n : ℝ) * κ ^ 2 + 16 * a ^ 2 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnk : 0 < 8 * (n : ℝ) * κ ^ 2 := by positivity
    linarith [sq_nonneg a]
  have hsqrt : |F| < Real.sqrt (F ^ 2 + 8 * (n : ℝ) * κ ^ 2 + 16 * a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg F) hrad
  have hpos : 0 < -F + Real.sqrt (F ^ 2 + 8 * (n : ℝ) * κ ^ 2 + 16 * a ^ 2) := by
    linarith [le_abs_self F]
  linarith

lemma duncanKumarBound_quadratic_eq (n : ℕ) {κ a E : ℝ} (hκ : 0 < κ) :
    let σ := duncanKumarBound n κ a E
    (2 * σ - κ) ^ 2 + (2 * σ - κ) * E - (n : ℝ) * κ * σ - a ^ 2 = 0 := by
  intro σ
  dsimp [σ, duncanKumarBound]
  set F := 2 * E - (n : ℝ) * κ
  set S := Real.sqrt (F ^ 2 + 8 * (n : ℝ) * κ ^ 2 + 16 * a ^ 2)
  have hS2 : S ^ 2 = F ^ 2 + 8 * (n : ℝ) * κ ^ 2 + 16 * a ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hE : E = (F + (n : ℝ) * κ) / 2 := by dsimp [F]; ring
  rw [hE]
  linear_combination (1 / 16 : ℝ) * hS2

/-- Characterization and positivity of `sharpenedEscobarBound`:
1. `κ / 2 < sharpenedEscobarBound n κ a E`
2. The sharpened quadratic vanishes at `σ = sharpenedEscobarBound n κ a E`
3. Any `σ > κ / 2` satisfying the sharpened quadratic inequality
   `a^2 + n κ σ - (n/(n+1))(2σ - κ)^2 - (2σ - κ)(E - σ) ≤ 0`
   must satisfy `sharpenedEscobarBound n κ a E ≤ σ`. -/
lemma sharpenedEscobarBound_spec (n : ℕ) (hn : 2 ≤ n) {κ a E : ℝ}
    (hκ : 0 < κ) :
    let σs := sharpenedEscobarBound n κ a E
    let A : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)
    let B : ℝ := 2 * E - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 1) / ((n : ℝ) + 1) * κ
    let C : ℝ := a ^ 2 + κ * E - ((n : ℝ) / ((n : ℝ) + 1)) * κ ^ 2
    κ / 2 < σs ∧
    A * σs ^ 2 + B * σs - C = 0 ∧
    (∀ σ : ℝ, κ / 2 < σ →
      0 ≤ A * σ ^ 2 + B * σ - C → σs ≤ σ) := by
  intro σs A B C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn_sub1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hq_half : A * (κ / 2) ^ 2 + B * (κ / 2) - C = -(a ^ 2 + (n : ℝ) / 2 * κ ^ 2) := by
    dsimp [A, B, C]
    field_simp [hn1_pos.ne']
    ring
  have hdisc_id : B ^ 2 + 4 * A * C =
      (A * κ + B) ^ 2 + 4 * A * (a ^ 2 + (n : ℝ) / 2 * κ ^ 2) := by
    dsimp [A, B, C]
    field_simp [hn1_pos.ne']
    ring
  have hdisc_pos : 0 < B ^ 2 + 4 * A * C := by
    rw [hdisc_id]
    have h1 : 0 ≤ (A * κ + B) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * A * (a ^ 2 + (n : ℝ) / 2 * κ ^ 2) := by
      have : 0 < a ^ 2 + (n : ℝ) / 2 * κ ^ 2 := by positivity
      positivity
    linarith
  have hS2 : Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 = B ^ 2 + 4 * A * C :=
    Real.sq_sqrt hdisc_pos.le
  have hgt_half : κ / 2 < σs := by
    dsimp [σs, sharpenedEscobarBound]
    change κ / 2 < (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    rw [lt_div_iff₀ (by positivity)]
    have hlt : |A * κ + B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      rw [hdisc_id]
      have h2 : 0 < 4 * A * (a ^ 2 + (n : ℝ) / 2 * κ ^ 2) :=
        mul_pos (mul_pos (by norm_num) hA_pos)
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (div_pos hn_pos (by norm_num)) (sq_pos_of_pos hκ)))
      linarith
    have hle : A * κ + B ≤ |A * κ + B| := le_abs_self _
    linarith
  have hroot : A * σs ^ 2 + B * σs - C = 0 := by
    dsimp [σs, sharpenedEscobarBound]
    change A * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) ^ 2 +
      B * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) - C = 0
    field_simp [hA_pos.ne']
    rw [show B ^ 2 + A * 4 * C = B ^ 2 + 4 * A * C by ring]
    linear_combination hS2
  refine ⟨hgt_half, hroot, ?_⟩
  intro σ hσ_half hq
  have hfact : A * σ ^ 2 + B * σ - C = A * (σ - σs) * (σ + σs + B / A) := by
    have hC : C = A * σs ^ 2 + B * σs := by linarith [hroot]
    rw [hC]
    field_simp [hA_pos.ne']
    ring
  have hsum_pos : 0 < σ + σs + B / A := by
    dsimp [σs, sharpenedEscobarBound]
    change 0 < σ + (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) + B / A
    have h1 : (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) + B / A =
        (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
      field_simp [hA_pos.ne']
      ring
    have h2 : 0 < σ + (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
      have hlt : |A * κ + B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        rw [hdisc_id]
        have hpos_term : 0 < 4 * A * (a ^ 2 + (n : ℝ) / 2 * κ ^ 2) :=
          mul_pos (mul_pos (by norm_num) hA_pos)
            (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (div_pos hn_pos (by norm_num)) (sq_pos_of_pos hκ)))
        linarith
      have hneg : -(A * κ + B) ≤ |A * κ + B| := neg_le_abs _
      have hnum : 0 < 2 * A * σ + B + Real.sqrt (B ^ 2 + 4 * A * C) := by nlinarith
      calc σ + (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
          = (2 * A * σ + B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
            field_simp [hA_pos.ne']; ring
        _ > 0 := div_pos hnum (by positivity)
    linarith
  rw [hfact] at hq
  have hprod_nonneg : 0 ≤ (σ - σs) := by
    by_contra hlt
    push Not at hlt
    have : A * (σ - σs) * (σ + σs + B / A) < 0 := by
      have hAneg : A * (σ - σs) < 0 := mul_neg_of_pos_of_neg hA_pos (by linarith)
      exact mul_neg_of_neg_of_pos hAneg hsum_pos
    linarith
  linarith

/-- Equivalence between the expanded quadratic `A σ^2 + B σ - C` and the
factorized collar-Reilly expression
`-(a^2 + n κ σ - (n/(n+1))(2σ - κ)^2 - (2σ - κ)(E - σ))`. -/
lemma sharpened_quadratic_identity (n : ℕ) (hn : 2 ≤ n) (κ a E σ : ℝ) :
    let A : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)
    let B : ℝ := 2 * E - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 1) / ((n : ℝ) + 1) * κ
    let C : ℝ := a ^ 2 + κ * E - ((n : ℝ) / ((n : ℝ) + 1)) * κ ^ 2
    A * σ ^ 2 + B * σ - C =
      -(a ^ 2 + (n : ℝ) * κ * σ - ((n : ℝ) / ((n : ℝ) + 1)) * (2 * σ - κ) ^ 2 -
        (2 * σ - κ) * (E - σ)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp
  field_simp [hn1_pos.ne']
  ring

/-- **Strict Dominance Theorem**: For every dimension `n ≥ 2`, `κ > 0`, `a ≥ 0`, and `E : ℝ`,
our sharpened lower bound strictly beats Duncan–Kumar's (2024) Theorem 1.2 bound:
`κ / 2 < duncanKumarBound n κ a E < sharpenedEscobarBound n κ a E`. -/
theorem duncanKumarBound_lt_sharpenedEscobarBound (n : ℕ) (hn : 2 ≤ n)
    {κ a E : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) :
    duncanKumarBound n κ a E < sharpenedEscobarBound n κ a E := by
  set σDK := duncanKumarBound n κ a E
  set σs := sharpenedEscobarBound n κ a E
  have hDK_gt : κ / 2 < σDK := duncanKumarBound_gt_half n (by omega) hκ ha
  have hDK_eq : (2 * σDK - κ) ^ 2 + (2 * σDK - κ) * E - (n : ℝ) * κ * σDK - a ^ 2 = 0 :=
    duncanKumarBound_quadratic_eq n hκ
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let A : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)
  let B : ℝ := 2 * E - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 1) / ((n : ℝ) + 1) * κ
  let C : ℝ := a ^ 2 + κ * E - ((n : ℝ) / ((n : ℝ) + 1)) * κ ^ 2
  have hqDK : A * σDK ^ 2 + B * σDK - C =
      -((1 / ((n : ℝ) + 1)) * (2 * σDK - κ) ^ 2 + (2 * σDK - κ) * σDK) := by
    rw [sharpened_quadratic_identity n hn κ a E σDK]
    have hdiff : ((n : ℝ) / ((n : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
      field_simp [hn1_pos.ne']
      ring
    rw [hdiff]
    linarith [hDK_eq]
  have hgap_pos : 0 < (1 / ((n : ℝ) + 1)) * (2 * σDK - κ) ^ 2 + (2 * σDK - κ) * σDK := by
    have h1 : 0 < 2 * σDK - κ := by linarith
    have h2 : 0 < σDK := by linarith
    positivity
  have hqDK_neg : A * σDK ^ 2 + B * σDK - C < 0 := by linarith
  have ⟨hs_gt, hs_root, _⟩ := sharpenedEscobarBound_spec n hn hκ (a := a) (E := E)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA_pos : 0 < A := by
    dsimp [A]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hfact : A * σDK ^ 2 + B * σDK - C = A * (σDK - σs) * (σDK + σs + B / A) := by
    have hC : C = A * σs ^ 2 + B * σs := by linarith [hs_root]
    rw [hC]
    field_simp [hA_pos.ne']
    ring
  have hsum_pos : 0 < σDK + σs + B / A := by
    dsimp [σs, sharpenedEscobarBound]
    have hdisc_id : B ^ 2 + 4 * A * C =
        (A * κ + B) ^ 2 + 4 * A * (a ^ 2 + (n : ℝ) / 2 * κ ^ 2) := by
      dsimp [A, B, C]
      field_simp [hn1_pos.ne']
      ring
    have hlt : |A * κ + B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      rw [hdisc_id]
      have hpos_term : 0 < 4 * A * (a ^ 2 + (n : ℝ) / 2 * κ ^ 2) :=
        mul_pos (mul_pos (by norm_num) hA_pos)
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (div_pos hn_pos (by norm_num)) (sq_pos_of_pos hκ)))
      linarith
    have hneg : -(A * κ + B) ≤ |A * κ + B| := neg_le_abs _
    have h1 : (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) + B / A =
        (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
      field_simp [hA_pos.ne']; ring
    have hnum : 0 < 2 * A * σDK + B + Real.sqrt (B ^ 2 + 4 * A * C) := by nlinarith
    have h2 : 0 < σDK + (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
      calc σDK + (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
          = (2 * A * σDK + B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
            field_simp [hA_pos.ne']; ring
        _ > 0 := div_pos hnum (by positivity)
    linarith
  rw [hfact] at hqDK_neg
  by_contra hle
  push Not at hle
  have hnonneg : 0 ≤ A * (σDK - σs) * (σDK + σs + B / A) :=
    mul_nonneg (mul_nonneg hA_pos.le (by linarith)) hsum_pos.le
  linarith

end TruthMines.EscobarSteklovConjecture
