import TruthMines.EscobarSteklovConjecture.SteklovReillyCollarFramework

/-!
# Sharpened Escobar–Steklov Eigenvalue Lower Bounds

Establishes our main geometric-analytic improvements over Duncan–Kumar (`arXiv:2406.18290v1`):
1. `escobar_half_kappa_strict_lower_bound`: Escobar's (1997) `σ_1 > κ / 2` bound.
2. `sharpened_escobar_collar_bound`: General sharpened quadratic bound `sharpenedEscobarBound n κ a E ≤ σ`.
3. `sharpened_escobar_theorem_1_2`: Strictly improves Duncan–Kumar Theorem 1.2 for every `n ≥ 2`.
4. `sharpened_escobar_ricci_upper_bound`: Strictly improves Duncan–Kumar Theorem 1.9 (`E = n * P_{b,H}`).
5. `sharpened_escobar_relaxed_convexity_bound`: Improves Duncan–Kumar Theorems 1.6 and 3.5.
6. `steklov_negative_ricci_spectral_gap`: Formalizes Duncan–Kumar Proposition 3.8 spectral gap.
7. `sharpened_unit_3ball_surpasses_three_fifths`: Explicit numerical separation on `B^3`:
   `duncanKumarBound 2 1 0 (3 + 2 * √2) < 3 / 5 < 614 / 1000 < sharpenedEscobarBound 2 1 0 (3 + 2 * √2)`.
-/

set_option autoImplicit false

namespace TruthMines.EscobarSteklovConjecture

/-- **Escobar (1997) Theorem B**: On any compact connected `(n + 1)`-dimensional manifold
(`n ≥ 2`) with `Ric_g ≥ 0`, `κ_i ≥ κ > 0`, and `H_norm ≥ κ`, any non-constant Steklov
eigenfunction with `∫_M |∇f|^2 > 0` satisfies `κ / 2 < σ`. -/
theorem escobar_half_kappa_strict_lower_bound {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    (hRic : 0 ≤ H.ricGlobalLower)
    (hκ : 0 < H.principalCurvatureLower)
    (hGradPos : 0 < D.intGradSqM) :
    H.principalCurvatureLower / 2 < D.eigenval := by
  by_contra hle
  push Not at hle
  have hreilly := D.hReillyGlobal
  have h1 : 0 ≤ D.intHessSqM := D.hIntHessSqMNonneg
  have h2 : 0 ≤ H.ricGlobalLower * D.intGradSqM := mul_nonneg hRic D.hIntGradSqMNonneg
  have hmean_pos : 0 < H.meanCurvatureLower := lt_of_lt_of_le hκ H.hMeanCurvGePrincipal
  have h3 : 0 < (n : ℝ) * H.meanCurvatureLower * D.intBoundaryNormalDerivSq := by
    rw [D.hSteklovEnergy]
    have hn_pos : (0 : ℝ) < n := by have := H.hn; exact_mod_cast (by omega : 0 < n)
    have hσ_pos : 0 < D.eigenval := D.hEigenvalPos
    positivity
  have h4 : 0 ≤ (H.principalCurvatureLower - 2 * D.eigenval) * D.intBoundaryTangGradSq :=
    mul_nonneg (by linarith) D.hIntBoundaryTangGradSqPos.le
  linarith

/-- **General Sharpened Steklov Collar Bound**:
Under `Ric_g ≥ 0` on `M`, `Ric_g ≥ a^2` (`a ≥ 0`) on `M_r`, `κ_i ≥ κ > 0` on `Σ`, and
`H_norm ≥ κ` on `Σ`, if `0 < δ ≤ r` and `D.collarAdmissible δ E`, then
`sharpenedEscobarBound n κ a E ≤ D.eigenval` and `duncanKumarBound n κ a E < sharpenedEscobarBound n κ a E`. -/
theorem sharpened_escobar_collar_bound {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    {a E δ : ℝ} (ha : 0 ≤ a)
    (hRicG : 0 ≤ H.ricGlobalLower)
    (hRicC : H.ricCollarLower = a ^ 2)
    (hκ : 0 < H.principalCurvatureLower)
    (hGradM : 0 < D.intGradSqM)
    (hGradC : 0 < D.intGradSqCollar δ)
    (hδ0 : 0 < δ) (hδr : δ ≤ H.collarRadius)
    (hadm : D.collarAdmissible δ E) :
    duncanKumarBound n H.principalCurvatureLower a E <
      sharpenedEscobarBound n H.principalCurvatureLower a E ∧
    sharpenedEscobarBound n H.principalCurvatureLower a E ≤ D.eigenval := by
  set κ := H.principalCurvatureLower
  set σ := D.eigenval
  have hhalf : κ / 2 < σ := escobar_half_kappa_strict_lower_bound D hRicG hκ hGradM
  have hε : 0 < 2 * σ - κ := by linarith
  have hRicC_nonneg : 0 ≤ H.ricCollarLower := by rw [hRicC]; positivity
  have hMean_nonneg : 0 ≤ H.meanCurvatureLower := le_trans hκ.le H.hMeanCurvGePrincipal
  have hmaster := reilly_steklov_master_inequality D hRicG hRicC_nonneg hMean_nonneg hδ0 hδr
  have hcollar := sharpened_steklov_collar_lemma D hδ0 hδr hadm hε
  have hmean_ge : (n : ℝ) * κ * σ * D.intGradSqCollar δ ≤
      (n : ℝ) * H.meanCurvatureLower * σ * D.intGradSqCollar δ := by
    have hσ_nn : 0 ≤ σ := D.hEigenvalPos.le
    have hg_nn : 0 ≤ D.intGradSqCollar δ := D.hIntGradSqCollarNonneg δ hδ0
    have hcoeff : 0 ≤ (n : ℝ) * σ * D.intGradSqCollar δ := by positivity
    nlinarith [H.hMeanCurvGePrincipal]
  have hcomb :
      (a ^ 2 + (n : ℝ) * κ * σ - ((n : ℝ) / ((n : ℝ) + 1)) * (2 * σ - κ) ^ 2 -
        (2 * σ - κ) * (E - σ)) * D.intGradSqCollar δ ≤ 0 := by
    rw [hRicC] at hmaster
    linarith
  have hquad_le :
      a ^ 2 + (n : ℝ) * κ * σ - ((n : ℝ) / ((n : ℝ) + 1)) * (2 * σ - κ) ^ 2 -
        (2 * σ - κ) * (E - σ) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have : 0 < (a ^ 2 + (n : ℝ) * κ * σ - ((n : ℝ) / ((n : ℝ) + 1)) * (2 * σ - κ) ^ 2 -
        (2 * σ - κ) * (E - σ)) * D.intGradSqCollar δ := mul_pos hgt hGradC
    linarith
  have hspec := sharpenedEscobarBound_spec n H.hn hκ (a := a) (E := E)
  have hquad_ge :
      0 ≤ (2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)) * σ ^ 2 +
        (2 * E - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 1) / ((n : ℝ) + 1) * κ) * σ -
        (a ^ 2 + κ * E - ((n : ℝ) / ((n : ℝ) + 1)) * κ ^ 2) := by
    rw [sharpened_quadratic_identity n H.hn κ a E σ]
    linarith
  exact ⟨duncanKumarBound_lt_sharpenedEscobarBound n H.hn hκ ha, hspec.2.2 σ hhalf hquad_ge⟩

/-- **Sharpened Duncan–Kumar Theorem 1.2** (`E = ebetaK n β K δ`):
For any `n ≥ 2`, `0 < δ < min r (deltaCutoff r β K)` with `E = ebetaK n β K δ`,
our bound `sharpenedEscobarBound n κ a E` strictly improves `duncanKumarBound n κ a E`
and lower-bounds `D.eigenval`. -/
theorem sharpened_escobar_theorem_1_2 {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    {a β K δ : ℝ} (ha : 0 ≤ a)
    (hRicG : 0 ≤ H.ricGlobalLower)
    (hRicC : H.ricCollarLower = a ^ 2)
    (hκ : 0 < H.principalCurvatureLower)
    (hGradM : 0 < D.intGradSqM)
    (hGradC : 0 < D.intGradSqCollar δ)
    (hδ0 : 0 < δ) (hδr : δ ≤ H.collarRadius)
    (hadm : D.collarAdmissible δ (ebetaK n β K δ)) :
    duncanKumarBound n H.principalCurvatureLower a (ebetaK n β K δ) <
      sharpenedEscobarBound n H.principalCurvatureLower a (ebetaK n β K δ) ∧
    sharpenedEscobarBound n H.principalCurvatureLower a (ebetaK n β K δ) ≤ D.eigenval :=
  sharpened_escobar_collar_bound D ha hRicG hRicC hκ hGradM hGradC hδ0 hδr hadm

/-- **Sharpened Duncan–Kumar Theorem 1.9** (Ricci upper bound `E = n * pbH b H_max δ`):
Strictly improves Duncan–Kumar Theorem 1.9 for every `n ≥ 2`. -/
theorem sharpened_escobar_ricci_upper_bound {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    {a b Hmax δ : ℝ} (ha : 0 ≤ a)
    (hRicG : 0 ≤ H.ricGlobalLower)
    (hRicC : H.ricCollarLower = a ^ 2)
    (hκ : 0 < H.principalCurvatureLower)
    (hGradM : 0 < D.intGradSqM)
    (hGradC : 0 < D.intGradSqCollar δ)
    (hδ0 : 0 < δ) (hδr : δ ≤ H.collarRadius)
    (hadm : D.collarAdmissible δ ((n : ℝ) * pbH b Hmax δ)) :
    duncanKumarBound n H.principalCurvatureLower a ((n : ℝ) * pbH b Hmax δ) <
      sharpenedEscobarBound n H.principalCurvatureLower a ((n : ℝ) * pbH b Hmax δ) ∧
    sharpenedEscobarBound n H.principalCurvatureLower a ((n : ℝ) * pbH b Hmax δ) ≤ D.eigenval :=
  sharpened_escobar_collar_bound D ha hRicG hRicC hκ hGradM hGradC hδ0 hδr hadm

/-- **Sharpened Relaxed-Convexity Bound** (generalizing Duncan–Kumar Theorems 1.6 and 3.5):
When `Ric_g ≥ 0` in `M`, `Ric_g ≥ a^2` in `M_r`, `H_norm ≥ H_0 ≥ 0`, `κ_i ≥ κ_0` (possibly `≤ 0`),
and `2 σ > κ_0` (automatic whenever `κ_0 ≤ 0`), retaining both the traceless-Hessian factor
`n / (n + 1)` and normal-derivative energy gives the quadratic inequality
`a^2 + n H_0 σ - (n / (n + 1)) (2σ - κ_0)^2 - (2σ - κ_0)(E - σ) ≤ 0`. -/
theorem sharpened_escobar_relaxed_convexity_bound {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    {a E δ : ℝ}
    (hRicG : 0 ≤ H.ricGlobalLower)
    (hRicC : H.ricCollarLower = a ^ 2)
    (hMean : 0 ≤ H.meanCurvatureLower)
    (hGradC : 0 < D.intGradSqCollar δ)
    (hδ0 : 0 < δ) (hδr : δ ≤ H.collarRadius)
    (hadm : D.collarAdmissible δ E)
    (hσ_gt : H.principalCurvatureLower < 2 * D.eigenval) :
    a ^ 2 + (n : ℝ) * H.meanCurvatureLower * D.eigenval -
      ((n : ℝ) / ((n : ℝ) + 1)) * (2 * D.eigenval - H.principalCurvatureLower) ^ 2 -
      (2 * D.eigenval - H.principalCurvatureLower) * (E - D.eigenval) ≤ 0 := by
  set σ := D.eigenval
  set ε := 2 * σ - H.principalCurvatureLower
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hRicC_nonneg : 0 ≤ H.ricCollarLower := by rw [hRicC]; positivity
  have hmaster := reilly_steklov_master_inequality D hRicG hRicC_nonneg hMean hδ0 hδr
  have hcollar := sharpened_steklov_collar_lemma D hδ0 hδr hadm hε
  have hcomb :
      (a ^ 2 + (n : ℝ) * H.meanCurvatureLower * σ -
        ((n : ℝ) / ((n : ℝ) + 1)) * ε ^ 2 - ε * (E - σ)) * D.intGradSqCollar δ ≤ 0 := by
    rw [hRicC] at hmaster
    dsimp [ε] at hcollar ⊢
    linarith
  by_contra hgt
  push Not at hgt
  have hpos := mul_pos hgt hGradC
  linarith

/-- **Duncan–Kumar Proposition 3.8 (Negative Ricci Spectral Gap)**:
If `Ric_g ≥ -a^2` globally on `M` (`a ≥ 0`), `κ_i ≥ κ > 0`, and `H_norm ≥ κ` on `Σ`,
then `D.eigenval` cannot lie in the open-closed interval `(a^2 / (n κ), κ / 2]`. -/
theorem steklov_negative_ricci_spectral_gap {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    {a : ℝ}
    (hRicG : H.ricGlobalLower = -(a ^ 2))
    (hκ : 0 < H.principalCurvatureLower)
    (hGradM : 0 < D.intGradSqM) :
    ¬ (a ^ 2 / ((n : ℝ) * H.principalCurvatureLower) < D.eigenval ∧
       D.eigenval ≤ H.principalCurvatureLower / 2) := by
  rintro ⟨hlow, hhigh⟩
  have hn_pos : (0 : ℝ) < n := by have := H.hn; exact_mod_cast (by omega : 0 < n)
  have hnk_pos : 0 < (n : ℝ) * H.principalCurvatureLower := mul_pos hn_pos hκ
  have h1 : a ^ 2 < (n : ℝ) * H.principalCurvatureLower * D.eigenval := by
    have := mul_lt_mul_of_pos_left hlow hnk_pos
    rwa [mul_div_cancel₀ _ hnk_pos.ne'] at this
  have hreilly := D.hReillyGlobal
  rw [hRicG, D.hSteklovEnergy] at hreilly
  have hmean_ge : (n : ℝ) * H.principalCurvatureLower * (D.eigenval * D.intGradSqM) ≤
      (n : ℝ) * H.meanCurvatureLower * (D.eigenval * D.intGradSqM) := by
    have hcoeff : 0 ≤ (n : ℝ) * (D.eigenval * D.intGradSqM) := by
      have : 0 ≤ D.eigenval := D.hEigenvalPos.le
      have : 0 ≤ D.intGradSqM := D.hIntGradSqMNonneg
      positivity
    nlinarith [H.hMeanCurvGePrincipal]
  have hhess : 0 ≤ D.intHessSqM := D.hIntHessSqMNonneg
  have htang : 0 ≤ (H.principalCurvatureLower - 2 * D.eigenval) * D.intBoundaryTangGradSq :=
    mul_nonneg (by linarith) D.hIntBoundaryTangGradSqPos.le
  have hgrad_term : 0 < ((n : ℝ) * H.principalCurvatureLower * D.eigenval - a ^ 2) * D.intGradSqM :=
    mul_pos (by linarith) hGradM
  linarith

/-- **Explicit Unit 3-Ball (`B^3`, `n = 2`) Numerical Separation**:
At `n = 2`, `κ = 1`, `a = 0`, `β = 0`, `K = 1`, `δ = √2 - 1` (Duncan–Kumar Remark 3.3, where
`E = 3 + 2√2`), Duncan–Kumar's bound is strictly below `3 / 5 = 0.600` (`≈ 0.5995`),
whereas our sharpened bound strictly exceeds `614 / 1000 = 0.614` (`≈ 0.6145 > 3 / 5`). -/
theorem sharpened_unit_3ball_surpasses_three_fifths :
    duncanKumarBound 2 1 0 (3 + 2 * Real.sqrt 2) < 3 / 5 ∧
    (614 / 1000 : ℝ) < sharpenedEscobarBound 2 1 0 (3 + 2 * Real.sqrt 2) := by
  set s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lo : (1414 / 1000 : ℝ) < s := by
    nlinarith
  have hs_hi : s < (1415 / 1000 : ℝ) := by
    nlinarith
  constructor
  · dsimp [duncanKumarBound]
    set F : ℝ := 2 * (3 + 2 * s) - (2 : ℝ) * 1
    set R : ℝ := Real.sqrt (F ^ 2 + 8 * (2 : ℝ) * 1 ^ 2 + 16 * 0 ^ 2)
    have hR2 : R ^ 2 = F ^ 2 + 16 := by
      dsimp [R, F]
      linarith [Real.sq_sqrt (by positivity : 0 ≤ F ^ 2 + 8 * (2 : ℝ) * 1 ^ 2 + 16 * 0 ^ 2)]
    have hR_pos : 0 ≤ R := Real.sqrt_nonneg _
    -- Need 1 / 2 + (-F + R) / 8 < 3 / 5, i.e., R < F + 4 / 5.
    have hF_pos : 0 < F := by dsimp [F]; linarith
    have hR_lt : R < F + 4 / 5 := by
      have hsq : R ^ 2 < (F + 4 / 5) ^ 2 := by
        rw [hR2]
        -- 16 < (8/5) F + 16/25 ↔ 384/25 < (8/5)(4 + 4 s) ↔ 24/5 < 4 + 4 s ↔ 1/5 < s
        dsimp [F]
        linarith
      nlinarith
    linarith
  · have hspec := sharpenedEscobarBound_spec 2 (le_refl 2) (κ := 1) (a := 0) (E := 3 + 2 * s)
      (by norm_num)
    set σs := sharpenedEscobarBound 2 1 0 (3 + 2 * s)
    set A : ℝ := 2 * ((2 : ℝ) - 1) / ((2 : ℝ) + 1)
    set B : ℝ := 2 * (3 + 2 * s) - ((2 : ℝ) ^ 2 + 4 * (2 : ℝ) - 1) / ((2 : ℝ) + 1) * 1
    set C : ℝ := 0 ^ 2 + 1 * (3 + 2 * s) - ((2 : ℝ) / ((2 : ℝ) + 1)) * 1 ^ 2
    have hA : A = 2 / 3 := by dsimp [A]; norm_num
    have hB : B = 7 / 3 + 4 * s := by dsimp [B]; ring
    have hC : C = 7 / 3 + 2 * s := by dsimp [C]; ring
    have hq_at_614 : A * (614 / 1000 : ℝ) ^ 2 + B * (614 / 1000 : ℝ) - C < 0 := by
      rw [hA, hB, hC]
      -- (2/3)*(0.614)^2 + (7/3 + 4 s)*(0.614) - (7/3 + 2 s)
      -- = 0.456 * s - 0.64940266... < 0 since s < 1.415 -> 0.456 * 1.415 = 0.64524 < 0.649402
      linarith
    have hroot : A * σs ^ 2 + B * σs - C = 0 := by
      simpa [A, B, C] using hspec.2.1
    have hhalf := hspec.1
    by_contra hle
    push Not at hle
    -- If σs ≤ 614/1000, then since 1/2 < σs ≤ 614/1000 and A > 0, B > 0,
    -- A * σ^2 + B * σ - C is strictly increasing on [1/2, ∞), contradiction.
    have hB_pos : 0 < B := by rw [hB]; linarith
    have hmono : A * σs ^ 2 + B * σs - C ≤ A * (614 / 1000 : ℝ) ^ 2 + B * (614 / 1000 : ℝ) - C := by
      have hA_pos : 0 < A := by rw [hA]; norm_num
      have hsq : σs ^ 2 ≤ (614 / 1000 : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact absurd (hroot ▸ hmono) (not_le_of_gt hq_at_614)

end TruthMines.EscobarSteklovConjecture
