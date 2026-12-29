module

public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.HarmonicFourthOrderAndCayleyHamilton
public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.GaussCodazziGeneralFrame5Jet
public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.LowAndMediumDimensionPinchingCertificates
public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.HighAndAsymptoticDimensionPinchingCertificates

/-!
# Harmonic-Projection & 4D Cayley–Hamilton Second Pinching Records (`S > (18 / 11) n`, `S > 200 / 27` at `n = 4`)

Combines the pure-kernel harmonic coupled `(s, x, ũ)` cascade soundness theorem
(`checkHarmonicCascade_sound` — powered by the harmonic trace-free fourth-order tensor
`tensorYPsi`, the closed 4D Cayley–Hamilton identities for `f₅`, `f₆`, and the Hankel
discriminant, and the sharp zero-sum cubic-deviation skewness bound `sq_sum_cube_le_of_sum_zero`)
with the machine-checked rational dimension-band certificates and the general-orthonormal-frame
5-jet spectral reduction (`GaussCodazziCompleteModel.toPrincipalCompleteModel`).

## Main Results

1. **Four-Dimensional Pinching Record (`n = 4`)**:
   - `second_gap_gt_50_div_27_dim_4`, `compact_second_gap_gt_50_div_27_dim_4`,
     `gauss_codazzi_second_gap_gt_50_div_27_dim_4`,
     `gauss_codazzi_compact_second_gap_gt_50_div_27_dim_4`:
     for `n = 4`, `S > 4` implies `S > (50 / 27) * 4 = 200 / 27 ≈ 7.40741` (`1.85185… n`),
     improving our earlier `S > (7 / 4) * 4 = 7` (`1.75000 n`) and surpassing Cheng–Li–Wei
     (`arXiv:2610.05276v1`, Theorem 1.2, `S > (50000 / 29609) n ≈ 1.68868 n`).
2. **Low- and Medium-Dimension Pinching Records (`4 ≤ n ≤ 20`)**:
   - `4 ≤ n ≤ 5`: `S > (25 / 14) n ≈ 1.78571 n` (`second_gap_gt_25_div_14_of_le_5`,
     `gauss_codazzi_second_gap_gt_25_div_14_of_le_5`, upgrading `(12 / 7) n ≈ 1.71429 n`);
   - `4 ≤ n ≤ 6`: `S > (7 / 4) n = 1.75000 n` (`second_gap_gt_7_div_4_of_le_6`,
     `gauss_codazzi_second_gap_gt_7_div_4_of_le_6`, extending `7 / 4` from `n = 4` up to `n ≤ 6`);
   - `4 ≤ n ≤ 7`: `S > (40 / 23) n ≈ 1.73913 n` (`second_gap_gt_40_div_23_of_le_7`,
     `gauss_codazzi_second_gap_gt_40_div_23_of_le_7`, upgrading `(17 / 10) n = 1.70000 n`);
   - `4 ≤ n ≤ 8`: `S > (12 / 7) n ≈ 1.71429 n` (`second_gap_gt_12_div_7_of_le_8`,
     `gauss_codazzi_second_gap_gt_12_div_7_of_le_8`, extending `12 / 7` from `n ≤ 5` up to `n ≤ 8`);
   - `4 ≤ n ≤ 10`: `S > (17 / 10) n = 1.70000 n` (`second_gap_gt_17_div_10_of_le_10`,
     `gauss_codazzi_second_gap_gt_17_div_10_of_le_10`, extending `17 / 10` from `n ≤ 7` up to `n ≤ 10`);
   - `4 ≤ n ≤ 20`: `S > (5 / 3) n ≈ 1.66667 n` (`second_gap_gt_5_div_3_of_le_20`,
     `gauss_codazzi_second_gap_gt_5_div_3_of_le_20`, extending `5 / 3` from `n ≤ 14` up to `n ≤ 20`).
3. **All-Dimensions Pinching Record (`n ≥ 4`)**:
   - `second_gap_gt_18_div_11`, `compact_second_gap_gt_18_div_11`,
     `gauss_codazzi_second_gap_gt_18_div_11`, `gauss_codazzi_compact_second_gap_gt_18_div_11`:
     for every dimension `n ≥ 4`, `S > n` implies `S > (18 / 11) n ≈ 1.63636 n`, strictly improving
     our earlier `(13 / 8) n = 1.62500 n` as well as Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`,
     `S > (8 / 5) n = 1.60000 n`), including on `GaussCodazziCompleteModel n S` with **no**
     principal-frame assumption and **no** pre-packaged Simons or Peng–Terng hypotheses.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-! ## Threshold-to-Pinching-Ratio Helpers (`25 / 14`, `40 / 23`, `18 / 11`) -/

theorem gt_25_div_14_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨11, 25⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (25 / 14 : ℝ) * (n : ℝ) < S := by
  have hr : (11 / 25 : ℝ) < (S - (n : ℝ)) / S := by simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_40_div_23_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨17, 40⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (40 / 23 : ℝ) * (n : ℝ) < S := by
  have hr : (17 / 40 : ℝ) < (S - (n : ℝ)) / S := by simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

theorem gt_18_div_11_of_t_gt {n : ℕ} {S : ℝ} (hS : 0 < S)
    (ht : (⟨7, 18⟩ : Frac).toReal < (S - (n : ℝ)) / S) :
    (18 / 11 : ℝ) * (n : ℝ) < S := by
  have hr : (7 / 18 : ℝ) < (S - (n : ℝ)) / S := by simpa [Frac.toReal] using ht
  rw [lt_div_iff₀ hS] at hr
  linarith

/-! ## Section 1: Principal-Frame 4-Jet Pinching Theorems (with `simons_laplacian` Derived) -/

/-- **Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**:
every complete 4-dimensional CSC minimal hypersurface model
`M : CompleteCSCMinimalHypersurfaceModel 4 S` with `S > 4` satisfies
`(50 / 27) * 4 < S` (equivalently `200 / 27 < S`, `S / 4 > 1.85185…`). -/
theorem second_gap_gt_50_div_27_dim_4 {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S := by
  have hS : 0 < S := by norm_num at hnS ⊢; linarith
  exact gt_50_div_27_of_t_gt hS
    (checkHarmonicCascade_sound M
      (harmonicBandValid_interval 4 4 5774 4 true (by decide) (by decide) (by decide) (by decide))
      hnS steps2350N4_valid)

/-- Closed 4-dimensional second pinching bound `S > (50 / 27) * 4 = 200 / 27`. -/
theorem compact_second_gap_gt_50_div_27_dim_4 {S : ℝ}
    (M : CompactCSCMinimalHypersurfaceModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  second_gap_gt_50_div_27_dim_4 M.toCompleteModel hnS

/-- **Dimensions `4 ≤ n ≤ 5` Second Pinching Bound (`S > (25 / 14) n ≈ 1.78571 n`)**. -/
theorem second_gap_gt_25_div_14_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (25 / 14 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  interval_cases n
  · have h4 := second_gap_gt_50_div_27_dim_4 M hnS
    norm_num at h4 ⊢; linarith
  · exact gt_25_div_14_of_t_gt hS
      (checkHarmonicCascade_sound M
        (harmonicBandValid_interval 5 5 6709 5 false (by decide) (by decide) (by decide) (by decide))
        hnS steps1125N5_valid)

/-- Closed `4 ≤ n ≤ 5` second pinching bound `S > (25 / 14) n`. -/
theorem compact_second_gap_gt_25_div_14_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (25 / 14 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_25_div_14_of_le_5 hn4 hn5 M.toCompleteModel hnS

/-- **Dimensions `4 ≤ n ≤ 6` Second Pinching Bound (`S > (7 / 4) n = 1.75000 n`)**:
extends the `7 / 4` pinching ratio from `n = 4` up to `4 ≤ n ≤ 6`. -/
theorem second_gap_gt_7_div_4_of_le_6 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (7 / 4 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h5 : n ≤ 5
  · have h := second_gap_gt_25_div_14_of_le_5 hn4 h5 M hnS
    linarith only [hn4_r, h]
  · have h6eq : n = 6 := by omega
    subst h6eq
    exact gt_7_div_4_of_t_gt hS
      (checkHarmonicCascade_sound M
        (harmonicBandValid_interval 6 6 7303 6 false (by decide) (by decide) (by decide) (by decide))
        hnS steps37HarmN6_valid)

/-- Closed `4 ≤ n ≤ 6` second pinching bound `S > (7 / 4) n`. -/
theorem compact_second_gap_gt_7_div_4_of_le_6 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (7 / 4 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_7_div_4_of_le_6 hn4 hn6 M.toCompleteModel hnS

/-- **Low-Dimension Second Pinching Bound (`S > (40 / 23) n ≈ 1.73913 n` for `4 ≤ n ≤ 7`)**. -/
theorem second_gap_gt_40_div_23_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (40 / 23 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h6 : n ≤ 6
  · have h := second_gap_gt_7_div_4_of_le_6 hn4 h6 M hnS
    linarith only [hn4_r, h]
  · have h7eq : n = 7 := by omega
    subst h7eq
    exact gt_40_div_23_of_t_gt hS
      (checkHarmonicCascade_sound M
        (harmonicBandValid_interval 7 7 7716 7 false (by decide) (by decide) (by decide) (by decide))
        hnS steps1740N7_valid)

/-- Closed `4 ≤ n ≤ 7` second pinching bound `S > (40 / 23) n`. -/
theorem compact_second_gap_gt_40_div_23_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (40 / 23 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_40_div_23_of_le_7 hn4 hn7 M.toCompleteModel hnS

/-- **Dimensions `4 ≤ n ≤ 8` Second Pinching Bound (`S > (12 / 7) n ≈ 1.71429 n`)**:
extends the `12 / 7` pinching ratio from `4 ≤ n ≤ 5` up to `4 ≤ n ≤ 8`. -/
theorem second_gap_gt_12_div_7_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h7 : n ≤ 7
  · have h := second_gap_gt_40_div_23_of_le_7 hn4 h7 M hnS
    linarith only [hn4_r, h]
  · have h8eq : n = 8 := by omega
    subst h8eq
    exact gt_12_div_7_of_t_gt hS
      (checkHarmonicCascade_sound M
        (harmonicBandValid_interval 8 8 8018 8 false (by decide) (by decide) (by decide) (by decide))
        hnS steps512N8_valid)

/-- Closed `4 ≤ n ≤ 8` second pinching bound `S > (12 / 7) n`. -/
theorem compact_second_gap_gt_12_div_7_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_12_div_7_of_le_8 hn4 hn8 M.toCompleteModel hnS

/-- **Dimensions `4 ≤ n ≤ 10` Second Pinching Bound (`S > (17 / 10) n = 1.70000 n`)**:
extends the `17 / 10` pinching ratio from `4 ≤ n ≤ 7` up to `4 ≤ n ≤ 10`. -/
theorem second_gap_gt_17_div_10_of_le_10 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn10 : n ≤ 10)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h8 : n ≤ 8
  · have h := second_gap_gt_12_div_7_of_le_8 hn4 h8 M hnS
    linarith only [hn4_r, h]
  · apply gt_17_div_10_of_t_gt hS
    interval_cases n
    · exact checkHarmonicCascade_sound M
        (harmonicBandValid_interval 9 9 8250 9 false (by decide) (by decide) (by decide) (by decide))
        hnS steps717N9_valid
    · exact checkHarmonicCascade_sound M
        (harmonicBandValid_interval 10 10 8433 10 false (by decide) (by decide) (by decide) (by decide))
        hnS steps717N10_valid

/-- Closed `4 ≤ n ≤ 10` second pinching bound `S > (17 / 10) n`. -/
theorem compact_second_gap_gt_17_div_10_of_le_10 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn10 : n ≤ 10)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_17_div_10_of_le_10 hn4 hn10 M.toCompleteModel hnS

/-- **Medium-Dimension Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**:
extends the `S > (5 / 3) n` bound from `4 ≤ n ≤ 14` up to `4 ≤ n ≤ 20`. -/
theorem second_gap_gt_5_div_3_of_le_20 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn20 : n ≤ 20)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h10 : n ≤ 10
  · have h := second_gap_gt_17_div_10_of_le_10 hn4 h10 M hnS
    linarith only [hn4_r, h]
  · apply gt_5_div_3_of_t_gt hS
    by_cases h13 : n ≤ 13
    · exact checkHarmonicCascade_sound M
        (harmonicBandValid_interval 11 13 8808 n false (by decide) (by omega) h13 (by decide))
        hnS steps25HarmN11To13_valid
    · by_cases h16 : n ≤ 16
      · exact checkHarmonicCascade_sound M
          (harmonicBandValid_interval 14 16 9037 n false (by decide) (by omega) h16 (by decide))
          hnS steps25HarmN14To16_valid
      · by_cases h18 : n ≤ 18
        · exact checkHarmonicCascade_sound M
            (harmonicBandValid_interval 17 18 9147 n false (by decide) (by omega) h18 (by decide))
            hnS steps25HarmN17To18_valid
        · exact checkHarmonicCascade_sound M
            (harmonicBandValid_interval 19 20 9234 n false (by decide) (by omega) hn20 (by decide))
            hnS steps25HarmN19To20_valid

/-- Closed `4 ≤ n ≤ 20` second pinching bound `S > (5 / 3) n`. -/
theorem compact_second_gap_gt_5_div_3_of_le_20 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn20 : n ≤ 20)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_20 hn4 hn20 M.toCompleteModel hnS

/-- **All-Dimensions Improved Second Pinching Bound (`S > (18 / 11) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(18 / 11) n < S`, strictly surpassing our earlier
`S > (13 / 8) n` as well as `S > (21 / 13) n` (PR #274) and `S > (8 / 5) n`
(Li–Xu–Xu–Zhao, `arXiv:2611.40480v1`). -/
theorem second_gap_gt_18_div_11 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (18 / 11 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h20 : n ≤ 20
  · have hmed := second_gap_gt_5_div_3_of_le_20 hn h20 M hnS
    linarith only [hn4_r, hmed]
  · apply gt_18_div_11_of_t_gt hS
    by_cases h28 : n ≤ 28
    · exact checkHarmonicCascade_sound M
        (harmonicBandValid_interval 21 28 9457 n false (by decide) (by omega) h28 (by decide))
        hnS steps718N21To28_valid
    · by_cases h50 : n ≤ 50
      · exact checkHarmonicCascade_sound M
          (harmonicBandValid_interval 29 50 9698 n false (by decide) (by omega) h50 (by decide))
          hnS steps718N29To50_valid
      · by_cases h80 : n ≤ 80
        · exact checkHarmonicCascade_sound M
            (harmonicBandValid_interval 51 80 9812 n false (by decide) (by omega) h80 (by decide))
            hnS steps718N51To80_valid
        · by_cases h140 : n ≤ 140
          · exact checkHarmonicCascade_sound M
              (harmonicBandValid_interval 81 140 9893 n false (by decide) (by omega) h140 (by decide))
              hnS steps718N81To140_valid
          · by_cases h300 : n ≤ 300
            · exact checkHarmonicCascade_sound M
                (harmonicBandValid_interval 141 300 9950 n false (by decide) (by omega) h300 (by decide))
                hnS steps718N141To300_valid
            · exact checkHarmonicCascade_sound M
                (harmonicBandValid_ray 301 n (by decide) (by omega))
                hnS steps718N301Inf_valid

/-- Closed all-dimensions (`n ≥ 4`) second pinching bound `S > (18 / 11) n`. -/
theorem compact_second_gap_gt_18_div_11 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (18 / 11 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_18_div_11 hn M.toCompleteModel hnS

/-- **First-and-Second-Gap Pinching Dichotomy (`S = 0 ∨ S = n ∨ (18 / 11) n < S`, all `n ≥ 4`)**. -/
theorem csc_minimal_hypersurface_pinching_dichotomy_18_div_11 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (18 / 11 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hn0
    · exact Or.inl h0
    · exact Or.inr (Or.inl hn0)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_18_div_11 hn M hle))

/-! ## Section 2: General-Orthonormal-Frame 5-Jet Pinching Theorems (Zero Principal-Frame or Simons/Peng–Terng Axioms) -/

/-- **General-Frame 4D Second Pinching Bound (`S > (50 / 27) * 4 = 200 / 27`)**:
holds on `GaussCodazziCompleteModel 4 S` with **no** principal-frame assumption and **no**
pre-packaged Simons or Peng–Terng identities. -/
theorem gauss_codazzi_second_gap_gt_50_div_27_dim_4 {S : ℝ}
    (M : GaussCodazziCompleteModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  second_gap_gt_50_div_27_dim_4 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_50_div_27_dim_4 {S : ℝ}
    (M : GaussCodazziCompactModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  compact_second_gap_gt_50_div_27_dim_4 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 5` Second Pinching Bound (`S > (25 / 14) n`)**. -/
theorem gauss_codazzi_second_gap_gt_25_div_14_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (25 / 14 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_25_div_14_of_le_5 hn4 hn5 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_25_div_14_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (25 / 14 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_25_div_14_of_le_5 hn4 hn5 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 6` Second Pinching Bound (`S > (7 / 4) n`)**. -/
theorem gauss_codazzi_second_gap_gt_7_div_4_of_le_6 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (7 / 4 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_7_div_4_of_le_6 hn4 hn6 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_7_div_4_of_le_6 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (7 / 4 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_7_div_4_of_le_6 hn4 hn6 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 7` Second Pinching Bound (`S > (40 / 23) n`)**. -/
theorem gauss_codazzi_second_gap_gt_40_div_23_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (40 / 23 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_40_div_23_of_le_7 hn4 hn7 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_40_div_23_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (40 / 23 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_40_div_23_of_le_7 hn4 hn7 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 8` Second Pinching Bound (`S > (12 / 7) n`)**. -/
theorem gauss_codazzi_second_gap_gt_12_div_7_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_12_div_7_of_le_8 hn4 hn8 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_12_div_7_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_12_div_7_of_le_8 hn4 hn8 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 10` Second Pinching Bound (`S > (17 / 10) n`)**. -/
theorem gauss_codazzi_second_gap_gt_17_div_10_of_le_10 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn10 : n ≤ 10)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_17_div_10_of_le_10 hn4 hn10 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_17_div_10_of_le_10 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn10 : n ≤ 10)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_17_div_10_of_le_10 hn4 hn10 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 20` Second Pinching Bound (`S > (5 / 3) n`)**. -/
theorem gauss_codazzi_second_gap_gt_5_div_3_of_le_20 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn20 : n ≤ 20)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_20 hn4 hn20 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_5_div_3_of_le_20 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn20 : n ≤ 20)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_5_div_3_of_le_20 hn4 hn20 M.toPrincipalCompactModel hnS

/-- **General-Frame All-Dimensions (`n ≥ 4`) Second Pinching Bound (`S > (18 / 11) n`)**:
holds on every `GaussCodazziCompleteModel n S` with **no** principal-frame assumption and **no**
Simons or Peng–Terng hypotheses. -/
theorem gauss_codazzi_second_gap_gt_18_div_11 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (18 / 11 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_18_div_11 hn M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_18_div_11 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (18 / 11 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_18_div_11 hn M.toPrincipalCompactModel hnS

/-- **General-Frame First-and-Second-Gap Pinching Dichotomy (`n ≥ 4`)**:
every `GaussCodazziCompleteModel n S` satisfies `S = 0 ∨ S = n ∨ (18 / 11) n < S`. -/
theorem gauss_codazzi_pinching_dichotomy_18_div_11 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : GaussCodazziCompleteModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (18 / 11 : ℝ) * (n : ℝ) < S :=
  csc_minimal_hypersurface_pinching_dichotomy_18_div_11 hn M.toPrincipalCompleteModel

/-! ## Section 3: Backward-Compatible Corollaries (`13 / 8`, `5 / 3` to `n ≤ 14`, `17 / 10` to `n ≤ 7`, `12 / 7` to `n ≤ 5`, `7 / 4` at `n = 4`, `21 / 13`) -/

theorem second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S := by
  have h := second_gap_gt_50_div_27_dim_4 M hnS
  norm_num at h ⊢; linarith

theorem compact_second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : CompactCSCMinimalHypersurfaceModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  second_gap_gt_7_div_4_dim_4 M.toCompleteModel hnS

theorem second_gap_gt_12_div_7_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_12_div_7_of_le_8 hn4 (by omega) M hnS

theorem compact_second_gap_gt_12_div_7_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_12_div_7_of_le_5 hn4 hn5 M.toCompleteModel hnS

theorem second_gap_gt_17_div_10_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_17_div_10_of_le_10 hn4 (by omega) M hnS

theorem compact_second_gap_gt_17_div_10_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_17_div_10_of_le_7 hn4 hn7 M.toCompleteModel hnS

theorem second_gap_gt_5_div_3_of_le_14 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_20 hn4 (by omega) M hnS

theorem compact_second_gap_gt_5_div_3_of_le_14 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_14 hn4 hn14 M.toCompleteModel hnS

theorem second_gap_gt_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (13 / 8 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h18_11 := second_gap_gt_18_div_11 hn M hnS
  linarith only [hn4_r, h18_11]

theorem compact_second_gap_gt_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (13 / 8 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_13_div_8 hn M.toCompleteModel hnS

theorem csc_minimal_hypersurface_pinching_dichotomy_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (13 / 8 : ℝ) * (n : ℝ) < S := by
  rcases csc_minimal_hypersurface_pinching_dichotomy_18_div_11 hn M with h0 | hn0 | hgt
  · exact Or.inl h0
  · exact Or.inr (Or.inl hn0)
  · have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Or.inr (Or.inr (by linarith only [hn4_r, hgt]))

theorem gauss_codazzi_second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : GaussCodazziCompleteModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  second_gap_gt_7_div_4_dim_4 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : GaussCodazziCompactModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  compact_second_gap_gt_7_div_4_dim_4 M.toPrincipalCompactModel hnS

theorem gauss_codazzi_second_gap_gt_12_div_7_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_12_div_7_of_le_5 hn4 hn5 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_12_div_7_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_12_div_7_of_le_5 hn4 hn5 M.toPrincipalCompactModel hnS

theorem gauss_codazzi_second_gap_gt_17_div_10_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_17_div_10_of_le_7 hn4 hn7 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_17_div_10_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_17_div_10_of_le_7 hn4 hn7 M.toPrincipalCompactModel hnS

theorem gauss_codazzi_second_gap_gt_5_div_3_of_le_14 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_14 hn4 hn14 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_5_div_3_of_le_14 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_5_div_3_of_le_14 hn4 hn14 M.toPrincipalCompactModel hnS

theorem gauss_codazzi_second_gap_gt_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : GaussCodazziCompleteModel n S) (hnS : (n : ℝ) < S) :
    (13 / 8 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_13_div_8 hn M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : GaussCodazziCompactModel n S) (hnS : (n : ℝ) < S) :
    (13 / 8 : ℝ) * (n : ℝ) < S :=
  compact_second_gap_gt_13_div_8 hn M.toPrincipalCompactModel hnS

theorem gauss_codazzi_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : GaussCodazziCompleteModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (13 / 8 : ℝ) * (n : ℝ) < S :=
  csc_minimal_hypersurface_pinching_dichotomy_13_div_8 hn M.toPrincipalCompleteModel

theorem second_gap_gt_5_div_3_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_20 hn4 (by omega) M hnS

theorem compact_second_gap_gt_5_div_3_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_8 hn4 hn8 M.toCompleteModel hnS

theorem second_gap_gt_21_div_13 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (21 / 13 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h18_11 := second_gap_gt_18_div_11 hn M hnS
  linarith only [hn4_r, h18_11]

theorem compact_second_gap_gt_21_div_13 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (21 / 13 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_21_div_13 hn M.toCompleteModel hnS

theorem csc_minimal_hypersurface_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (21 / 13 : ℝ) * (n : ℝ) < S := by
  rcases csc_minimal_hypersurface_pinching_dichotomy_18_div_11 hn M with h0 | hn0 | hgt
  · exact Or.inl h0
  · exact Or.inr (Or.inl hn0)
  · have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Or.inr (Or.inr (by linarith only [hn4_r, hgt]))

theorem csc_minimal_hypersurface_low_dim_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (5 / 3 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hn0
    · exact Or.inl h0
    · exact Or.inr (Or.inl hn0)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hle))

end TruthMines.ChernMinimalHypersurfaceSecondGap
