import TruthMines.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeEngine
import TruthMines.ChernMinimalHypersurfaceSecondGap.GaussCodazziGeneralFrame5Jet
import TruthMines.ChernMinimalHypersurfaceSecondGap.LowAndMediumDimensionPinchingCertificates
import TruthMines.ChernMinimalHypersurfaceSecondGap.HighAndAsymptoticDimensionPinchingCertificates

/-!
# Improved Second Pinching Theorems (`S > (13 / 8) n`, `S > 7` at `n = 4`) and General-Frame 5-Jet Geometrization

Combines the pure-kernel coupled `(s, x, ũ)` cascade soundness theorem (`checkCascade_sound` —
powered by the trace-free fourth-order tensor `symTensorZ0` and the sharp zero-sum cubic-deviation
skewness bound `sq_sum_cube_le_of_sum_zero`) with the machine-checked rational dimension-band
certificates and the general-orthonormal-frame 5-jet spectral reduction
(`GaussCodazziCompleteModel.toPrincipalCompleteModel`).

## Main Results

1. **Four-Dimensional Pinching Record (`n = 4`)**:
   - `second_gap_gt_7_div_4_dim_4`, `compact_second_gap_gt_7_div_4_dim_4`,
     `gauss_codazzi_second_gap_gt_7_div_4_dim_4`, `gauss_codazzi_compact_second_gap_gt_7_div_4_dim_4`:
     for `n = 4`, `S > 4` implies `S > (7 / 4) * 4 = 7` (`1.75000 n`), surpassing the
     four-dimensional bound `S > (50000 / 29609) n ≈ 1.68868 n` of Cheng–Li–Wei
     (`arXiv:2610.05276v1`, Theorem 1.2).
2. **Low- and Medium-Dimension Pinching Records (`4 ≤ n ≤ 14`)**:
   - `4 ≤ n ≤ 5`: `S > (12 / 7) n ≈ 1.71429 n` (`second_gap_gt_12_div_7_of_le_5`,
     `gauss_codazzi_second_gap_gt_12_div_7_of_le_5`);
   - `4 ≤ n ≤ 7`: `S > (17 / 10) n = 1.70000 n` (`second_gap_gt_17_div_10_of_le_7`,
     `gauss_codazzi_second_gap_gt_17_div_10_of_le_7`);
   - `4 ≤ n ≤ 14`: `S > (5 / 3) n ≈ 1.66667 n` (`second_gap_gt_5_div_3_of_le_14`,
     `gauss_codazzi_second_gap_gt_5_div_3_of_le_14`), extending the `4 ≤ n ≤ 8` range of PR #274 up
     to `n ≤ 14`.
3. **All-Dimensions Pinching Record (`n ≥ 4`)**:
   - `second_gap_gt_13_div_8`, `compact_second_gap_gt_13_div_8`,
     `gauss_codazzi_second_gap_gt_13_div_8`, `gauss_codazzi_compact_second_gap_gt_13_div_8`:
     for every dimension `n ≥ 4`, `S > n` implies `S > (13 / 8) n = 1.62500 n`, strictly improving
     both PR #274 (`S > (21 / 13) n ≈ 1.61538 n`) and Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`,
     `S > (8 / 5) n = 1.60000 n`), including on `GaussCodazziCompleteModel n S` with **no**
     principal-frame assumption and **no** pre-packaged Simons or Peng–Terng hypotheses.
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-! ## Section 1: Principal-Frame 4-Jet Pinching Theorems (with `simons_laplacian` Derived) -/

/-- **Four-Dimensional Improved Second Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**:
every complete 4-dimensional CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel 4 S`
with `S > 4` satisfies `(7 / 4) * 4 < S` (equivalently `7 < S`). -/
theorem second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : CompleteCSCMinimalHypersurfaceModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S := by
  have hS : 0 < S := by norm_num at hnS ⊢; linarith
  exact gt_7_div_4_of_t_gt hS
    (checkCascade_sound M (bandValid_interval 4 4 5774 4 (by decide) (by decide) (by decide) (by decide))
      hnS steps37N4_valid)

/-- Closed 4-dimensional second pinching bound `S > (7 / 4) * 4 = 7`. -/
theorem compact_second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : CompactCSCMinimalHypersurfaceModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  second_gap_gt_7_div_4_dim_4 M.toCompleteModel hnS

/-- **Dimensions `4 ≤ n ≤ 5` Second Pinching Bound (`S > (12 / 7) n`)**. -/
theorem second_gap_gt_12_div_7_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  interval_cases n
  · have h4 := second_gap_gt_7_div_4_dim_4 M hnS
    norm_num at h4 ⊢; linarith
  · exact gt_12_div_7_of_t_gt hS
      (checkCascade_sound M (bandValid_interval 5 5 6709 5 (by decide) (by decide) (by decide) (by decide))
        hnS steps512N5_valid)

/-- Closed `4 ≤ n ≤ 5` second pinching bound `S > (12 / 7) n`. -/
theorem compact_second_gap_gt_12_div_7_of_le_5 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (12 / 7 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_12_div_7_of_le_5 hn4 hn5 M.toCompleteModel hnS

/-- **Low-Dimension Second Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
theorem second_gap_gt_17_div_10_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h5 : n ≤ 5
  · have h := second_gap_gt_12_div_7_of_le_5 hn4 h5 M hnS
    linarith only [hn4_r, h]
  · apply gt_17_div_10_of_t_gt hS
    interval_cases n
    · exact checkCascade_sound M (bandValid_interval 6 6 7303 6 (by decide) (by decide) (by decide) (by decide))
        hnS steps717N6_valid
    · exact checkCascade_sound M (bandValid_interval 7 7 7716 7 (by decide) (by decide) (by decide) (by decide))
        hnS steps717N7_valid

/-- Closed `4 ≤ n ≤ 7` second pinching bound `S > (17 / 10) n`. -/
theorem compact_second_gap_gt_17_div_10_of_le_7 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (17 / 10 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_17_div_10_of_le_7 hn4 hn7 M.toCompleteModel hnS

/-- **Medium-Dimension Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**:
extends the `S > (5 / 3) n` bound from `4 ≤ n ≤ 8` up to `4 ≤ n ≤ 14`. -/
theorem second_gap_gt_5_div_3_of_le_14 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h7 : n ≤ 7
  · have h := second_gap_gt_17_div_10_of_le_7 hn4 h7 M hnS
    linarith only [hn4_r, h]
  · apply gt_5_div_3_of_t_gt hS
    by_cases h9 : n ≤ 9
    · exact checkCascade_sound M (bandValid_interval 8 9 8250 n (by decide) (by omega) h9 (by decide))
        hnS steps25N8To9_valid
    · by_cases h11 : n ≤ 11
      · exact checkCascade_sound M (bandValid_interval 10 11 8582 n (by decide) (by omega) h11 (by decide))
          hnS steps25N10To11_valid
      · by_cases h13 : n ≤ 13
        · exact checkCascade_sound M (bandValid_interval 12 13 8808 n (by decide) (by omega) h13 (by decide))
            hnS steps25N12To13_valid
        · have h14eq : n = 14 := by omega
          subst h14eq
          exact checkCascade_sound M
            (bandValid_interval 14 14 8895 14 (by decide) (by decide) (by decide) (by decide))
            hnS steps25N14_valid

/-- Closed `4 ≤ n ≤ 14` second pinching bound `S > (5 / 3) n`. -/
theorem compact_second_gap_gt_5_div_3_of_le_14 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_14 hn4 hn14 M.toCompleteModel hnS

/-- **All-Dimensions Improved Second Pinching Bound (`S > (13 / 8) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(13 / 8) n < S`, strictly surpassing both
`S > (21 / 13) n` (PR #274) and `S > (8 / 5) n` (Li–Xu–Xu–Zhao, `arXiv:2611.40480v1`). -/
theorem second_gap_gt_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (13 / 8 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h14 : n ≤ 14
  · have hmed := second_gap_gt_5_div_3_of_le_14 hn h14 M hnS
    linarith only [hn4_r, hmed]
  · apply gt_13_div_8_of_t_gt hS
    by_cases h22 : n ≤ 22
    · exact checkCascade_sound M (bandValid_interval 15 22 9305 n (by decide) (by omega) h22 (by decide))
        hnS steps513N15To22_valid
    · by_cases h36 : n ≤ 36
      · exact checkCascade_sound M (bandValid_interval 23 36 9579 n (by decide) (by omega) h36 (by decide))
          hnS steps513N23To36_valid
      · by_cases h65 : n ≤ 65
        · exact checkCascade_sound M (bandValid_interval 37 65 9768 n (by decide) (by omega) h65 (by decide))
            hnS steps513N37To65_valid
        · by_cases h130 : n ≤ 130
          · exact checkCascade_sound M (bandValid_interval 66 130 9885 n (by decide) (by omega) h130 (by decide))
              hnS steps513N66To130_valid
          · by_cases h300 : n ≤ 300
            · exact checkCascade_sound M
                (bandValid_interval 131 300 9950 n (by decide) (by omega) h300 (by decide))
                hnS steps513N131To300_valid
            · exact checkCascade_sound M
                (bandValid_ray 301 n (by decide) (by omega))
                hnS steps513N301Inf_valid

/-- Closed all-dimensions (`n ≥ 4`) second pinching bound `S > (13 / 8) n`. -/
theorem compact_second_gap_gt_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (13 / 8 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_13_div_8 hn M.toCompleteModel hnS

/-- **First-and-Second-Gap Pinching Dichotomy (`S = 0 ∨ S = n ∨ (13 / 8) n < S`, all `n ≥ 4`)**. -/
theorem csc_minimal_hypersurface_pinching_dichotomy_13_div_8 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (13 / 8 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hn0
    · exact Or.inl h0
    · exact Or.inr (Or.inl hn0)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_13_div_8 hn M hle))

/-! ## Section 2: General-Orthonormal-Frame 5-Jet Pinching Theorems (Zero Principal-Frame or Simons/Peng–Terng Axioms) -/

/-- **General-Frame 4D Second Pinching Bound (`S > (7 / 4) * 4 = 7`)**:
holds on `GaussCodazziCompleteModel 4 S` with **no** principal-frame assumption and **no**
pre-packaged Simons or Peng–Terng identities. -/
theorem gauss_codazzi_second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : GaussCodazziCompleteModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  second_gap_gt_7_div_4_dim_4 M.toPrincipalCompleteModel hnS

theorem gauss_codazzi_compact_second_gap_gt_7_div_4_dim_4 {S : ℝ}
    (M : GaussCodazziCompactModel 4 S) (hnS : ((4 : ℕ) : ℝ) < S) :
    (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S :=
  compact_second_gap_gt_7_div_4_dim_4 M.toPrincipalCompactModel hnS

/-- **General-Frame `4 ≤ n ≤ 5` Second Pinching Bound (`S > (12 / 7) n`)**. -/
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

/-- **General-Frame `4 ≤ n ≤ 7` Second Pinching Bound (`S > (17 / 10) n`)**. -/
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

/-- **General-Frame `4 ≤ n ≤ 14` Second Pinching Bound (`S > (5 / 3) n`)**. -/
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

/-- **General-Frame All-Dimensions (`n ≥ 4`) Second Pinching Bound (`S > (13 / 8) n`)**:
holds on every `GaussCodazziCompleteModel n S` with **no** principal-frame assumption and **no**
Simons or Peng–Terng hypotheses. -/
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

/-- **General-Frame First-and-Second-Gap Pinching Dichotomy (`n ≥ 4`)**:
every `GaussCodazziCompleteModel n S` satisfies `S = 0 ∨ S = n ∨ (13 / 8) n < S`. -/
theorem gauss_codazzi_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : GaussCodazziCompleteModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (13 / 8 : ℝ) * (n : ℝ) < S :=
  csc_minimal_hypersurface_pinching_dichotomy_13_div_8 hn M.toPrincipalCompleteModel

/-! ## Section 3: Backward-Compatible Corollaries (`S > (21 / 13) n`, `4 ≤ n ≤ 8`) -/

theorem second_gap_gt_5_div_3_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_14 hn4 (by omega) M hnS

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
  have h13_8 := second_gap_gt_13_div_8 hn M hnS
  linarith only [hn4_r, h13_8]

theorem compact_second_gap_gt_21_div_13 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (21 / 13 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_21_div_13 hn M.toCompleteModel hnS

theorem csc_minimal_hypersurface_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (21 / 13 : ℝ) * (n : ℝ) < S := by
  rcases csc_minimal_hypersurface_pinching_dichotomy_13_div_8 hn M with h0 | hn0 | hgt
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
