import TruthMines.Frontier
import TruthMines.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeAndSecondGap

/-!
# Named Questions and Frontier for Chern's Second Gap Conjecture

This module registers the settled second-pinching theorems proved in
`TruthMines.ChernMinimalHypersurfaceSecondGap` over both the weakened principal-frame 4-jet models
(`CompleteCSCMinimalHypersurfaceModel`, `CompactCSCMinimalHypersurfaceModel`, with `simons_laplacian`
derived from `ricci_comm`) and the general-orthonormal-frame 5-jet models
(`GaussCodazziCompleteModel`, `GaussCodazziCompactModel`, with **no** principal-frame assumption and
**no** pre-packaged Simons or Peng–Terng hypotheses), together with the remaining open full Chern
second gap conjecture (`S > n ⟹ 2 n ≤ S` for `n ≥ 4`), for `#frontier` and `#frontier_json`.

## Settled questions in this package

* `ChernSecondGapGt18Div11AllDim` & `ChernGaussCodazziSecondGapGt18Div11AllDim`:
  For every dimension `n ≥ 4`, `S > n` implies `S > (18 / 11) n ≈ 1.63636 n`, strictly surpassing
  our earlier `(13 / 8) n = 1.62500 n`, PR #274 (`(21 / 13) n ≈ 1.61538 n`), and Li–Xu–Xu–Zhao
  (`arXiv:2611.40480v1`, `S > (8 / 5) n = 1.60000 n`).
* `ChernSecondGapGt5Div3Le20` & `ChernGaussCodazziSecondGapGt5Div3Le20`:
  For `4 ≤ n ≤ 20`, `S > n` implies `S > (5 / 3) n ≈ 1.66667 n` (extending `n ≤ 14` up to `n ≤ 20`).
* `ChernSecondGapGt17Div10Le10` & `ChernGaussCodazziSecondGapGt17Div10Le10`:
  For `4 ≤ n ≤ 10`, `S > n` implies `S > (17 / 10) n = 1.70000 n` (extending `n ≤ 7` up to `n ≤ 10`).
* `ChernSecondGapGt12Div7Le8` & `ChernGaussCodazziSecondGapGt12Div7Le8`:
  For `4 ≤ n ≤ 8`, `S > n` implies `S > (12 / 7) n ≈ 1.71429 n` (extending `n ≤ 5` up to `n ≤ 8`).
* `ChernSecondGapGt40Div23Le7` & `ChernGaussCodazziSecondGapGt40Div23Le7`:
  For `4 ≤ n ≤ 7`, `S > n` implies `S > (40 / 23) n ≈ 1.73913 n`.
* `ChernSecondGapGt7Div4Le6` & `ChernGaussCodazziSecondGapGt7Div4Le6`:
  For `4 ≤ n ≤ 6`, `S > n` implies `S > (7 / 4) n = 1.75000 n` (extending `n = 4` up to `n ≤ 6`).
* `ChernSecondGapGt25Div14Le5` & `ChernGaussCodazziSecondGapGt25Div14Le5`:
  For `4 ≤ n ≤ 5`, `S > n` implies `S > (25 / 14) n ≈ 1.78571 n`.
* `ChernSecondGapGt50Div27Dim4` & `ChernGaussCodazziSecondGapGt50Div27Dim4`:
  For `n = 4`, `S > 4` implies `S > (50 / 27) * 4 = 200 / 27 ≈ 7.40741` (`1.85185… n`), surpassing
  our earlier `S > 7` (`1.75000 n`) and Cheng–Li–Wei (`arXiv:2610.05276v1`, Theorem 1.2,
  `S > (50000 / 29609) n ≈ 1.68868 n`).
* Preserves all settled baseline questions from earlier PRs (`13 / 8`, `5 / 3` to `n ≤ 14`,
  `17 / 10` to `n ≤ 7`, `7 / 4` at `n = 4`, `21 / 13`, `5 / 3` to `n ≤ 8`).

## Open frontier questions

* `ChernFullSecondGapConjecture`, `ChernCompactFullSecondGapConjecture`,
  `ChernGaussCodazziFullSecondGapConjecture`:
  Full Chern second gap conjecture `S > n ⟹ 2 n ≤ S` for `n ≥ 4` (`n = 3` was settled by
  Peng–Terng 1983).
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-! ## Settled harmonic-projection & 4D Cayley–Hamilton pinching records (`18 / 11` all `n ≥ 4`, `200 / 27` at `n = 4`) -/

/-- **All-Dimensions Harmonic Second Pinching Bound (`S > (18 / 11) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(18 / 11) n < S`. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "constant scalar curvature" "18/11 second pinching" "harmonic fourth-order tensor"]
def ChernSecondGapGt18Div11AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (18 / 11 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt18Div11AllDim_proved : ChernSecondGapGt18Div11AllDim :=
  fun _ _ hn M hnS => second_gap_gt_18_div_11 hn M hnS

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (18 / 11) n`, `n ≥ 4`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "5-jet" "18/11 second pinching" "Gauss Codazzi Ricci"]
def ChernGaussCodazziSecondGapGt18Div11AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (18 / 11 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt18Div11AllDim_proved :
    ChernGaussCodazziSecondGapGt18Div11AllDim :=
  fun _ _ hn M hnS => gauss_codazzi_second_gap_gt_18_div_11 hn M hnS

/-- **Medium-Dimension Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "5/3 second pinching" "n <= 20" "harmonic fourth-order projection"]
def ChernSecondGapGt5Div3Le20 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 20 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt5Div3Le20_proved : ChernSecondGapGt5Div3Le20 :=
  fun _ _ hn4 hn20 M hnS => second_gap_gt_5_div_3_of_le_20 hn4 hn20 M hnS

/-- **General-Frame Medium-Dimension Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 20`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "5/3 second pinching" "n <= 20"]
def ChernGaussCodazziSecondGapGt5Div3Le20 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 20 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt5Div3Le20_proved :
    ChernGaussCodazziSecondGapGt5Div3Le20 :=
  fun _ _ hn4 hn20 M hnS => gauss_codazzi_second_gap_gt_5_div_3_of_le_20 hn4 hn20 M hnS

/-- **Dimensions `4 ≤ n ≤ 10` Second Pinching Bound (`S > (17 / 10) n`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "17/10 second pinching" "n <= 10"]
def ChernSecondGapGt17Div10Le10 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 10 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt17Div10Le10_proved : ChernSecondGapGt17Div10Le10 :=
  fun _ _ hn4 hn10 M hnS => second_gap_gt_17_div_10_of_le_10 hn4 hn10 M hnS

/-- **General-Frame `4 ≤ n ≤ 10` Pinching Bound (`S > (17 / 10) n`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "17/10 second pinching" "n <= 10"]
def ChernGaussCodazziSecondGapGt17Div10Le10 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 10 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt17Div10Le10_proved :
    ChernGaussCodazziSecondGapGt17Div10Le10 :=
  fun _ _ hn4 hn10 M hnS => gauss_codazzi_second_gap_gt_17_div_10_of_le_10 hn4 hn10 M hnS

/-- **Dimensions `4 ≤ n ≤ 8` Second Pinching Bound (`S > (12 / 7) n`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "12/7 second pinching" "n <= 8"]
def ChernSecondGapGt12Div7Le8 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (12 / 7 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt12Div7Le8_proved : ChernSecondGapGt12Div7Le8 :=
  fun _ _ hn4 hn8 M hnS => second_gap_gt_12_div_7_of_le_8 hn4 hn8 M hnS

/-- **General-Frame `4 ≤ n ≤ 8` Pinching Bound (`S > (12 / 7) n`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "12/7 second pinching" "n <= 8"]
def ChernGaussCodazziSecondGapGt12Div7Le8 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (12 / 7 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt12Div7Le8_proved :
    ChernGaussCodazziSecondGapGt12Div7Le8 :=
  fun _ _ hn4 hn8 M hnS => gauss_codazzi_second_gap_gt_12_div_7_of_le_8 hn4 hn8 M hnS

/-- **Dimensions `4 ≤ n ≤ 7` Second Pinching Bound (`S > (40 / 23) n`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "40/23 second pinching" "n <= 7"]
def ChernSecondGapGt40Div23Le7 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (40 / 23 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt40Div23Le7_proved : ChernSecondGapGt40Div23Le7 :=
  fun _ _ hn4 hn7 M hnS => second_gap_gt_40_div_23_of_le_7 hn4 hn7 M hnS

/-- **General-Frame `4 ≤ n ≤ 7` Pinching Bound (`S > (40 / 23) n`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "40/23 second pinching" "n <= 7"]
def ChernGaussCodazziSecondGapGt40Div23Le7 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (40 / 23 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt40Div23Le7_proved :
    ChernGaussCodazziSecondGapGt40Div23Le7 :=
  fun _ _ hn4 hn7 M hnS => gauss_codazzi_second_gap_gt_40_div_23_of_le_7 hn4 hn7 M hnS

/-- **Dimensions `4 ≤ n ≤ 6` Second Pinching Bound (`S > (7 / 4) n`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "7/4 second pinching" "n <= 6"]
def ChernSecondGapGt7Div4Le6 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 6 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (7 / 4 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt7Div4Le6_proved : ChernSecondGapGt7Div4Le6 :=
  fun _ _ hn4 hn6 M hnS => second_gap_gt_7_div_4_of_le_6 hn4 hn6 M hnS

/-- **General-Frame `4 ≤ n ≤ 6` Pinching Bound (`S > (7 / 4) n`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "7/4 second pinching" "n <= 6"]
def ChernGaussCodazziSecondGapGt7Div4Le6 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 6 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (7 / 4 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt7Div4Le6_proved :
    ChernGaussCodazziSecondGapGt7Div4Le6 :=
  fun _ _ hn4 hn6 M hnS => gauss_codazzi_second_gap_gt_7_div_4_of_le_6 hn4 hn6 M hnS

/-- **Dimensions `4 ≤ n ≤ 5` Second Pinching Bound (`S > (25 / 14) n`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "25/14 second pinching" "5-dimensional minimal hypersurface"]
def ChernSecondGapGt25Div14Le5 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 5 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (25 / 14 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt25Div14Le5_proved : ChernSecondGapGt25Div14Le5 :=
  fun _ _ hn4 hn5 M hnS => second_gap_gt_25_div_14_of_le_5 hn4 hn5 M hnS

/-- **General-Frame `4 ≤ n ≤ 5` Pinching Bound (`S > (25 / 14) n`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "25/14 second pinching" "n <= 5"]
def ChernGaussCodazziSecondGapGt25Div14Le5 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 5 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (25 / 14 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt25Div14Le5_proved :
    ChernGaussCodazziSecondGapGt25Div14Le5 :=
  fun _ _ hn4 hn5 M hnS => gauss_codazzi_second_gap_gt_25_div_14_of_le_5 hn4 hn5 M hnS

/-- **Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**:
surpasses `S > 7` and Cheng–Li–Wei (`arXiv:2610.05276v1`, `S > (50000 / 29609) n`). -/
@[open_question, search_keys "Chern conjecture" "4-dimensional minimal hypersurface" "50/27 second pinching" "Cayley Hamilton Hankel"]
def ChernSecondGapGt50Div27Dim4 : Prop :=
  ∀ (S : ℝ), CompleteCSCMinimalHypersurfaceModel 4 S →
    ((4 : ℕ) : ℝ) < S → (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S

theorem chernSecondGapGt50Div27Dim4_proved : ChernSecondGapGt50Div27Dim4 :=
  fun _ M hnS => second_gap_gt_50_div_27_dim_4 M hnS

/-- **General-Frame Four-Dimensional Pinching Record (`S > (50 / 27) * 4 = 200 / 27` for `n = 4`)**. -/
@[open_question, search_keys "Chern conjecture" "4-dimensional general frame" "5-jet" "50/27 second pinching"]
def ChernGaussCodazziSecondGapGt50Div27Dim4 : Prop :=
  ∀ (S : ℝ), GaussCodazziCompleteModel 4 S →
    ((4 : ℕ) : ℝ) < S → (50 / 27 : ℝ) * ((4 : ℕ) : ℝ) < S

theorem chernGaussCodazziSecondGapGt50Div27Dim4_proved :
    ChernGaussCodazziSecondGapGt50Div27Dim4 :=
  fun _ M hnS => gauss_codazzi_second_gap_gt_50_div_27_dim_4 M hnS

/-! ## Settled pinching theorems from earlier milestones (preserved for record continuity) -/

/-- **All-Dimensions Improved Second Pinching Bound (`S > (13 / 8) n` for all `n ≥ 4`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "constant scalar curvature" "13/8 second pinching" "cubic deviation"]
def ChernSecondGapGt13Div8AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (13 / 8 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt13Div8AllDim_proved : ChernSecondGapGt13Div8AllDim :=
  fun _ _ hn M hnS => second_gap_gt_13_div_8 hn M hnS

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (13 / 8) n`, `n ≥ 4`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "5-jet" "Gauss Codazzi Ricci" "13/8 second pinching"]
def ChernGaussCodazziSecondGapGt13Div8AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (13 / 8 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt13Div8AllDim_proved :
    ChernGaussCodazziSecondGapGt13Div8AllDim :=
  fun _ _ hn M hnS => gauss_codazzi_second_gap_gt_13_div_8 hn M hnS

/-- **Medium-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "medium dimension" "5/3 second pinching" "trace-free symmetric 4-tensor"]
def ChernSecondGapGt5Div3Le14 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 14 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt5Div3Le14_proved : ChernSecondGapGt5Div3Le14 :=
  fun _ _ hn4 hn14 M hnS => second_gap_gt_5_div_3_of_le_14 hn4 hn14 M hnS

/-- **General-Frame Medium-Dimension Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 14`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "5/3 second pinching" "5-jet"]
def ChernGaussCodazziSecondGapGt5Div3Le14 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 14 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt5Div3Le14_proved :
    ChernGaussCodazziSecondGapGt5Div3Le14 :=
  fun _ _ hn4 hn14 M hnS => gauss_codazzi_second_gap_gt_5_div_3_of_le_14 hn4 hn14 M hnS

/-- **Low-Dimension Improved Second Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "17/10 second pinching" "low dimension"]
def ChernSecondGapGt17Div10Le7 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt17Div10Le7_proved : ChernSecondGapGt17Div10Le7 :=
  fun _ _ hn4 hn7 M hnS => second_gap_gt_17_div_10_of_le_7 hn4 hn7 M hnS

/-- **General-Frame Low-Dimension Pinching Bound (`S > (17 / 10) n` for `4 ≤ n ≤ 7`)**. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "17/10 second pinching" "low dimension"]
def ChernGaussCodazziSecondGapGt17Div10Le7 : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 7 → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → (17 / 10 : ℝ) * (n : ℝ) < S

theorem chernGaussCodazziSecondGapGt17Div10Le7_proved :
    ChernGaussCodazziSecondGapGt17Div10Le7 :=
  fun _ _ hn4 hn7 M hnS => gauss_codazzi_second_gap_gt_17_div_10_of_le_7 hn4 hn7 M hnS

/-- **Four-Dimensional Improved Second Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**. -/
@[open_question, search_keys "Chern conjecture" "4-dimensional minimal hypersurface" "7/4 second pinching" "S > 7"]
def ChernSecondGapGt7Div4Dim4 : Prop :=
  ∀ (S : ℝ), CompleteCSCMinimalHypersurfaceModel 4 S →
    ((4 : ℕ) : ℝ) < S → (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S

theorem chernSecondGapGt7Div4Dim4_proved : ChernSecondGapGt7Div4Dim4 :=
  fun _ M hnS => second_gap_gt_7_div_4_dim_4 M hnS

/-- **General-Frame Four-Dimensional Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**. -/
@[open_question, search_keys "Chern conjecture" "4-dimensional general frame" "5-jet" "7/4 second pinching"]
def ChernGaussCodazziSecondGapGt7Div4Dim4 : Prop :=
  ∀ (S : ℝ), GaussCodazziCompleteModel 4 S →
    ((4 : ℕ) : ℝ) < S → (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) < S

theorem chernGaussCodazziSecondGapGt7Div4Dim4_proved :
    ChernGaussCodazziSecondGapGt7Div4Dim4 :=
  fun _ M hnS => gauss_codazzi_second_gap_gt_7_div_4_dim_4 M hnS

/-- **All-Dimensions Improved Second Pinching Bound (`S > (21 / 13) n` for all `n ≥ 4`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "constant scalar curvature" "second pinching" "Omori Yau"]
def ChernSecondGapGt21Div13AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (21 / 13 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt21Div13AllDim_proved : ChernSecondGapGt21Div13AllDim :=
  fun _ _ hn M hnS => second_gap_gt_21_div_13 hn M hnS

/-- **Closed CSC Minimal Hypersurface All-Dimensions Pinching Bound (`S > (21 / 13) n`, `n ≥ 4`)**. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "constant scalar curvature" "second gap"]
def ChernCompactSecondGapGt21Div13AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (21 / 13 : ℝ) * (n : ℝ) < S

theorem chernCompactSecondGapGt21Div13AllDim_proved : ChernCompactSecondGapGt21Div13AllDim :=
  fun _ _ hn M hnS => compact_second_gap_gt_21_div_13 hn M hnS

/-- **Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "second pinching" "low dimension" "constant scalar curvature"]
def ChernSecondGapGt5Div3LowDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt5Div3LowDim_proved : ChernSecondGapGt5Div3LowDim :=
  fun _ _ hn4 hn8 M hnS => second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hnS

/-- **Closed Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "low dimension" "second pinching" "Simons identity"]
def ChernCompactSecondGapGt5Div3LowDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernCompactSecondGapGt5Div3LowDim_proved : ChernCompactSecondGapGt5Div3LowDim :=
  fun _ _ hn4 hn8 M hnS => compact_second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hnS

/-! ## Open frontier questions -/

/-- **Full Chern Second Gap Conjecture (Complete CSC Minimal Hypersurface Models, `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "second gap conjecture" "Peng Terng" "minimal hypersurface in sphere" "constant scalar curvature"]
def ChernFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

/-- **Full Chern Second Gap Conjecture (Closed CSC Minimal Hypersurface Models, `n ≥ 4`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "second pinching" "Simons identity" "isoparametric hypersurface"]
def ChernCompactFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

/-- **Full Chern Second Gap Conjecture on General-Orthonormal-Frame 5-Jet Models (`n ≥ 4`)**:
every complete general-frame CSC minimal hypersurface model `M : GaussCodazziCompleteModel n S`
of dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "general orthonormal frame" "5-jet" "second gap conjecture" "isoparametric hypersurface"]
def ChernGaussCodazziFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

end TruthMines.ChernMinimalHypersurfaceSecondGap
