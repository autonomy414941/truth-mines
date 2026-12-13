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

* `ChernSecondGapGt13Div8AllDim` & `ChernGaussCodazziSecondGapGt13Div8AllDim`:
  For every dimension `n ≥ 4`, `S > n` implies `S > (13 / 8) n = 1.62500 n`, strictly surpassing
  both PR #274 (`S > (21 / 13) n ≈ 1.61538 n`) and Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`,
  `S > (8 / 5) n = 1.60000 n`).
* `ChernSecondGapGt5Div3Le14` & `ChernGaussCodazziSecondGapGt5Div3Le14`:
  For `4 ≤ n ≤ 14`, `S > n` implies `S > (5 / 3) n ≈ 1.66667 n` (extending PR #274's `4 ≤ n ≤ 8` up
  to `n ≤ 14`).
* `ChernSecondGapGt17Div10Le7` & `ChernGaussCodazziSecondGapGt17Div10Le7`:
  For `4 ≤ n ≤ 7`, `S > n` implies `S > (17 / 10) n = 1.70000 n`.
* `ChernSecondGapGt7Div4Dim4` & `ChernGaussCodazziSecondGapGt7Div4Dim4`:
  For `n = 4`, `S > 4` implies `S > (7 / 4) * 4 = 7` (`1.75000 n`), surpassing Cheng–Li–Wei
  (`arXiv:2610.05276v1`, Theorem 1.2, `S > (50000 / 29609) n ≈ 1.68868 n`).
* Preserves all settled baseline questions from PR #274 (`ChernSecondGapGt21Div13AllDim`,
  `ChernCompactSecondGapGt21Div13AllDim`, `ChernSecondGapGt5Div3LowDim`,
  `ChernCompactSecondGapGt5Div3LowDim`).

## Open frontier questions

* `ChernFullSecondGapConjecture`, `ChernCompactFullSecondGapConjecture`,
  `ChernGaussCodazziFullSecondGapConjecture`:
  Full Chern second gap conjecture `S > n ⟹ 2 n ≤ S` for `n ≥ 4` (`n = 3` was settled by
  Peng–Terng 1983).
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-! ## Settled new pinching theorems (`S > (13 / 8) n`, `S > (5 / 3) n` to `n ≤ 14`, `S > (17 / 10) n` to `n ≤ 7`, `S > 7` at `n = 4`) -/

/-- **All-Dimensions Improved Second Pinching Bound (`S > (13 / 8) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(13 / 8) n < S`. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "constant scalar curvature" "13/8 second pinching" "cubic deviation"]
def ChernSecondGapGt13Div8AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (13 / 8 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt13Div8AllDim_proved : ChernSecondGapGt13Div8AllDim :=
  fun _ _ hn M hnS => second_gap_gt_13_div_8 hn M hnS

/-- **General-Orthonormal-Frame 5-Jet All-Dimensions Pinching Bound (`S > (13 / 8) n`, `n ≥ 4`)**:
every `GaussCodazziCompleteModel n S` (with **no** principal-frame assumption and **no**
pre-packaged Simons or Peng–Terng identities) of dimension `n ≥ 4` with `S > n` satisfies
`(13 / 8) n < S`. -/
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

/-- **Four-Dimensional Improved Second Pinching Bound (`S > (7 / 4) * 4 = 7` for `n = 4`)**:
surpasses the 4D bound `S > (50000 / 29609) n` of Cheng–Li–Wei (`arXiv:2610.05276v1`). -/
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

/-! ## Settled baseline pinching theorems from PR #274 (preserved for record continuity) -/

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
