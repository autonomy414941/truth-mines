import TruthMines.Frontier
import TruthMines.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeAndSecondGap

/-!
# Named Questions and Frontier for Chern's Second Gap Conjecture

This module registers the settled pinching theorems, algebraic-analytic structural bounds, and
single-potential level-curve conservation obstruction proved in
`TruthMines.ChernMinimalHypersurfaceSecondGap`, together with the remaining open full Chern second
gap conjecture (`S > n ⟹ S ≥ 2n` for `n ≥ 4`), for `#frontier` and `#frontier_json`.

## Settled questions in this package

* `ChernSecondGapGt25Div16AllDim` (settled by `chernSecondGapGt25Div16AllDim_proved`):
  For every dimension `n ≥ 4` and every complete minimal hypersurface model
  `M : CompleteCSCMinimalHypersurfaceModel n S` in `𝕊^{n+1}(1)` with constant scalar curvature and
  `S > n`, one has `S > (25 / 16) n = 1.5625 n` (improving the Oct 2026 bound `S > (3 / 2) n` of
  Cheng–Li–Wei–Yin, `arXiv:2610.05276v2`).
* `ChernCompactSecondGapGt25Div16AllDim` (settled by `chernCompactSecondGapGt25Div16AllDim_proved`):
  Closed-hypersurface specialization `S > (25 / 16) n` for all `n ≥ 4` on
  `CompactCSCMinimalHypersurfaceModel n S`.
* `ChernSecondGapGt8Div5LowDim` (settled by `chernSecondGapGt8Div5LowDim_proved`):
  Low-dimension improvement `S > (8 / 5) n = 1.6000 n` for `4 ≤ n ≤ 8` on every
  `CompleteCSCMinimalHypersurfaceModel n S` with `S > n`.
* `SharpenedGeneralMuQuarticProjection` (settled by `sharpenedGeneralMuQuarticProjection_proved`):
  Unconditional singularity-free general-`μ` orthogonal projection inequality with unrelaxed
  dimension weight `α_n = (n - 2) / (n - 3)` for all `n ≥ 4`, `S > 0`, and `μ ∈ ℝ`.
* `ChernLevelCurveConservationObstruction` (settled by `chernLevelCurveConservationObstruction_proved`):
  Along any differentiable implicit level curve `w ↦ (ξ(w), w)` of a single smooth bivariate
  auxiliary potential `Φ(ξ, w)` (`Φ_ξ(w) ≠ 0`, `Φ_w(w) = -c w μ_eff(w) Φ_ξ(w)`), the effective
  Hessian-Laplacian multiplier satisfies `ν_eff(w) = d/dw [w μ_eff(w)]`, obstructing global
  negativity of `ν_eff` whenever `w > 0` and `μ_eff(w) > 0`.

## Open frontier questions

* `ChernFullSecondGapConjecture`:
  Full Chern second gap conjecture `S > n ⟹ 2 n ≤ S` for complete CSC minimal hypersurfaces in
  `𝕊^{n+1}(1)` in all dimensions `n ≥ 4` (`n = 3` was settled by Peng–Terng 1983).
* `ChernCompactFullSecondGapConjecture`:
  Full Chern second gap conjecture `S > n ⟹ 2 n ≤ S` for closed CSC minimal hypersurfaces in
  `𝕊^{n+1}(1)` in all dimensions `n ≥ 4`.
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-! ## Settled pinching theorems and structural obstructions -/

/-- **All-Dimensions Improved Second Pinching Bound (`S > (25 / 16) n` for all `n ≥ 4`)**:
every complete minimal hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` of dimension
`n ≥ 4` in `𝕊^{n+1}(1)` with constant scalar curvature and `S > n` satisfies
`(25 / 16) n < S`. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "constant scalar curvature" "second pinching" "Omori Yau"]
def ChernSecondGapGt25Div16AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (25 / 16 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt25Div16AllDim_proved : ChernSecondGapGt25Div16AllDim :=
  fun _ _ hn M hnS => second_gap_gt_25_div_16 hn M hnS

/-- **Closed CSC Minimal Hypersurface All-Dimensions Pinching Bound (`S > (25 / 16) n`, `n ≥ 4`)**:
every closed minimal hypersurface `M : CompactCSCMinimalHypersurfaceModel n S` of dimension `n ≥ 4`
with constant scalar curvature and `S > n` satisfies `(25 / 16) n < S`. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "constant scalar curvature" "second gap"]
def ChernCompactSecondGapGt25Div16AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (25 / 16 : ℝ) * (n : ℝ) < S

theorem chernCompactSecondGapGt25Div16AllDim_proved : ChernCompactSecondGapGt25Div16AllDim :=
  fun _ _ hn M hnS => compact_second_gap_gt_25_div_16 hn M hnS

/-- **Low-Dimension Improved Second Pinching Bound (`S > (8 / 5) n` for `4 ≤ n ≤ 8`)**:
every complete minimal hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` of dimension
`4 ≤ n ≤ 8` in `𝕊^{n+1}(1)` with constant scalar curvature and `S > n` satisfies
`(8 / 5) n < S`. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "second pinching" "low dimension" "constant scalar curvature"]
def ChernSecondGapGt8Div5LowDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (8 / 5 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt8Div5LowDim_proved : ChernSecondGapGt8Div5LowDim :=
  fun _ _ hn4 hn8 M hnS => second_gap_gt_8_div_5_of_le_8 hn4 hn8 M hnS

/-- **Sharpened General-`μ` Orthogonal Projection Inequality (`α_n = (n - 2) / (n - 3)`)**:
for every `CSCMinimalHypersurfaceJet n S` with `n ≥ 4` and `S > 0` and every `μ ∈ ℝ`, the
orthogonal projection `phiStarMuSq μ` satisfies the singularity-free quadratic bound with unrelaxed
dimension factor `α_n = (n - 2) / (n - 3)`. -/
@[open_question, search_keys "Chern conjecture" "Jacobi projection" "principal curvatures" "minimal hypersurface"]
def SharpenedGeneralMuQuarticProjection : Prop :=
  ∀ (n : ℕ) (S : ℝ) (J : CSCMinimalHypersurfaceJet n S),
    4 ≤ n → 0 < S → ∀ μ : ℝ,
      let αn : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 3)
      2 * αn * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 * J.phiStarMuSq μ ≤
        ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) *
          (αn * (J.fDev / S ^ 2) + (2 - αn) * J.phiStarMuSq μ)

theorem sharpenedGeneralMuQuarticProjection_proved : SharpenedGeneralMuQuarticProjection :=
  fun _ _ J hn hS μ => J.sharpened_general_mu_projection_bound hn hS μ

/-- **Level-Curve Conservation Obstruction for Single Bivariate Auxiliary Potentials**:
along any differentiable implicit level curve `w ↦ (ξ(w), w)` of a single smooth bivariate
potential `Φ(ξ, w)` with `Φ_ξ(w) ≠ 0`, `Φ_ξ(w) ξ'(w) + Φ_w(w) = 0`, and
`Φ_w(w) = -c w μ_eff(w) Φ_ξ(w)`, one has `ξ'(w) = c w μ_eff(w)` and
`d/dw [w μ_eff(w)] = μ_eff(w) + w μ_eff'(w)`. -/
@[open_question, search_keys "Chern conjecture" "auxiliary potential" "level curve conservation" "Bochner Simons"]
def ChernLevelCurveConservationObstruction : Prop :=
  ∀ (ξ μEff Φξ Φw : ℝ → ℝ) (c w ξ' μEff' : ℝ),
    HasDerivAt ξ ξ' w →
    HasDerivAt μEff μEff' w →
    Φξ w * ξ' + Φw w = 0 →
    Φw w = -c * w * μEff w * Φξ w →
    Φξ w ≠ 0 →
    ξ' = c * w * μEff w ∧
      HasDerivAt (fun u => u * μEff u) (μEff w + w * μEff') w

theorem chernLevelCurveConservationObstruction_proved : ChernLevelCurveConservationObstruction :=
  fun ξ μEff Φξ Φw c w ξ' μEff' hξ hμ hTan hGrad hΦξ =>
    level_curve_conservation_identity ξ μEff Φξ Φw c w ξ' μEff' hξ hμ hTan hGrad hΦξ

/-! ## Open frontier questions -/

/-- **Full Chern Second Gap Conjecture (Complete CSC Minimal Hypersurfaces, `n ≥ 4`)**:
every complete minimal hypersurface `M : CompleteCSCMinimalHypersurfaceModel n S` of dimension
`n ≥ 4` in `𝕊^{n+1}(1)` with constant scalar curvature and `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "second gap conjecture" "Peng Terng" "minimal hypersurface in sphere" "constant scalar curvature"]
def ChernFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

/-- **Full Chern Second Gap Conjecture (Closed CSC Minimal Hypersurfaces, `n ≥ 4`)**:
every closed minimal hypersurface `M : CompactCSCMinimalHypersurfaceModel n S` of dimension
`n ≥ 4` in `𝕊^{n+1}(1)` with constant scalar curvature and `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "second pinching" "Simons identity" "isoparametric hypersurface"]
def ChernCompactFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

end TruthMines.ChernMinimalHypersurfaceSecondGap
