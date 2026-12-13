-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.HalfStability

@[expose] public section

/-!
# Low-Correlation Analytical Constants, Low-Influence Cap Polynomial, and Bulk Feasible Domain

Definitions of the degree-5 Hermite-type low-influence cap polynomial `Kpoly` (`NH = 4042912500`),
hypercontractive moment majorants `E2`, `E3`, `Pk`, bulk lower-bound function `Gbulk`, and feasible
domain `Dbulk` for the `|ρ| ≤ 1/4` regime (`arXiv:2612.11578` Section 7).
-/

namespace TruthMines.Core.BooleanAnalysis.LowCorrelation

open TruthMines.Core.BooleanAnalysis

/-- `N_H = 4042912500`. -/
def NH : ℚ := 4042912500

/-- The coefficients `e₀, …, e₆` of Section 7.4. -/
def ecoef : Fin 7 → ℚ :=
  ![3487476486, -214438410, 1507452800, 1459014320, -4285317120, -2928765440, 5060755456]

/-- `K_β(t) = e₀ + e₁ t + e₂ t² + β t (e₃ + e₄ t) + (e₅ + e₆ β) t³`. -/
def Kpoly (β t : ℝ) : ℝ :=
  ecoef 0 + ecoef 1 * t + ecoef 2 * t ^ 2 + β * t * (ecoef 3 + ecoef 4 * t) + (ecoef 5 + ecoef 6 * β) * t ^ 3

/-- `E₂(a, W) = 3W² - 2a⁴`. -/
def E2 (a W : ℝ) : ℝ := 3 * W ^ 2 - 2 * a ^ 4

/-- `E₃(a, W) = 15W³ - 30Wa⁴ + 16a⁶`. -/
def E3 (a W : ℝ) : ℝ := 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6

/-- The double factorials `(4k-3)!!` for `k = 2, 3`: `5!! = 15`, `9!! = 945`. -/
def dfac (k : ℕ) : ℝ := if k = 2 then 15 else 945

/-- `P_k = E_k + 2kρ²√((4k-3)!! W^{2k-1}(1-W)) + Σ_{j=2}^{2k} C(2k,j) ℓ^{2k-j} r^j` with
`ℓ = E_k^{1/(2k)}` and `r = (2k-1)ρ√(1-W)` (`k ∈ {2, 3}`). -/
noncomputable def Pk (k : ℕ) (Ek ρ W : ℝ) : ℝ :=
  Ek + 2 * k * ρ ^ 2 * Real.sqrt (dfac k * W ^ (2 * k - 1) * (1 - W)) +
    ∑ j ∈ Finset.Icc 2 (2 * k),
      ((2 * k).choose j : ℝ) * (Ek ^ ((1 : ℝ) / (2 * k))) ^ (2 * k - j) *
        ((2 * k - 1) * ρ * Real.sqrt (1 - W)) ^ j

/-- The bulk function `G(a, W)` of Section 7.5 at `ρ_* = 1/4` with rational series-tail bound `tauU`. -/
noncomputable def Gbulk (a W : ℝ) : ℝ :=
  (c1 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) * (1 - W) +
    (c2 : ℝ) * (1 / 4 : ℝ) ^ 2 * min 0 (1 - Pk 2 (E2 a W) (1 / 4) W) +
    (c3 : ℝ) * (1 / 4 : ℝ) ^ 4 * min 0 (1 - Pk 3 (E3 a W) (1 / 4) W) -
    (tauU : ℝ) * (1 / 4 : ℝ) ^ 4 * Pk 3 (E3 a W) (1 / 4) W

/-- The feasible domain `𝒟` of Section 7.5 (`c' = 1435/10000` FKN-type constraint and low-influence cap). -/
def Dbulk : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
    p.2 ≤ 1 - p.1 + p.1 ^ 2 ∧ p.2 ≤ p.1 ^ 2 + Real.sqrt (3 * (1 - p.1) ^ 3) ∧
    (1435 / 10000 : ℝ) * p.2 * (p.2 - p.1 ^ 2) ≤ 1 - p.2 ∧
    (0 < p.2 → 3 * p.1 ^ 2 ≤ p.2 →
      ∃ t ∈ Set.Icc (0 : ℝ) (p.1 ^ 2 / p.2), Real.sqrt p.2 ≤ Kpoly (p.1 ^ 2 / p.2) t / NH)}

end TruthMines.Core.BooleanAnalysis.LowCorrelation

end
