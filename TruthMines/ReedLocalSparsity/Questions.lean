/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.ReedLocalSparsity.IteratedNibble

/-!
# Named Questions and Open Frontier for Locally Sparse Graph Coloring

This module registers our formally proved quadratic small-sparsity advance on the chromatic
number of locally `σ`-sparse graphs together with the central open second-order coefficient
question using `@[open_question]`:

- **Settled advance**:
  - `LocalSparsityQuadraticSecondOrder` (`localSparsityQuadraticSecondOrder_proved`): improves
    the small-`σ` second-order error from `O(σ^(3/2))` to `O(σ²)` in the local-sparsity chromatic
    bound `1 - σ / 2 + O(σ^(3/2))` of Hurley, de Joannis de Verclos, and Kang (`Adv. Comb.` 2022,
    `arXiv:2007.07874`, Theorem 1.2) and Uyar (`10.5281/zenodo.24852161`, December 2026, whose
    universal curve `B₂(σ)` strictly improves HJK across `(0, 1)` while retaining the small-`σ`
    expansion `σ / 2 - σ^(3/2) / 6 + O(σ²)`). Specifically, we establish a `σ`-uniform quadratic
    bound `χ(G) ≤ ⌈(1 - σ / 2 + (1 / 3) * σ² + ι) * Δ(G)⌉` across all `σ ∈ [0, 1]` under both the
    `(1 - σ) * Δ(Δ - 1) / 2` (`IsLocallySparse`) and `(1 - σ) * Δ² / 2` (`IsLocallySparseSq`)
    conventions, together with the refined `[0, 1 / 2]` Taylor bound
    `χ(G) ≤ ⌈(1 - σ / 2 + (431 / 1512) * σ² + (1 / 24) * σ³ + ι) * Δ(G)⌉`.

- **Open frontier question**:
  - `LocalSparsityOneEighthQuadraticCoefficient`: whether for strictly positive small local
    sparsity `0 < σ ≤ σ₀` (with maximum-degree threshold `Δ₀(ι, σ)`), the second-order quadratic
    coefficient `431 / 1512 ≈ 0.2851` in `1 - σ / 2 + C * σ²` can be reduced to the
    independent-coupon exponential expansion coefficient `1 / 8 = 0.125` (`e^(-σ / 2)`).
-/

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

/-! ## Settled Advance -/

/-- **Quadratic `O(σ²)` Small-`σ` Chromatic Bound for Locally Sparse Graphs**:
For every `ι > 0`, there exists a `σ`-uniform maximum-degree threshold `Δ₀ : ℕ` such that for
every `σ ∈ [0, 1]` and every finite simple graph `G` with `Δ₀ ≤ Δ(G)`:
1. under `IsLocallySparseSq G σ` (`e(G[N(v)]) ≤ (1 - σ) * Δ(G)² / 2`, and hence also under
   `IsLocallySparse G σ`), `χ(G) ≤ ⌈(1 - σ / 2 + (1 / 3) * σ² + ι) * Δ(G)⌉`; and
2. under `IsLocallySparse G σ` with `σ ≤ 1 / 2`,
   `χ(G) ≤ ⌈(1 - σ / 2 + (431 / 1512) * σ² + (1 / 24) * σ³ + ι) * Δ(G)⌉`. -/
@[open_question, search_keys "locally sparse graphs chromatic number"
  "quadratic second-order error" "Hurley de Joannis de Verclos Kang"
  "Ahlswede Katona priority sampling"]
def LocalSparsityQuadraticSecondOrder : Prop :=
  ∀ ι : ℝ, 0 < ι →
    ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : ℝ),
      Δ₀ ≤ G.maxDegree →
      0 ≤ σ → σ ≤ 1 →
      (IsLocallySparseSq G σ →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞)) ∧
      (IsLocallySparse G σ → σ ≤ 1 / 2 →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (431 / 1512 : ℝ) * σ ^ 2 +
            (1 / 24 : ℝ) * σ ^ 3 + ι) * (G.maxDegree : ℝ)) : ℕ∞))

theorem localSparsityQuadraticSecondOrder_proved : LocalSparsityQuadraticSecondOrder := by
  intro ι hι
  rcases chromaticNumber_le_of_isLocallySparseSq.{0} hι with ⟨Δ₁, _, hsq⟩
  rcases chromaticNumber_le_quadratic_of_isLocallySparse.{0} hι with ⟨Δ₂, _, hquad⟩
  refine ⟨max Δ₁ Δ₂, fun _ G _ σ hΔ hσ0 hσ1 => ⟨fun hspSq => ?_, fun hsp hhalf => ?_⟩⟩
  · exact (hsq G (le_trans (le_max_left _ _) hΔ) hσ0 hσ1 hspSq).2
  · exact (hquad G (le_trans (le_max_right _ _) hΔ) hσ0 hσ1 hsp).2 hhalf

/-! ## Open Frontier Question -/

/-- **Exponential-Curve Second-Order Coefficient `1 / 8` for Small Positive Local Sparsity**:
Whether the small-`σ` quadratic coefficient `431 / 1512 ≈ 0.2851` can be reduced to the
Poisson/exponential expansion constant `1 / 8 = 0.125` (`e^(-σ / 2) = 1 - σ / 2 + σ² / 8 - ...`),
i.e., whether for every `ι > 0` there exists `σ₀ > 0` such that for every `σ` with `0 < σ ≤ σ₀`,
there exists `Δ₀ : ℕ` (depending on `ι` and `σ`, excluding `σ = 0` where `K_{Δ+1}` has
`χ = Δ + 1`) for which every `σ`-locally sparse graph `G` with `Δ₀ ≤ Δ(G)` satisfies
`χ(G) ≤ ⌈(1 - σ / 2 + (1 / 8 + ι) * σ²) * Δ(G)⌉`. -/
@[open_question, search_keys "locally sparse graphs second order"
  "1 - sigma/2 + sigma^2/8" "small local sparsity chromatic number"]
def LocalSparsityOneEighthQuadraticCoefficient : Prop :=
  ∀ ι : ℝ, 0 < ι →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
        ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Δ₀ ≤ G.maxDegree →
          IsLocallySparse G σ →
          G.chromaticNumber ≤
            (Nat.ceil ((1 - σ / 2 + (1 / 8 + ι) * σ ^ 2) * (G.maxDegree : ℝ)) : ℕ∞)

end TruthMines.ReedLocalSparsity
