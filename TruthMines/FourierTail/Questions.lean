import TruthMines.Frontier
import TruthMines.FourierTail.FirstTransport

/-!
# Named Questions and Frontier for Optimal Transport and Lévy–Prokhorov Moduli Under Frequency-Dependent Fourier Bounds

Registers the settled external optimal-transport and probability-metric recovery theorems of
`TruthMines.FourierTail` together with the remaining critical-boundary Lévy–Prokhorov problem:

* **Settled external questions**:
  - `AllWeightsFirstTransportSharpModulus`
    (`allWeightsFirstTransportSharpModulus_proved`): determines the worst-case `1`-Wasserstein
    transport distance `inf_{γ ∈ Π(μ, ν)} ∫ dist x y dγ` on the closed Euclidean unit ball up to
    multiplicative constants depending **only on `(d, b)`** uniformly across **all** dimensions
    `d ≥ 1` and **all** nondecreasing upper-polynomial radial Fourier discrepancy budgets
    `M : Budget a b` with `0 ≤ a` and `a ≤ b` (requiring **neither** `0 < a` **nor**
    `1 < a + d / 2`). Resolves the quantitative all-weights `1`-Wasserstein inverse-modulus problem
    of Slipantschuk, Herwig, Junge, and Koltai (`arXiv:2612.02649`, 2026, §2.2, Remark 2.3 & Main
    Theorems 1–2) across all dimensions `d ≥ 1` (including `a = 0` logarithmic profiles and the
    saturated `W₁`-envelope `min(2, δ ‖ξ‖)` of order `δ^(2 / (d + 2))`).
  - `CriticalBoundaryOneFourierWassersteinQuestion`
    (`criticalBoundaryOneFourierWassersteinQuestion_proved`): settles the low-regularity boundary
    `h + d / 2 = 1` on `[-1, 1]` (`d = 1`, `h = 1 / 2`, excluded by `1 < h + d / 2`), proving that
    the worst-case `1`-Wasserstein distance under Fourier discrepancy `0 < D ≤ 1 / 2` has order
    `D √(log (1 / D))` up to absolute constants.
  - `DoublingCostFourierTransportSharpModulus`
    (`doublingCostFourierTransportSharpModulus_proved`): determines the worst-case optimal
    transport cost `inf_{γ ∈ Π(μ, ν)} ∫ Φ(dist x y) dγ` on the closed Euclidean unit ball up to
    multiplicative constants depending only on `(d, a, b, A)` uniformly across **all** `A`-doubling
    monotone costs `Φ : ℝ → ℝ` (`Φ 0 = 0`, `∀ r > 0, Φ (2 * r) ≤ A * Φ r`) and **all** radial
    Fourier budgets `M : Budget a b` (`0 < a ≤ b`, `1 < a + d / 2`), with a **single** coupling
    realizing the upper bound simultaneously across all monotone costs under `M.Spherical μ ν 1`
    and a matching lower bound under `M.Pointwise μ ν`.
  - `FourierToLevyProkhorovSharpModulus`
    (`fourierToLevyProkhorovSharpModulus_proved`): determines the worst-case Lévy–Prokhorov /
    Ky Fan coupling distance `prokhorov μ ν` on the closed unit ball up to multiplicative constants
    depending only on `(d, a, b)` for arbitrary radial Fourier budgets `M : Budget a b`
    (`0 < a ≤ b`, `1 < a + d / 2`) via `prokhorovScale M d ha`.

* **Open frontier question**:
  - `CriticalBoundaryLevyProkhorovQuestion`: at the critical boundary `d = 1, h = 1 / 2`
    (`h + d / 2 = 1`), where `prokhorov_lower_sharp` gives lower bound `c D^(1 / 2)` while Markov's
    inequality from `critical_boundary_one_first_transport` gives upper bound
    `C D^(1 / 2) (log (1 / D))^(1 / 4)`, is `prokhorov μ ν ≤ C D^(1 / 2)` without any logarithmic
    loss as `D ↓ 0`?
-/

set_option autoImplicit false

namespace TruthMines.FourierTail

open MeasureTheory
open TruthMines.EvenSlicing TruthMines.FourierTransport TruthMines.SlicingSharpness
open TruthMines.CriticalFourierDisk

/-! ## Settled questions -/

/-- **Unconditional All-Weights `1`-Wasserstein Inverse-Modulus Theorem (`0 ≤ a ≤ b`, all `d ≥ 1`)**
(resolving the quantitative all-weights `1`-Wasserstein modulus problem of Slipantschuk, Herwig,
Junge, and Koltai, `arXiv:2612.02649`, 2026, §2.2, Remark 2.3 & Main Theorems 1–2, across all
dimensions `d ≥ 1` and all nondecreasing upper-polynomial radial profiles, including `a = 0` and
`a + d / 2 ≤ 1`):
For every `d ≥ 1` and `b ≥ 0`, there exist `0 < c₁ ≤ 1 ≤ C₁` depending only on `(d, b)` such that
for every `0 ≤ a ≤ b` and every `M : Budget a b`:
(1) every unit-ball pair `μ, ν` with `M.Spherical μ ν 1` admits a coupling `γ` satisfying
`∫ dist x y dγ ≤ C₁ * firstModulus M d ha`, and
(2) some unit-ball pair `μ, ν` with `M.Pointwise μ ν` forces
`c₁ * firstModulus M d ha ≤ ∫ dist x y dη` for every coupling `η`. -/
@[open_question, search_keys "1-Wasserstein Fourier modulus" "weighted Fourier distance" "Slipantschuk Herwig Junge Koltai" "low-regularity characteristic function"]
def AllWeightsFirstTransportSharpModulus : Prop :=
  ∀ (d : ℕ) [NeZero d] {b : ℝ}, 0 ≤ b →
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C₁ ∧
      ∀ {a : ℝ} (ha : 0 ≤ a), a ≤ b → ∀ M : Budget a b,
        (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
          Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
          ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
            γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
            (∫ z, dist z.1 z.2 ∂γ) ≤ C₁ * firstModulus M d ha) ∧
        (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
          ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
            η.fst = μ → η.snd = ν →
            Integrable (fun z => dist z.1 z.2) η ∧
            c₁ * firstModulus M d ha ≤ ∫ z, dist z.1 z.2 ∂η)

theorem allWeightsFirstTransportSharpModulus_proved :
    AllWeightsFirstTransportSharpModulus := by
  intro d _ b hb
  exact all_weights_first_transport_modulus d hb

/-- **Critical `a + d / 2 = 1` Boundary `1`-Wasserstein Theorem (`d = 1, h = 1 / 2`)**:
On `[-1, 1]` (`d = 1`) under fractional Fourier discrepancy `h = 1 / 2` (where
`h + d / 2 = 1 / 2 + 1 / 2 = 1`), the worst-case `1`-Wasserstein cost has order
`D √(log (1 / D))` up to multiplicative constants uniformly for `0 < D ≤ 1 / 2`. -/
@[open_question, search_keys "critical exponent h + d/2 = 1" "1-Wasserstein Fourier bound" "fractional Toscani distance"]
def CriticalBoundaryOneFourierWassersteinQuestion : Prop :=
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 / 2 →
    (∀ (μ ν : Measure (Space 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν (1 / 2) D →
      ∃ γ : Measure (Space 1 × Space 1), IsProbabilityMeasure γ ∧
        γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
        (∫ z, dist z.1 z.2 ∂γ) ≤ C₁ * D * √(Real.log (1 / D))) ∧
    (∃ (μ ν : Measure (Space 1)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ FourierTransport.Uniform μ ν (1 / 2) D ∧
      ∀ η : Measure (Space 1 × Space 1), IsProbabilityMeasure η →
        η.fst = μ → η.snd = ν →
        c₁ * D * √(Real.log (1 / D)) ≤ ∫ z, dist z.1 z.2 ∂η)

theorem criticalBoundaryOneFourierWassersteinQuestion_proved :
    CriticalBoundaryOneFourierWassersteinQuestion :=
  critical_boundary_one_first_transport

/-- **Scale-Free Variational Optimal Transport Modulus for Doubling Monotone Costs and
Frequency-Dependent Fourier Budgets (`1 < a + d / 2`)**:
For every `d ≥ 1`, `0 < a ≤ b` with `1 < a + d / 2`, and doubling constant `A ≥ 1`, there exist
`0 < c_* ≤ C_*` depending only on `(d, a, b, A)` such that for every `M : Budget a b`:
(1) every unit-ball pair `μ, ν` with `M.Spherical μ ν 1` admits **one** coupling `γ` satisfying
`∫ Φ(dist x y) dγ ≤ C_* * costModulus M d ha 1 Φ` for all `A`-doubling monotone `Φ` (`Φ 0 = 0`),
and (2) for every such `Φ`, some unit-ball pair `μ, ν` with `M.Pointwise μ ν` forces
`c_* * costModulus M d ha 1 Φ ≤ ∫ Φ(dist x y) dη` for every coupling `η`. -/
@[open_question, search_keys "Fourier optimal transport" "general cost Wasserstein" "weighted Fourier distance" "simultaneous coupling"]
def DoublingCostFourierTransportSharpModulus : Prop :=
  ∀ (d : ℕ) [NeZero d] {a b A : ℝ} (ha : 0 < a), a ≤ b → 1 < a + loss d → 1 ≤ A →
    ∃ c_star C_star : ℝ, 0 < c_star ∧ c_star ≤ C_star ∧ ∀ M : Budget a b,
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧
          ∀ Φ : ℝ → ℝ, Monotone Φ → Φ 0 = 0 → (∀ r > 0, Φ (2 * r) ≤ A * Φ r) →
            Integrable (fun z => Φ (dist z.1 z.2)) γ ∧
            (∫ z, Φ (dist z.1 z.2) ∂γ) ≤ C_star * costModulus M d ha 1 Φ) ∧
      (∀ Φ : ℝ → ℝ, Monotone Φ → Φ 0 = 0 → (∀ r > 0, Φ (2 * r) ≤ A * Φ r) →
        ∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
          ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
            η.fst = μ → η.snd = ν →
            Integrable (fun z => Φ (dist z.1 z.2)) η ∧
            c_star * costModulus M d ha 1 Φ ≤ ∫ z, Φ (dist z.1 z.2) ∂η)

theorem doublingCostFourierTransportSharpModulus_proved :
    DoublingCostFourierTransportSharpModulus := by
  intro d _ a b A ha hb hp hA
  exact doubling_cost_sharp_modulus d ha hb hp hA

/-- **Two-Sided Fourier-to-Lévy–Prokhorov Modulus Theorem (`1 < a + d / 2`)**:
For every `d ≥ 1` and `0 < a ≤ b` (`1 < a + d / 2`), the worst-case Lévy–Prokhorov / Ky Fan
coupling distance `prokhorov μ ν` on the closed unit ball under frequency-dependent radial Fourier
budget `M : Budget a b` is determined up to multiplicative constants depending only on `(d, a, b)`
by `prokhorovScale M d ha`. -/
@[open_question, search_keys "Levy Prokhorov metric" "characteristic function" "Fourier smoothing inequality" "Ky Fan coupling distance"]
def FourierToLevyProkhorovSharpModulus : Prop :=
  ∀ (d : ℕ) [NeZero d] {a b : ℝ} (ha : 0 < a), a ≤ b → 1 < a + loss d →
    ∃ c_LP C_LP : ℝ, 0 < c_LP ∧ c_LP ≤ 1 ∧ 1 ≤ C_LP ∧ ∀ M : Budget a b,
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
        prokhorov μ ν ≤ C_LP * prokhorovScale M d ha) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
        c_LP * prokhorovScale M d ha ≤ prokhorov μ ν)

theorem fourierToLevyProkhorovSharpModulus_proved :
    FourierToLevyProkhorovSharpModulus := by
  intro d _ a b ha hb hp
  exact prokhorov_sharp_bounds d ha hb hp

/-! ## Open frontier question -/

/-- **Critical `a + d / 2 = 1` Boundary Lévy–Prokhorov Question (`d = 1, h = 1 / 2`)**:
On `[-1, 1]` (`d = 1`) under fractional Fourier discrepancy `h = 1 / 2` (`h + d / 2 = 1`),
`prokhorov_lower_sharp` yields the lower bound `c D^(1 / 2) ≤ prokhorov μ ν`, while Markov's
inequality applied to `critical_boundary_one_first_transport` yields
`prokhorov μ ν ≤ C' D^(1 / 2) (log (1 / D))^(1 / 4)`. Does the log-free upper bound
`prokhorov μ ν ≤ C D^(1 / 2)` hold for all `0 < D ≤ 1`? -/
@[open_question, search_keys "critical Levy Prokhorov" "h + d/2 = 1" "Fourier smoothing Prokhorov metric"]
def CriticalBoundaryLevyProkhorovQuestion : Prop :=
  ∃ C_LP : ℝ, 0 < C_LP ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 →
    ∀ (μ ν : Measure (Space 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν (1 / 2) D →
      prokhorov μ ν ≤ C_LP * D ^ (1 / 2 : ℝ)

end TruthMines.FourierTail
