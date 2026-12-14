import TruthMines.Frontier
import TruthMines.FourierTail.Prokhorov

/-!
# Named Questions and Frontier for General-Cost Optimal Transport and Lévy–Prokhorov Moduli Under Frequency-Dependent Fourier Bounds

Registers the settled external optimal-transport and probability-metric recovery theorems of
`TruthMines.FourierTail` together with the critical `a + d / 2 = 1` open boundary problem:

* **Settled external questions**:
  - `DoublingCostFourierTransportSharpModulus`
    (`doublingCostFourierTransportSharpModulus_proved`): determines the exact worst-case optimal
    transport modulus `costModulus M d ha 1 Φ` up to constants depending only on `(d, a, b, A)`
    uniformly across **all** `A`-doubling monotone costs `Φ : ℝ → ℝ` (`Φ 0 = 0`,
    `∀ r > 0, Φ (2 * r) ≤ A * Φ r`) and **all** frequency-dependent radial Fourier discrepancy
    budgets `M : Budget a b` (`0 < a ≤ b`, `1 < a + d / 2`) for Borel probability measures on the
    closed Euclidean unit ball, with a **single** realizing coupling simultaneously across all
    costs under the angular RMS Fourier bound and a matching lower bound under the pointwise
    Fourier bound. Removes both the subadditivity barrier (`Φ(t + u) ≤ Φ(t) + Φ(u)`, `p ≤ 1`) of
    Borda (*J. Fourier Anal. Appl.* 27, 2021, Theorem 3) and the positive volume-density lower
    bound (`μ ≥ c Vol`, `c > 0`) of Borda and Cuenin (`arXiv:2510.21380`, 2025, Theorems 1–2) on
    compact Euclidean balls, while generalizing the `d = 1`, `W₁`, linear-weight inverse modulus of
    Slipantschuk, Herwig, Junge, and Koltai (`arXiv:2612.02649`, 2026, Theorem 3.15) and the
    linear-IPM spectral-profile moduli of Pegoraro (`arXiv:2612.02715`, 2026, §6) to nonlinear
    optimal transport in every dimension `d ≥ 1`.
  - `SupercriticalCompactFourierWassersteinLinearExponent`
    (`supercriticalCompactFourierWassersteinLinearExponent_proved`): proves that without any
    Lebesgue density lower bound (`μ ≥ c Vol`), throughout the supercritical range
    `1 < h + d / 2 < p < ∞`, the worst-case `p`-th Wasserstein cost `inf_γ ∫ ‖x - y‖^p dγ` on the
    closed unit ball under Fourier discrepancy `D` (`0 < D ≤ 1`) has exact linear order `Θ(D)`
    (`W_p ≍ D^(1 / p)`).
  - `FourierToLevyProkhorovSharpModulus`
    (`fourierToLevyProkhorovSharpModulus_proved`): determines the sharp worst-case
    Lévy–Prokhorov / Ky Fan coupling distance `prokhorov μ ν` on the closed unit ball up to
    constants depending only on `(d, a, b)` for arbitrary frequency-dependent radial Fourier
    budgets `M : Budget a b` (`prokhorovScale M d ha`, specializing to `D^(1 / (1 + h + d / 2))`
    under `D ‖ξ‖^h`).

* **Open frontier question**:
  - `CriticalBoundaryOneFourierWassersteinQuestion`: at the low-regularity boundary
    `a + d / 2 = 1` (notably `d = 1`, `h = 1 / 2`, where `M(ξ) = D |ξ|^(1/2)`), does the sharp
    worst-case `1`-Wasserstein cost on `[-1, 1]` have order `D √(log (1 / D))`?
-/

set_option autoImplicit false

namespace TruthMines.FourierTail

open MeasureTheory
open TruthMines.EvenSlicing TruthMines.FourierTransport TruthMines.SlicingSharpness
open TruthMines.CriticalFourierDisk

/-! ## Settled questions -/

/-- **Scale-Free Sharp Variational Optimal Transport Modulus for All Doubling Monotone Costs and
Frequency-Dependent Fourier Budgets** (overcoming the subadditivity restriction of Borda 2021, the
`μ ≥ c Vol` density hypothesis of Borda–Cuenin 2025, and extending Slipantschuk–Herwig–Junge–Koltai
2026 and Pegoraro 2026 to nonlinear general-cost optimal transport in all dimensions `d ≥ 1`):
For every `d ≥ 1`, `0 < a ≤ b` with `1 < a + d / 2`, and doubling constant `A ≥ 1`, there exist
`0 < c_* ≤ C_*` such that for every `M : Budget a b`:
(1) every unit-ball pair `μ, ν` with `M.Spherical μ ν 1` admits **one** coupling `γ` satisfying
`∫ Φ(dist x y) dγ ≤ C_* * costModulus M d ha 1 Φ` for all `A`-doubling monotone `Φ` (`Φ 0 = 0`),
and (2) for every such `Φ`, some unit-ball pair `μ, ν` with `M.Pointwise μ ν` forces
`c_* * costModulus M d ha 1 Φ ≤ ∫ Φ(dist x y) dη` for every coupling `η`. -/
@[open_question, search_keys "Fourier optimal transport" "general cost Wasserstein" "weighted Fourier distance" "Borda Cuenin" "Slipantschuk Herwig Junge Koltai"]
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

/-- **Sharp Supercritical Compact Fourier–Wasserstein Exponent Theorem (`1 < h + d / 2 < p < ∞`)**:
Without any Lebesgue density lower bound `μ ≥ c Vol`, for every `d ≥ 1`, `h > 0` (`1 < h + d / 2`),
and `p > h + d / 2`, the worst-case `p`-th Wasserstein cost `inf_γ ∫ ‖x - y‖^p dγ` on the closed
unit ball under Fourier discrepancy `0 < D ≤ 1` has exact order `Θ(D)` (`W_p ≍ D^(1 / p)`). -/
@[open_question, search_keys "supercritical Wasserstein Fourier" "compact smoothing inequality" "no density lower bound" "Borda Cuenin"]
def SupercriticalCompactFourierWassersteinLinearExponent : Prop :=
  ∀ (d : ℕ) [NeZero d] {h p : ℝ}, 0 < h → 1 < h + loss d → h + loss d < p →
    ∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 →
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν h D →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2 ^ p) γ ∧
          (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ C_p * D) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ FourierTransport.Uniform μ ν h D ∧
        ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
          η.fst = μ → η.snd = ν →
          Integrable (fun z => dist z.1 z.2 ^ p) η ∧
          c_p * D ≤ ∫ z, dist z.1 z.2 ^ p ∂η)

theorem supercriticalCompactFourierWassersteinLinearExponent_proved :
    SupercriticalCompactFourierWassersteinLinearExponent := by
  intro d _ h p hh hpc hp
  exact supercritical_power_sharp d hh hpc hp

/-- **Sharp Two-Sided Fourier-to-Lévy–Prokhorov Modulus Theorem**:
For every `d ≥ 1` and `0 < a ≤ b` (`1 < a + d / 2`), the worst-case Lévy–Prokhorov / Ky Fan
coupling distance `prokhorov μ ν` on the closed unit ball under frequency-dependent radial Fourier
budget `M : Budget a b` has exact order `prokhorovScale M d ha`. -/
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

/-- **Critical `a + d / 2 = 1` Boundary Question (`d = 1, h = 1 / 2`)**:
On the unit interval (`d = 1`) under fractional Fourier discrepancy `|φ_μ(ξ) - φ_ν(ξ)| ≤ D |ξ|^(1/2)`
(where `h + d / 2 = 1 / 2 + 1 / 2 = 1`), does the worst-case `1`-Wasserstein cost on `[-1, 1]` have
order `D √(log (1 / D))` or `D (log (1 / D))` as `D ↓ 0`? -/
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

end TruthMines.FourierTail
