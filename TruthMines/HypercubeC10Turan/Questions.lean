import TruthMines.Frontier
import TruthMines.HypercubeC10Turan.Main

/-!
# Named Questions and Frontier for the Hypercube `C₁₀` Edge Turán Density

For the `n`-dimensional hypercube `Qₙ`, let

$$\pi_{\square}(H) = \limsup_{n \to \infty} \frac{\operatorname{ex}(Q_n, H)}{n \cdot 2^{n-1}}$$

denote the asymptotic edge Turán density of `H` in `Qₙ` (`hypercubeTuranDensity`). Grebennikov and
Marciano (2025, *J. Graph Theory* 109(1), 31–34; `arXiv:2402.19409v4`) proved `π_□(C₁₀) > 0`, and
Marko Pejić (Aug 2026, `arXiv:2608.12237`, *On the Turán Density of `C₁₀` in the Hypercube*)
established `1 / 12 ≤ π_□(C₁₀) ≤ 0.3755` via `Q₃` flag algebras and posed the open question
(Section 4):

> *"Is `\pi_{\square}(C_{10}) = \pi_{\square}(C_6)`?"*

Together with Conder's `C₆`-free lower bound `π_□(C₆) ≥ 1 / 3` (1993, *J. Graph Theory* 17(4),
477–479), our `Q₄` flag-algebra / Kronecker SDP certificate proves
`π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100 < 1 / 3 ≤ π_□(C₆)`, resolving Pejić's question in the
negative (`¬ PejicHypercubeC10EqualsC6Question`).
-/

set_option autoImplicit false

namespace TruthMines.HypercubeC10Turan

open TruthMines.HypercubeC6Turan

/-! ## Settled questions -/

/-- **Marko Pejić's Question on Whether `π_□(C₁₀) = π_□(C₆)` (`arXiv:2608.12237`, Section 4)**:
Does the asymptotic hypercube edge Turán density of `C₁₀` equal that of `C₆`? Settled negatively by
`pejicHypercubeC10EqualsC6Question_disproved` (`π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100 < 1 / 3 ≤ π_□(C₆)`). -/
@[open_question, search_keys "Pejic 2026" "arXiv:2608.12237" "hypercube C10 Turan density" "pi(C_10) = pi(C_6)" "ex(Q_n, C_10)"]
def PejicHypercubeC10EqualsC6Question : Prop :=
  hypercubeTuranDensity (@IsC10Free) = hypercubeTuranDensity (@IsC6Free)

/-- Disproof of `PejicHypercubeC10EqualsC6Question`: `π_□(C₁₀) ≠ π_□(C₆)`. -/
theorem pejicHypercubeC10EqualsC6Question_disproved : ¬ PejicHypercubeC10EqualsC6Question :=
  pejic_c10_ne_c6_turan_density

/-- **Explicit Finite-`n` Hypercube `C₁₀` Edge Turán Bound (`566231 / 2097152 + 123879 / (n - 3)`)**:
For every `n ≥ 4` and every `C₁₀`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 566231 / 2097152 + 123879 / (n - 3)`. -/
@[open_question, search_keys "hypercube C10 Turan density" "566231/2097152" "0.27" "arXiv:2608.12237" "Grebennikov Marciano"]
def HypercubeC10EdgeDensityBound : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC10Free G → edgeDensity G ≤ (566231 : ℝ) / 2097152 + 123879 / ((n : ℝ) - 3)

/-- Proof of `HypercubeC10EdgeDensityBound` from `hypercube_c10_edge_density_le_exact_const`. -/
theorem hypercubeC10EdgeDensityBound_proved : HypercubeC10EdgeDensityBound :=
  fun _ hn _ _ hG => hypercube_c10_edge_density_le_exact_const hn hG

/-- **Uniform `ε`-Form Asymptotic Upper Bound `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`**:
For every `ε > 0`, there exists a uniform dimension cutoff `N` such that for all `n ≥ N` and every
`C₁₀`-free subgraph `G ≤ Qₙ`, `edgeDensity G < 566231 / 2097152 + ε` (yielding
`hypercubeTuranDensity (@IsC10Free) ≤ 566231 / 2097152 < 27 / 100`). -/
@[open_question, search_keys "hypercube C10 asymptotic Turan density" "566231/2097152 + epsilon" "pi(C_10) < 27/100" "ex(Q_n, C_10)" "Pejic 2026"]
def HypercubeC10AsymptoticExactBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC10Free G → edgeDensity G < (566231 : ℝ) / 2097152 + ε

/-- Proof of `HypercubeC10AsymptoticExactBound` from `hypercube_c10_asymptotic_exact_bound`. -/
theorem hypercubeC10AsymptoticExactBound_proved :
    HypercubeC10AsymptoticExactBound :=
  hypercube_c10_asymptotic_exact_bound

/-- **Eventual Strict Upper Bound `edgeDensity G < 27 / 100` for `C₁₀`-Free Hypercube Subgraphs**:
There exists `N` such that for all `n ≥ N` and every `C₁₀`-free subgraph `G ≤ Qₙ`,
`edgeDensity G < 27 / 100`. -/
@[open_question, search_keys "hypercube C10 Turan density" "27/100" "0.27" "ex(Q_n, C_10)" "Pejic 2026"]
def HypercubeC10EventualSubTwentySevenHundredths : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC10Free G → edgeDensity G < (27 : ℝ) / 100

/-- Proof of `HypercubeC10EventualSubTwentySevenHundredths`. -/
theorem hypercubeC10EventualSubTwentySevenHundredths_proved :
    HypercubeC10EventualSubTwentySevenHundredths :=
  ⟨6494827315204, fun _ hn _ _ hG => hypercube_c10_edge_density_lt_twenty_seven_hundredths hn hG⟩

/-- **Conder's `1 / 3` Hypercube `C₆`-Free Lower Bound (1993)**:
For every dimension `n ≥ 1`, there exists a `C₆`-free subgraph `G ≤ Qₙ` with
`edgeDensity G ≥ 1 / 3`. -/
@[open_question, search_keys "Conder 1993" "hexagon-free subgraphs of hypercubes" "1/3" "hypercube C6 lower bound"]
def ConderHypercubeC6LowerBound : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj),
      IsC6Free G ∧ (1 : ℝ) / 3 ≤ edgeDensity G

/-- Proof of `ConderHypercubeC6LowerBound` from `conder_c6_lower_bound`. -/
theorem conderHypercubeC6LowerBound_proved : ConderHypercubeC6LowerBound :=
  fun _ hn => conder_c6_lower_bound hn

/-! ## Open next questions in the vein -/

/-- **Closing the Gap `1 / 12 ≤ π_□(C₁₀) < 27 / 100` Toward `1 / 4` or `1 / 6`**:
Does `π_□(C₁₀) ≤ 1 / 4` hold? Pejić (2026) established `π_□(C₁₀) ≥ 1 / 12`, and our `Q₄`
certificate proves `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`. -/
@[open_question, search_keys "hypercube C10 Turan conjecture" "pi(C_10) <= 1/4" "arXiv:2608.12237" "Grebennikov Marciano"]
def HypercubeC10QuarterBoundQuestion : Prop :=
  hypercubeTuranDensity (@IsC10Free) ≤ (1 : ℝ) / 4

end TruthMines.HypercubeC10Turan
