import TruthMines.Frontier
import TruthMines.HypercubeC6Turan.Main

/-!
# Named Questions and Frontier for the Hypercube `C₆` Edge Turán Density

For the `n`-dimensional hypercube `Qₙ`, the asymptotic `C₆` edge Turán density is

$$\pi_e(C_6) = \limsup_{n \to \infty} \frac{\operatorname{ex}(Q_n, C_6)}{n \cdot 2^{n-1}}.$$

Erdős asked whether `ex(Qₙ, C₆) = o(e(Qₙ))` (Erdős Problem #666); this qualitative question was
settled negatively by Chung (1992) and Brouwer, Dejter, and Thomassen (1993) (`π_e(C₆) ≥ 1/4`),
and Conder (1993) improved the lower bound to `π_e(C₆) ≥ 1/3` via a 3-coloring of `E(Qₙ)` with no
monochromatic `C₆` (yielding edge density at least `1/3` for every `n ≥ 3`). On the upper-bound
side, Chung (1992) proved `π_e(C₆) ≤ √2 - 1 ≈ 0.4142`, Balogh, Hu, Lidický, and Liu (2014) proved
`0.3755` via flag algebras on `Q₃`, and Baber (2012, `arXiv:1201.3587`, Theorem 4.1) proved the
preprint upper bound `π_e(C₆) ≤ 0.36577` using hypercube flag algebras on `Q₄` (also cited in
Pejić, `arXiv:2608.12237`, Aug 2026). A prior Lean 4 formalization
(`nil-commits/hypercube-c6-turan-lean4`, Nov 2026; mirrored in `nil-commits/Arithmetica4`) gave
`0.3649`.

This module registers our formally proved upper bounds:

* `HypercubeC6EdgeDensityBound`: for every `n ≥ 4` and `C₆`-free subgraph `G ≤ Qₙ`,
  `edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`.
* `HypercubeC6FiniteBeatsBaber`: for every `n ≥ 29347` and `C₆`-free subgraph `G ≤ Qₙ`,
  `edgeDensity G < 36577 / 100000`.
* `HypercubeC6AsymptoticDensityBound`: eventually `edgeDensity G < 179 / 500 = 0.358`
  (while `hypercube_c6_asymptotic_exact_bound` establishes `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`),

together with the open `1/3` Turán density conjecture `HypercubeC6TuranConjecture` for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.HypercubeC6Turan

/-! ## Settled questions -/

/-- **Explicit Finite-`n` Hypercube `C₆` Edge Turán Bound (`179 / 500 + 228 / (n - 3)`)**:
For every `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`. -/
@[open_question, search_keys "hypercube C6 Turan density" "Baber 2012" "179/500" "0.358" "ex(Q_n, C_6)"]
def HypercubeC6EdgeDensityBound : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G ≤ (179 : ℝ) / 500 + 228 / ((n : ℝ) - 3)

/-- Proof of `HypercubeC6EdgeDensityBound` from `hypercube_c6_edge_density_le`. -/
theorem hypercubeC6EdgeDensityBound_proved : HypercubeC6EdgeDensityBound :=
  fun _ hn _ _ hG => hypercube_c6_edge_density_le hn hG

/-- **Strict Finite-`n` Improvement over Baber (2012, `0.36577`)**:
For every `n ≥ 29347` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G < 36577 / 100000`. -/
@[open_question, search_keys "hypercube C6 Turan density" "Baber 2012" "0.36577" "arXiv:1201.3587"]
def HypercubeC6FiniteBeatsBaber : Prop :=
  ∀ n : ℕ, 29347 ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G < (36577 : ℝ) / 100000

/-- Proof of `HypercubeC6FiniteBeatsBaber` from `hypercube_c6_edge_density_lt_baber`. -/
theorem hypercubeC6FiniteBeatsBaber_proved : HypercubeC6FiniteBeatsBaber :=
  fun _ hn _ _ hG => hypercube_c6_edge_density_lt_baber hn hG

/-- **Eventual Hypercube `C₆` Edge Turán Density Bound (`edgeDensity G < 179 / 500 = 0.358`)**:
There exists `N` such that for all `n ≥ N` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G < 179 / 500` (and `hypercube_c6_asymptotic_exact_bound` yields
`π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`). -/
@[open_question, search_keys "hypercube C6 Turan density" "pi_e(C_6)" "flag algebras" "0.358" "Conder 1993"]
def HypercubeC6AsymptoticDensityBound : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G < (179 : ℝ) / 500

/-- Proof of `HypercubeC6AsymptoticDensityBound` from `hypercube_c6_eventually_lt`. -/
theorem hypercubeC6AsymptoticDensityBound_proved : HypercubeC6AsymptoticDensityBound :=
  hypercube_c6_eventually_lt

/-! ## Open next questions in the vein -/

/-- **The `1/3` Hypercube `C₆` Turán Density Conjecture**:
Does every `ε > 0` admit an `N` such that every `C₆`-free subgraph `G ≤ Qₙ` for `n ≥ N` has
`edgeDensity G ≤ 1 / 3 + ε`? Conder (1993) constructed `C₆`-free subgraphs of `Qₙ` with edge
density at least `1/3` for all `n ≥ 3`. -/
@[open_question, search_keys "Conder 1993" "hypercube C6 Turan conjecture" "1/3" "ex(Q_n, C_6)" "Erdos 666"]
def HypercubeC6TuranConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G ≤ (1 : ℝ) / 3 + ε

end TruthMines.HypercubeC6Turan
