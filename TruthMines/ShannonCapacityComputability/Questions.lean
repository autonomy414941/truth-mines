import TruthMines.ShannonCapacityComputability.Main

/-!
# Named Questions and Frontier for Meiburg's Graph Capacity NPO and Shannon Capacity Computability

Registers our machine-checked unbounded separation between the **finite-dimensional bipartite
tensor-product supremum** and the **infinite-dimensional spatial-tensor / commuting-operator
supremum** (over complex Hilbert spaces `H : Type` in universe `0`, using the attained maximum real
right eigenvalue `HasMaxRightEigenvalue` ↔ `HasMaxHermitianSqEigenvalue` of each feasible operator
tuple) of the noncommutative polynomial optimization (NPO) problem of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, §6.2–§6.5 and Appendices B–C), under the
paper's **unmixed §6.4.1 / Appendix-B partial-isometry / contraction transition formulation**:

* `MeiburgUnmixedFiniteVsCommutingGapForward` (**proved**): under Meiburg's §6.2 forward-closed NPO
  constraints with the unmixed §6.4.1 / Appendix-B transitions, for every `k ≥ 2` the complete graph
  `K_k` has finite-dimensional bipartite tensor-product supremum `1` across all `ℂ^{d_A} ⊗ ℂ^{d_B}`
  (`d_A, d_B : ℕ`), whereas for every `P : ℕ` the infinite-dimensional spatial tensor-product model
  `attainedFockNPO (Fin k) g₀ P` on `ℓ²(List (Fin k) × List (Fin k)) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)` attains
  exact maximum real right eigenvalue `k^{P / (2(P + 1))}` (`→ √k` as `P → ∞`), proving
  `√k ≤ meiburgForwardCommutingValue K_k` (an unbounded gap as `k → ∞`). This refutes Meiburg's
  §6.5 assertion that *"searching through finite-dimensional values converges to the tensor-product
  value from below"*, shows that the §6.4.2 minimal-invariant-subspace soundness argument does not
  extend to infinite-dimensional spatial tensor-product models, and breaks the proposed §6.5
  two-sided finite-dimensional + SOS algorithm for computing `Θ(G)` under the unmixed transition
  constraints.
* `MeiburgUnmixedFiniteVsCommutingGapBackward` (**proved**): the same unbounded finite-dimensional
  vs. infinite-dimensional separation (`1` vs. `≥ √k`) holds under the §4.3 Algorithm-1
  backwards-reachability final-state closure constraints with the unmixed §6.4.1 / Appendix-B
  transitions.

**Model-Fidelity Justification and Open Questions:**
* `LiteralMixedCondition.lean` provides model-fidelity justification for adopting the unmixed
  §6.4.1 / Appendix-B transition constraints rather than the literal §6.2 mixed formula
  `0 ≤ U_{g,0} U_{0,g}† ≤ 1`: that literal mixed formula renders Meiburg's Appendix-A `C_5`
  reversible-DFA witness infeasible and caps every §6.4.1 reversible-DFA embedding at `α(G)`
  (`2 < √5` on `C_5`), breaking §6.4.1 completeness.
* **Conjecture 1 under the unrestricted spatial tensor-product reading remains open:** Because
  `attainedFockNPO` is itself an infinite-dimensional spatial tensor-product strategy on
  `ℓ²(V*) ⊗̂ ℓ²(V*)`, whether unrestricted spatial tensor-product values equal general non-tensor
  commuting-operator values under the unmixed constraints remains open.
* **Conjecture 1 and finite- vs. infinite-dimensional equality under the literal §6.2
  mixed-positivity condition (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`) remain open** (since `attainedFockNPO`
  does not satisfy that mixed inequality).
* **Whether the Shannon zero-error capacity `Θ(G)` of finite simple graphs is Turing-computable in
  general remains open.**
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

/-- **Unbounded Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values of Meiburg's Unmixed §6.2 Forward-Closed NPO (2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional bipartite
tensor-product supremum equals `1`, whereas `attainedFockNPO (Fin k) g₀ P` attains exact maximum
real right eigenvalues `k^{P / (2(P + 1))} → √k` on `ℓ²(List (Fin k) × List (Fin k))` under the
unmixed §6.4.1 / Appendix-B transition constraints, establishing
`√k ≤ meiburgForwardCommutingValue K_k` (refuting Meiburg's §6.5 finite-dimensional convergence
assertion under the unmixed constraints). -/
def MeiburgUnmixedFiniteVsCommutingGapForward : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedFiniteVsCommutingGapForward_proved :
    MeiburgUnmixedFiniteVsCommutingGapForward := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_finiteTensor_commuting_gap_forward (V := Fin k) hcard with
    ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

/-- **Unbounded Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values of Meiburg's Unmixed §4.3 Algorithm-1 Backwards-Closed NPO (2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional bipartite
tensor-product supremum equals `1`, whereas `attainedFockNPO (Fin k) g₀ P` attains exact maximum
real right eigenvalues `k^{P / (2(P + 1))} → √k` on `ℓ²(List (Fin k) × List (Fin k))` under the
unmixed §6.4.1 / Appendix-B transition constraints, establishing
`√k ≤ meiburgBackwardCommutingValue K_k`. -/
def MeiburgUnmixedFiniteVsCommutingGapBackward : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedFiniteVsCommutingGapBackward_proved :
    MeiburgUnmixedFiniteVsCommutingGapBackward := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_finiteTensor_commuting_gap_backward (V := Fin k) hcard with
    ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

end TruthMines.ShannonCapacityComputability
