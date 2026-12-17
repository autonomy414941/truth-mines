import TruthMines.ShannonCapacityComputability.Main

/-!
# Named Questions and Frontier for Meiburg's Graph Capacity Formulations and Shannon Capacity Computability

Registers our machine-checked results and open frontier questions on the quantum and
reversible-automaton graph-capacity formulations of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`):

* `MeiburgReversibleCapacityEqShannonGeneral` & `MeiburgSccReversibleCapacityEqShannonGeneral`
  (**proved**): resolves Meiburg's Section 5 question — *"whether reversible regular languages
  achieve the full Shannon capacity"* — affirmatively in full generality for **every** nonempty
  finite simple graph `G` (without assuming vertex-transitivity), proving that both its Section 3
  strongly connected normal-form reversible capacity `sccReversibleCapacity G` and its unrestricted
  Section 5 operational reversible capacity `reversibleCapacity G` equal `shannonCapacity G`
  (`Θ_REV^{SCC}(G) = Θ_REV(G) = Θ(G)`). This upgrades Meiburg's Section 5.1 Theorem 10 lower bound
  `Θ_REV(G) ≥ Θ(G)^{log |G| / (log |G| + log Θ(G))}` to exact equality `Θ_REV(G) = Θ(G)` on all
  nonempty finite simple graphs.
* `MeiburgReversibleCapacityEqShannonVertexTransitive` (**proved**): establishes exact equality on
  vertex-transitive graphs directly at fixed block period `m` via coset-stabilizer
  automorphism-carry slots.
* `MeiburgUnmixedFiniteVsCommutingGapForward` (**proved**): under Meiburg's Section 6.2
  forward-closed NPO constraints with the unmixed Section 6.4.1 / Appendix B transitions, for every
  `k ≥ 2` the complete graph `K_k` has finite-dimensional bipartite tensor-product supremum `1`
  across all `ℂ^{d_A} ⊗ ℂ^{d_B}` (`d_A, d_B : ℕ`), whereas for every `P : ℕ` the
  infinite-dimensional spatial tensor-product model `attainedFockNPO (Fin k) g₀ P` on
  `ℓ²(List (Fin k) × List (Fin k)) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)` attains exact maximum real right eigenvalue
  `k^{P / (2(P + 1))}` (`→ √k` as `P → ∞`), proving `√k ≤ meiburgForwardCommutingValue K_k` (an
  unbounded gap as `k → ∞`). This refutes Meiburg's Section 6.5 assertion that *"searching through
  finite-dimensional values converges to the tensor-product value from below"*, shows that the
  Section 6.4.2 minimal-invariant-subspace soundness argument does not extend to
  infinite-dimensional spatial tensor-product models, and breaks the proposed Section 6.5 two-sided
  finite-dimensional + SOS algorithm for computing `Θ(G)` under the unmixed transition constraints.
* `MeiburgUnmixedFiniteVsCommutingGapBackward` (**proved**): the same unbounded finite-dimensional
  vs. infinite-dimensional separation (`1` vs. `≥ √k`) holds under the Algorithm-1
  backwards-reachability final-state closure constraints with the unmixed Section 6.4.1 /
  Appendix B transitions.

**Model-Fidelity Justification and Open Questions:**
* `LiteralMixedCondition.lean` provides model-fidelity justification for adopting the unmixed
  Section 6.4.1 / Appendix B transition constraints rather than the literal Section 6.2 mixed
  formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1`: that literal mixed formula renders Meiburg's Appendix A `C_5`
  reversible-DFA witness infeasible and caps every Section 6.4.1 reversible-DFA embedding at `α(G)`
  (`2 < √5` on `C_5`), breaking Section 6.4.1 completeness.
* `MeiburgUnmixedConjecture1SpatialVsCommutingRefuted` &
  `MeiburgUnmixedCommutingValueEqCardAllGraphs` (**proved**): refutes Meiburg's Section 6.5
  Conjecture 1 **under the unmixed Section 6.4.1 / Appendix B partial-isometry transition
  constraints** (`IsMeiburgForwardNPO`), even under the unrestricted (infinite-dimensional) spatial
  tensor-product reading (`H_A ⊗̂ H_B`), by proving `meiburgForwardSpatialTensorValue K_k = √k`
  (`SpatialTensorBound.lean`) while constructing the non-tensor two-sided FIFO matching-queue
  partial-isometry family `attainedFifoNPO` (`FifoCommutingValue.lean`, `F = 1`, attaining
  `k^{P / (P + 1)} → k` for `k ≥ 2`, paired with the `1`-dimensional finite-dimensional witness for
  `k = 1`) proving `meiburgForwardCommutingValue G = k` and `meiburgBackwardCommutingValue G = k`
  on **every** simple graph `G` on `Fin k` (`k ≥ 1`), so
  `1 = meiburgForwardFiniteTensorValue K_k < √k = meiburgForwardSpatialTensorValue K_k < k = meiburgForwardCommutingValue K_k`
  for every `k ≥ 2`.
* `MeiburgLiteralFiniteTensorValueEqIndepNumAllGraphs` &
  `MeiburgLiteralCompleteGraphSpatialTensorEqOne` (**proved**, `LiteralMixedCollapse.lean`):
  resolves the quantum tensor-product side of the literal Section 6.2 mixed-positivity formulation
  (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`), proving that across **all** finite bipartite dimensions
  `d_A, d_B : ℕ` and **all** quantum operator assignments (`A_g, B_h, S, D, F`), both forward- and
  backwards-closed literal Section 6.2 finite-dimensional quantum tensor-product suprema equal
  `(G.indepNum : ℝ)` (`= α(G)`) on **every** nonempty finite simple graph `G` (`= 2 < √5 ≤ Θ(C_5)`
  on `C_5`), while on complete graphs `K_k` (`k ≥ 1`) both unrestricted (infinite-dimensional)
  spatial tensor-product suprema also equal `1`.
* **Unrestricted infinite-dimensional spatial tensor-product values on non-complete graphs and
  general non-tensor commuting-operator values (and thus Conjecture 1) under the literal Section 6.2
  mixed-positivity condition (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`) remain open.**
* **Whether the Shannon zero-error capacity `Θ(G)` of finite simple graphs is Turing-computable in
  general remains open.**
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open TruthMines.ShannonCapacitySevenCycle

/-! ## Settled questions -/

/-- **General Reversible-Automaton Capacity Equality (Meiburg 2025, Section 5)**:
For every `k ≥ 1` and every simple graph `G` on `Fin k` (without assuming vertex-transitivity),
its Section 5 operational reversible capacity `reversibleCapacity G` equals its Shannon capacity
`shannonCapacity G` (`Θ_REV(G) = Θ(G)`), upgrading Meiburg's Section 5.1 Theorem 10 lower bound
`Θ_REV(G) ≥ Θ(G)^{log |G| / (log |G| + log Θ(G))}` to exact equality on all nonempty finite simple
graphs. -/
def MeiburgReversibleCapacityEqShannonGeneral : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    reversibleCapacity G = shannonCapacity G

theorem meiburgReversibleCapacityEqShannonGeneral_proved :
    MeiburgReversibleCapacityEqShannonGeneral := by
  intro k _ G
  exact reversibleCapacity_eq_shannonCapacity G

/-- **General Strongly Connected Normal-Form and Operational Reversible Capacity Equality
(Meiburg 2025, Sections 3 & 5)**:
For every `k ≥ 1` and every simple graph `G` on `Fin k` (without assuming vertex-transitivity),
both its Section 3 strongly connected single-state Algorithm-1 normal-form reversible capacity
`sccReversibleCapacity G` and its Section 5 unrestricted operational reversible capacity
`reversibleCapacity G` equal `shannonCapacity G` (`Θ_REV^{SCC}(G) = Θ_REV(G) = Θ(G)`). -/
def MeiburgSccReversibleCapacityEqShannonGeneral : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    sccReversibleCapacity G = shannonCapacity G ∧
      reversibleCapacity G = shannonCapacity G

theorem meiburgSccReversibleCapacityEqShannonGeneral_proved :
    MeiburgSccReversibleCapacityEqShannonGeneral := by
  intro k _ G
  exact meiburg_reversibleCapacity_eq_shannonCapacity G

/-- **Exact Equality `Θ_REV(G) = Θ(G)` on All Finite Vertex-Transitive Graphs (Meiburg 2025, Section 5)**:
For every `k ≥ 1` and every vertex-transitive simple graph `G` on `Fin k`, both its Section 3
strongly connected normal-form reversible capacity `sccReversibleCapacity G` and its Section 5
unrestricted reversible capacity `reversibleCapacity G` equal `shannonCapacity G`. -/
def MeiburgReversibleCapacityEqShannonVertexTransitive : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    IsVertexTransitive G →
      sccReversibleCapacity G = shannonCapacity G ∧
        reversibleCapacity G = shannonCapacity G

theorem meiburgReversibleCapacityEqShannonVertexTransitive_proved :
    MeiburgReversibleCapacityEqShannonVertexTransitive := by
  intro k _ G hvt
  exact meiburg_reversibleCapacity_eq_shannonCapacity_vertexTransitive hvt

/-- **Unbounded Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values of Meiburg's Unmixed Section 6.2 Forward-Closed NPO (2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional bipartite
tensor-product supremum equals `1`, whereas `attainedFockNPO (Fin k) g₀ P` attains exact maximum
real right eigenvalues `k^{P / (2(P + 1))} → √k` on `ℓ²(List (Fin k) × List (Fin k))` under the
unmixed Section 6.4.1 / Appendix B transition constraints, establishing
`√k ≤ meiburgForwardCommutingValue K_k` (refuting Meiburg's Section 6.5 finite-dimensional
convergence assertion under the unmixed constraints). -/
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
Commuting/Tensor Values of Meiburg's Unmixed Algorithm-1 Backwards-Closed NPO (2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional bipartite
tensor-product supremum equals `1`, whereas `attainedFockNPO (Fin k) g₀ P` attains exact maximum
real right eigenvalues `k^{P / (2(P + 1))} → √k` on `ℓ²(List (Fin k) × List (Fin k))` under the
unmixed Section 6.4.1 / Appendix B transition constraints, establishing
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


/-- **Exact Commuting-Operator Value `= |V|` on Every Nonempty Finite Simple Graph Under the
Unmixed Section 6.4.1 / Appendix B NPO Model (Meiburg 2025, Sections 6.2–6.5)**:
For every `k ≥ 1` and every simple graph `G` on `Fin k`, both the Section 6.2 forward-closed
commuting-operator value `meiburgForwardCommutingValue G` and the Algorithm-1 backwards-closed
commuting-operator value `meiburgBackwardCommutingValue G` under the unmixed partial-isometry
transition constraints equal `k` (independent of the edge set of `G`), witnessed for `k = 1` by the
`1`-dimensional finite-dimensional model (`one_mem_finiteTensorScoreSets`) and for `k ≥ 2` by
`attainedFifoNPO` (`F = 1`) attaining exact maximum real right eigenvalues `k^{P / (P + 1)} → k` on
`ℓ²(FifoState (Fin k))`. -/
def MeiburgUnmixedCommutingValueEqCardAllGraphs : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    meiburgForwardCommutingValue G = (k : ℝ) ∧
      meiburgBackwardCommutingValue G = (k : ℝ)

theorem meiburgUnmixedCommutingValueEqCardAllGraphs_proved :
    MeiburgUnmixedCommutingValueEqCardAllGraphs := by
  intro k _ G
  simpa [Fintype.card_fin] using
    And.intro (meiburgForwardCommutingValue_eq_card G)
      (meiburgBackwardCommutingValue_eq_card G)

/-- **Refutation of Meiburg's Conjecture 1 Under the Unmixed Section 6.4.1 / Appendix B NPO Model
and Three-Tier Separation (`1 < √k < k`) (Meiburg 2025, Section 6.5, Conjecture 1)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, under the unmixed Section 6.4.1 /
Appendix B partial-isometry transition constraints, the finite-dimensional tensor-product supremum
equals `1`, the unrestricted (infinite-dimensional) spatial tensor-product supremum equals `√k`, and
the commuting-operator supremum equals `k`, establishing strict three-tier separation `1 < √k < k`
even when infinite-dimensional spatial tensor-product Hilbert spaces are allowed (while Conjecture 1
under the literal Section 6.2 mixed-positivity inequality remains open). -/
def MeiburgUnmixedConjecture1SpatialVsCommutingRefuted : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) = Real.sqrt (k : ℝ) ∧
      meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) = (k : ℝ) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgForwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedConjecture1SpatialVsCommutingRefuted_proved :
    MeiburgUnmixedConjecture1SpatialVsCommutingRefuted := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_conjecture1_spatial_vs_commuting_refuted (V := Fin k) hcard with
    ⟨hfin, hspat, hcommF, _, hlt1, hlt2⟩
  exact ⟨hfin, by simpa [Fintype.card_fin] using hspat,
    by simpa [Fintype.card_fin] using hcommF, hlt1, hlt2⟩

/-- **Universal Finite-Dimensional Quantum Tensor-Product Collapse to Classical `α(G)` Under the
Literal Section 6.2 Mixed-Positivity NPO Model (Meiburg 2025, Section 6.2)**:
For every `k ≥ 1` and every simple graph `G` on `Fin k`, across **all** finite bipartite Hilbert
spaces `ℂ^{d_A} ⊗ ℂ^{d_B}` (`d_A, d_B : ℕ`) and **all** quantum operator assignments
(`A_g, B_h, S, D, F`), both the Section 6.2 forward-closed finite-dimensional quantum
tensor-product supremum `meiburgLiteralForwardFiniteTensorValue G` and the Algorithm-1
backwards-closed supremum `meiburgLiteralBackwardFiniteTensorValue G` under `0 ≤ U_{g,0} U_{0,g}† ≤ 1`
equal `(G.indepNum : ℝ)` (`= α(G)`). -/
def MeiburgLiteralFiniteTensorValueEqIndepNumAllGraphs : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    meiburgLiteralForwardFiniteTensorValue G = (G.indepNum : ℝ) ∧
      meiburgLiteralBackwardFiniteTensorValue G = (G.indepNum : ℝ)

theorem meiburgLiteralFiniteTensorValueEqIndepNumAllGraphs_proved :
    MeiburgLiteralFiniteTensorValueEqIndepNumAllGraphs := by
  intro k _ G
  exact ⟨meiburgLiteralForwardFiniteTensorValue_eq_indepNum G,
    meiburgLiteralBackwardFiniteTensorValue_eq_indepNum G⟩

/-- **Exact Unrestricted Infinite-Dimensional Spatial Tensor-Product Collapse `= 1` on Complete
Graphs Under the Literal Section 6.2 Mixed-Positivity NPO Model (Meiburg 2025, Section 6.2)**:
For every `k ≥ 1`, on `K_k = (⊤ : SimpleGraph (Fin k))`, both finite-dimensional quantum
tensor-product suprema and both unrestricted (infinite-dimensional) spatial tensor-product suprema
under `0 ≤ U_{g,0} U_{0,g}† ≤ 1` equal `1`, eliminating the `1 < √k` complete-graph spatial
tensor-product gap present under the unmixed Section 6.4.1 / Appendix B formulation (while
infinite-dimensional spatial tensor-product values on non-complete graphs and general non-tensor
commuting-operator values under literal Section 6.2 remain open). -/
def MeiburgLiteralCompleteGraphSpatialTensorEqOne : Prop :=
  ∀ (k : ℕ) [NeZero k],
    meiburgLiteralForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      meiburgLiteralBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      meiburgLiteralBackwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) = 1

theorem meiburgLiteralCompleteGraphSpatialTensorEqOne_proved :
    MeiburgLiteralCompleteGraphSpatialTensorEqOne := by
  intro k _
  have hspatialF : meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) = 1 :=
    meiburgLiteralForwardSpatialTensorValue_top_eq_one
  have hspatialB : meiburgLiteralBackwardSpatialTensorValue (⊤ : SimpleGraph (Fin k)) = 1 :=
    meiburgLiteralBackwardSpatialTensorValue_top_eq_one
  have hfinF : meiburgLiteralForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := meiburgLiteralForwardFiniteTensorValue_le_indepNum (⊤ : SimpleGraph (Fin k))
      have hlo := indepNum_le_meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph (Fin k))
      linarith
    · rcases (⊤ : SimpleGraph (Fin k)).exists_isNIndepSet_indepNum with ⟨s, _, _⟩
      have hpos : 1 ≤ (⊤ : SimpleGraph (Fin k)).indepNum := by
        let g₀ : Fin k := 0
        have hind : (⊤ : SimpleGraph (Fin k)).IsIndepSet (({g₀} : Finset (Fin k)) : Set (Fin k)) := by
          intro x hx y hy hne
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact False.elim (hne (hx.trans hy.symm))
        simpa using hind.card_le_indepNum
      rw [meiburgLiteralForwardFiniteTensorValue_eq_indepNum]
      exact_mod_cast hpos
  have hfinB : meiburgLiteralBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 := by
    rw [← meiburgLiteralForwardFiniteTensorValue_eq_backward, hfinF]
  exact ⟨hfinF, hfinB, hspatialF, hspatialB⟩

end TruthMines.ShannonCapacityComputability
