import TruthMines.ShannonCapacityComputability.FifoCommutingValue
import TruthMines.ShannonCapacityComputability.LiteralMixedCondition
import TruthMines.ShannonCapacityComputability.LiteralMixedCollapse
import TruthMines.ShannonCapacityComputability.StronglyConnectedReversible
import TruthMines.ShannonCapacityComputability.GeneralReversibleCapacity

/-!
# Meiburg's Reversible-Automaton Capacity Equality, Unmixed Quantum NPO Separations, and Literal Section 6.2 Quantum Tensor-Product Collapse

Main entry point for `TruthMines.ShannonCapacityComputability`, establishing four machine-checked
results on the quantum and finite-automaton graph-capacity formulations of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`):

### 1. Exact Equality `Θ_REV(G) = Θ(G)` on Every Nonempty Finite Simple Graph (`GeneralReversibleCapacity.lean`, `PermutationConfig.lean`, `ReversibleCapacity.lean`, `StronglyConnectedReversible.lean`)

In Section 5 and Appendix A of `arXiv:2403.10985v1`, Meiburg introduces the reversible-automaton
zero-error capacity `Θ_REV(G)` (the supremum of language growth rates `limsup_{n → ∞} |L(n)|^{1/n}`
over finite reversible partial DFAs — `0`–`1` subpermutation transition matrices, Definition 5.1 —
recognizing distinguishable zero-error languages on `G`), proves the general lower bound
`Θ_REV(G) ≥ Θ(G)^{log |G| / (log |G| + log Θ(G))}` (Section 5.1, Theorem 10) together with
`Θ_REV(C_5) = √5` (Appendix A, Theorem 14) and `Θ_REV(C_7) ≥ √10` (Appendix A, Theorem 15), and
poses the question *"whether reversible regular languages achieve the full Shannon capacity"*:

* **`sccReversibleCapacity_eq_shannonCapacity`**, **`reversibleCapacity_eq_shannonCapacity`**, and
  **`meiburg_reversibleCapacity_eq_shannonCapacity`** (`GeneralReversibleCapacity.lean`):
  For **every** nonempty finite simple graph `G` (without assuming vertex-transitivity),
  `sccReversibleCapacity G = reversibleCapacity G = shannonCapacity G`, under **both** the
  unrestricted Section 2 / Section 5 operational definition (`reversibleCapacity G`) **and**
  Meiburg's Section 3 normal form (`sccReversibleCapacity G`, strongly connected reversible partial
  DFAs per Section 3.1 Theorem 4 with single accepting state `accept = {init}` per Section 3.2
  Theorem 6 satisfying the declarative backwards-reachability condition of Section 3.3 Algorithm 1).
  This upgrades Meiburg's Section 5.1 Theorem 10 lower bound to exact equality `Θ_REV(G) = Θ(G)`
  across all nonempty finite simple graphs via symmetric-group `S_{m r}` coordinate-interleaving
  continuation configurations (`PermutationConfig.lean`, whose closed-form integer multiplicities
  collapse `r`-fold block congestion from exponential to polynomial in `r = 2 ^ s`) paired with an
  `O(s)`-step binary-tree reset funnel and minimal sink-SCC trimming.
* **`reversibleCapacity_eq_shannonCapacity_of_isVertexTransitive`**,
  **`sccReversibleCapacity_eq_shannonCapacity_of_isVertexTransitive`**, and
  **`meiburg_reversibleCapacity_eq_shannonCapacity_vertexTransitive`** (`ReversibleCapacity.lean`,
  `StronglyConnectedReversible.lean`):
  On vertex-transitive graphs (`IsVertexTransitive G`), for each `m`-step independent set `S`,
  rate `|S|^{1/m}` is achieved directly at fixed period `m` without coordinate-interleaving or
  funnel steps via `m - 1` coset-stabilizer automorphism-carry slots (whose supremum over `m`
  equals `Θ(G)`).

### 2. Finite-Dimensional vs. Infinite-Dimensional Separation Under the Unmixed §6.4.1 / Appendix-B NPO Formulation (`FiniteTensorSoundness.lean`, `FockSpaceCounterexample.lean`, `LiteralMixedCondition.lean`)

In Section 6.5 of `arXiv:2403.10985v1`, Meiburg proposes computing the zero-error Shannon capacity
`Θ(G)` by pairing finite-dimensional tensor-product search from below with sum-of-squares (SOS)
commuting-operator upper bounds from above along the §5.1 Theorem-11 graph-join sequence `G + K_m`
(`Θ(G + K_m) = Θ(G)`), relying on the assertion that *"searching through finite-dimensional values
converges to the tensor-product value from below"* (where the §6.4.2 minimal-invariant-subspace
soundness argument implicitly relies on finite dimensionality):

1. **`meiburg_unmixed_finiteTensor_commuting_gap_forward`** &
   **`meiburg_unmixed_finiteTensor_commuting_gap_backward`**:
   For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `⊤ : SimpleGraph V`
   (where `shannonCapacity ⊤ = 1`), the finite-dimensional bipartite tensor-product supremum over
   all `ℂ^{d_A} ⊗ ℂ^{d_B}` (`d_A, d_B : ℕ`) equals `1`, whereas for every `P : ℕ` the masked
   spatial-tensor shift `attainedFockNPO V g₀ P` on `ℓ²(List V × List V) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)`
   **attains exact maximum real right eigenvalue** `Λ_P = |V|^{P / (2(P + 1))}` (`HasMaxRightEigenvalue`
   and `HasMaxHermitianSqEigenvalue`, under both §6.2 forward closure `IsMeiburgForwardNPO` and
   §4.3 Algorithm-1 backwards closure `IsMeiburgBackwardNPO`). Taking `sSup` over `P : ℕ` yields
   `√|V| ≤ value ≤ |V|` for the commuting-operator suprema (quantified over complex Hilbert spaces
   `H : Type` in universe `0`). This directly refutes the §6.5 finite-dimensional convergence
   assertion, shows that the §6.4.2 minimal-invariant-subspace soundness argument does not extend to
   infinite-dimensional spatial tensor-product models, and breaks the proposed §6.5 two-sided
   finite-dimensional + SOS scheme under the unmixed §6.4.1 / Appendix-B constraints.
2. **`meiburg_unmixed_unbounded_finiteTensor_commuting_gap`**:
   For every threshold `M : ℝ`, there exists `k ≥ 2` such that on `K_k = (⊤ : SimpleGraph (Fin k))`,
   both finite-dimensional tensor-product suprema equal `1` while both commuting-operator /
   infinite-dimensional spatial-tensor suprema (over `H : Type` in universe `0`) under the unmixed
   §6.4.1 / Appendix-B constraints strictly exceed `M`.
3. **Why the unmixed §6.4.1 / Appendix-B constraints are the intended transition model
   (`meiburg_section62_literal_mixed_dichotomy`, `LiteralMixedCondition.lean`)**:
   Section 6.2 describes its transition inequality as enforcing isometry, yet literally writes the
   mixed formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`arXiv:2403.10985v1`, §6.2 line 346) instead of the
   unmixed bounds `0 ≤ U_{g,0}† U_{g,0} ≤ 1`, `0 ≤ U_{g,0} U_{g,0}† ≤ 1` used in Section 6.4.1 and
   Appendix B. We prove as model-fidelity support that the literal mixed inequality breaks
   Meiburg's §6.4.1 reversible-DFA completeness theorem: on `C_5` (`α(C_5) = 2 < √5 ≤ Θ(C_5)`),
   Meiburg's Appendix-A 6-state reversible-DFA witness `meiburgC5NPO` is feasible and attains exact
   maximum real right eigenvalue `√5` under the unmixed `IsMeiburgBackwardNPO` constraints, whereas
   it violates `IsLiteralMixedCoreValid` and **every** `k`-state §6.4.1 reversible-DFA embedding
   satisfying the literal §6.2 mixed condition is capped at `≤ 2 < √5`.

### 3. Refutation of Meiburg's Conjecture 1 Under the Unmixed §6.4.1 / Appendix-B NPO Model and Exact Commuting-Operator Value `= |V|` (`SpatialTensorBound.lean`, `FifoCommutingValue.lean`)

In Section 6.5 of `arXiv:2403.10985v1`, Meiburg poses **Conjecture 1**: *"The tensor-product and
commuting operator values of the problem defined in Sections 6.2 and 6.3 are equal."* Under the
unmixed Section 6.4.1 / Appendix B partial-isometry transition constraints (`IsMeiburgForwardNPO`),
we refute Conjecture 1 — even when unrestricted (infinite-dimensional) spatial tensor-product
Hilbert spaces `ℓ²(α × β) ≅ ℓ²(α) ⊗̂ ℓ²(β)` (`α, β : Type*`) are permitted — and determine the
exact commuting-operator value on **every** nonempty finite simple graph `G`:

* **`meiburgForwardSpatialTensorValue_top_eq_sqrt_card`** (`SpatialTensorBound.lean`):
  Via slice-by-slice propagation of forward orthogonality `(A_g ⊗ B_h) ψ = 0` (`g ≠ h`) to
  co-kernel orthogonal support projections `E_g = 1 - (ker A_g).starProjection` and
  `Q_h = 1 - (ker B_h).starProjection` on `ℓ²(α × β)`, every contraction-valid forward-closed
  spatial tensor-product model on `(⊤ : SimpleGraph V)` across arbitrary (finite, countably
  infinite, or uncountable) basis types `α, β : Type*` satisfies `lam ≤ √|V|`, matching
  `attainedFockNPO` and proving `meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = √|V|`.
* **`meiburgForwardCommutingValue_eq_card`**, **`meiburgBackwardCommutingValue_eq_card`**, and
  **`meiburg_unmixed_conjecture1_spatial_vs_commuting_refuted`** (`FifoCommutingValue.lean`):
  For `2 ≤ |V|`, the non-tensor two-sided FIFO matching-queue partial-isometry model
  `attainedFifoNPO V g₀ P` on `ℓ²(FifoState V)` (`F = 1`, showing that the `|V|` value does not
  depend on a nontrivial final-subspace projection) attains exact maximum real right eigenvalue
  `|V|^{P / (P + 1)} → |V|`; combined with the `1`-dimensional finite-dimensional witness
  `one_mem_finiteTensorScoreSets` for `|V| = 1`, this proves `meiburgForwardCommutingValue G = |V|`
  and `meiburgBackwardCommutingValue G = |V|` for **every** nonempty finite simple graph `G`
  (independent of the edge set of `G`). In particular, on every complete graph
  `(⊤ : SimpleGraph V)` with `2 ≤ |V|`,
  `1 = meiburgForwardFiniteTensorValue ⊤ < √|V| = meiburgForwardSpatialTensorValue ⊤ < |V| = meiburgForwardCommutingValue ⊤`.

### 4. Quantum Tensor-Product Collapse Under the Literal §6.2 Mixed-Positivity Formulation (`LiteralMixedCollapse.lean`)

Upgrading `LiteralMixedCondition.lean` from `0`–`1` reversible-DFA embeddings (`U_{g,0} = T_g ⊗ I_k`,
`U_{0,g} = I_k ⊗ T_g`, `D = diag`) to **arbitrary** quantum tensor-product operator models
(`A_g, B_h, S, D, F`), complex polarization on product vectors shows that under
`0 ≤ U_{g,0} U_{0,g}† ≤ 1` and `S * U_{g,0} = U_{0,g} * S` (`S² = 1`), every symbol admits a unit
phase `ω_g ∈ ℂ` (`‖ω_g‖ = 1`) and self-adjoint operators `P_g = star P_g`, `Q_g = star Q_g` such
that `A_g = ω_g • P_g`, `B_g = ω_g • Q_g`, and `0 ≤ P_g ⊗ Q_g ≤ 1` (`‖P_g ⊗ Q_g‖ ≤ 1`), making
Algorithm-1 backwards closure equivalent to §6.2 forward closure across all spatial tensor-product
models (`meiburgLiteralForwardSpatialTensorValue_eq_backward`,
`meiburgLiteralForwardFiniteTensorValue_eq_backward`):

* **Universal finite-dimensional quantum tensor-product collapse to classical `α(G)` on every
  nonempty finite simple graph (`meiburgLiteralForwardFiniteTensorValue_eq_indepNum`,
  `meiburgLiteralBackwardFiniteTensorValue_eq_indepNum`,
  `meiburgLiteralFiniteTensorValues_cycleGraph5_lt_shannonCapacity`)**:
  Via a Schmidt / matrix-rank subspace filtration `rankSub 0 ⊆ rankSub 1 ⊆ ⋯ ⊆ rankSub d_A` on
  `ℂ^{d_A} ⊗ ℂ^{d_B}`, for **every** nonempty finite simple graph `G`, **every** `d_A, d_B : ℕ`, and
  **every** quantum operator assignment (`A_g, B_h, S, D, F`), both forward- and backwards-closed
  literal §6.2 finite-dimensional quantum tensor-product suprema equal `(G.indepNum : ℝ)` (`= α(G)`).
  In particular, on `C_5` both suprema equal `2 < √5 ≤ Θ(C_5)` across all finite dimensions and all
  quantum operator assignments.
* **Exact infinite-dimensional spatial tensor-product collapse `= 1` on complete graphs
  (`meiburgLiteralForwardSpatialTensorValue_top_eq_one`,
  `meiburgLiteralBackwardSpatialTensorValue_top_eq_one`)**:
  On every nonempty complete graph `(⊤ : SimpleGraph V)`, **every** unrestricted (finite, countably
  infinite, or non-separable) spatial tensor-product model on `ℓ²(α × β)` (`α, β : Type*`) under
  either forward or backwards literal §6.2 closure satisfies `lam ≤ 1`, proving
  `meiburgLiteralForwardSpatialTensorValue ⊤ = meiburgLiteralBackwardSpatialTensorValue ⊤ = 1`
  (eliminating the `1 < √|V|` finite- vs. infinite-dimensional spatial tensor-product gap on
  complete graphs under the literal §6.2 mixed condition).

### Explicit Open Scope Boundaries

* **Remaining open questions under the literal §6.2 mixed-positivity formulation:** Unrestricted
  infinite-dimensional spatial tensor-product values on non-complete graphs (e.g. orthogonality
  graphs) and general non-tensor commuting-operator values (and thus Conjecture 1) under the literal
  §6.2 mixed inequality `0 ≤ U_{g,0} U_{0,g}† ≤ 1` remain open.
* **Shannon capacity computability remains open:** Under the unmixed formulation,
  `meiburg_commuting_values_exceed_shannonCapacity` and
  `meiburg_theorem11_join_amplification_diverges` show that the commuting-operator relaxation
  diverges along `G + K_m`; even though `reversibleCapacity G = shannonCapacity G` holds for every
  nonempty finite simple graph `G`, whether `shannonCapacity G` is Turing-computable for general
  finite graphs remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph TruthMines.ShannonCapacitySevenCycle

/-- **Separation Between Finite-Dimensional Tensor and Infinite-Dimensional Commuting/Tensor Values
of Meiburg's Unmixed §6.2 Forward-Closed NPO**:
For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgForwardFiniteTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgForwardCommutingValue K_V ≤ |V|` (witnessed by `attainedFockNPO` attaining exact
maximum real right eigenvalues `|V|^{P / (2(P + 1))} → √|V|` on `ℓ²(List V × List V)`). -/
theorem meiburg_unmixed_finiteTensor_commuting_gap_forward {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    shannonCapacity (⊤ : SimpleGraph V) = 1 ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 ∧
      Real.sqrt (Fintype.card V : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph V) ∧
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcap : shannonCapacity (⊤ : SimpleGraph V) = 1 := shannonCapacity_top
  have hten : meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 :=
    meiburgForwardFiniteTensorValue_top_eq_one
  have hlo : Real.sqrt (Fintype.card V : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph V) :=
    sqrt_card_le_meiburgForwardCommutingValue (⊤ : SimpleGraph V)
  have hhi : meiburgForwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) :=
    meiburgForwardCommutingValue_le_card (⊤ : SimpleGraph V)
  have hgt1 : (1 : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
    have hk1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 1 < Fintype.card V)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_lt_sqrt zero_le_one hk1
  have hlt : meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) <
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) := by
    rw [hten]
    exact lt_of_lt_of_le hgt1 hlo
  exact ⟨hcap, hten, hlo, hhi, hlt⟩

/-- **Separation Between Finite-Dimensional Tensor and Infinite-Dimensional Commuting/Tensor Values
of Meiburg's Unmixed §4.3 Algorithm-1 Backwards-Closed NPO**:
For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgBackwardFiniteTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgBackwardCommutingValue K_V ≤ |V|`. -/
theorem meiburg_unmixed_finiteTensor_commuting_gap_backward {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    shannonCapacity (⊤ : SimpleGraph V) = 1 ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 ∧
      Real.sqrt (Fintype.card V : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ∧
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcap : shannonCapacity (⊤ : SimpleGraph V) = 1 := shannonCapacity_top
  have hten : meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 :=
    meiburgBackwardFiniteTensorValue_top_eq_one
  have hlo : Real.sqrt (Fintype.card V : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph V) :=
    sqrt_card_le_meiburgBackwardCommutingValue (⊤ : SimpleGraph V)
  have hhi : meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) :=
    meiburgBackwardCommutingValue_le_card (⊤ : SimpleGraph V)
  have hgt1 : (1 : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
    have hk1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 1 < Fintype.card V)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_lt_sqrt zero_le_one hk1
  have hlt : meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) <
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) := by
    rw [hten]
    exact lt_of_lt_of_le hgt1 hlo
  exact ⟨hcap, hten, hlo, hhi, hlt⟩

/-- **Unbounded Multiplicative Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values (Unmixed §6.4.1 / Appendix-B Formulation)**:
For every real threshold `M`, there exists `k ≥ 2` such that on `K_k = (⊤ : SimpleGraph (Fin k))`,
both finite-dimensional tensor-product suprema equal `1` while both commuting-operator suprema
under the unmixed §6.4.1 / Appendix-B transition constraints strictly exceed `M`. -/
theorem meiburg_unmixed_unbounded_finiteTensor_commuting_gap (M : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      M < meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      M < meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k)) := by
  let M₀ : ℝ := max 0 M
  let k : ℕ := max 2 (Nat.ceil (M₀ ^ 2) + 1)
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
  rcases meiburg_unmixed_finiteTensor_commuting_gap_forward (V := Fin k) hcard with
    ⟨_, hft, hflo, _, _⟩
  rcases meiburg_unmixed_finiteTensor_commuting_gap_backward (V := Fin k) hcard with
    ⟨_, hbt, hblo, _, _⟩
  have hsq_lt : M₀ ^ 2 < (k : ℝ) := by
    have hk_le : Nat.ceil (M₀ ^ 2) + 1 ≤ k := le_max_right 2 _
    calc
      M₀ ^ 2 ≤ (Nat.ceil (M₀ ^ 2) : ℝ) := Nat.le_ceil _
      _ < ((Nat.ceil (M₀ ^ 2) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
      _ ≤ (k : ℝ) := Nat.cast_le.mpr hk_le
  have hM_lt_sqrt : M < Real.sqrt (Fintype.card (Fin k) : ℝ) := by
    rw [Fintype.card_fin]
    have h0 : 0 ≤ M₀ := le_max_left 0 M
    have hle : M ≤ M₀ := le_max_right 0 M
    have hlt : M₀ < Real.sqrt (k : ℝ) := by
      calc
        M₀ = Real.sqrt (M₀ ^ 2) := (Real.sqrt_sq h0).symm
        _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    exact lt_of_le_of_lt hle hlt
  exact ⟨k, hk2, hft, hbt, lt_of_lt_of_le hM_lt_sqrt hflo, lt_of_lt_of_le hM_lt_sqrt hblo⟩

/-- Corollary of the `√|V|` lower bound: for every nonempty finite graph `G : SimpleGraph V` with
`shannonCapacity G < √|V|`, both commuting-operator NPO values strictly exceed `shannonCapacity G`. -/
theorem meiburg_commuting_values_exceed_shannonCapacity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : shannonCapacity G < Real.sqrt (Fintype.card V : ℝ)) :
    shannonCapacity G < meiburgForwardCommutingValue G ∧
      shannonCapacity G < meiburgBackwardCommutingValue G :=
  ⟨lt_of_lt_of_le hG (sqrt_card_le_meiburgForwardCommutingValue G),
   lt_of_lt_of_le hG (sqrt_card_le_meiburgBackwardCommutingValue G)⟩

/-- Graph join `G + H` on `V ⊕ W` (`arXiv:2403.10985v1`, §5.1 Theorem 11): internal edges follow `G`
and `H`, while every vertex in `V` is adjacent to every vertex in `W`. -/
def graphJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.Adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.Adj w₁ w₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm.symm x y := by
    cases x <;> cases y <;> simp only
    · exact fun h => h.symm
    · exact id
    · exact id
    · exact fun h => h.symm
  loopless.irrefl x := by
    cases x <;> simp

private lemma strongPower_graphJoin_top_adj_of_proj {V W : Type*} (v₀ : V)
    (G : SimpleGraph V) {d : ℕ} {f g : Fin d → V ⊕ W} (hne : f ≠ g)
    (hcoord : ∀ i : Fin d,
      Sum.elim id (fun _ => v₀) (f i) = Sum.elim id (fun _ => v₀) (g i) ∨
        G.Adj (Sum.elim id (fun _ => v₀) (f i)) (Sum.elim id (fun _ => v₀) (g i))) :
    (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).Adj f g := by
  refine ⟨hne, fun i => ?_⟩
  have hi := hcoord i
  cases hfi : f i with
  | inl v₁ =>
      cases hgi : g i with
      | inl v₂ =>
          rw [hfi, hgi] at hi
          dsimp only [Sum.elim_inl, id_eq] at hi
          exact hi.imp (congrArg Sum.inl) id
      | inr w₂ => exact Or.inr trivial
  | inr w₁ =>
      cases hgi : g i with
      | inl v₂ => exact Or.inr trivial
      | inr w₂ =>
          by_cases hw : w₁ = w₂
          · exact Or.inl (congrArg Sum.inr hw)
          · exact Or.inr hw

/-- Joining any nonempty finite graph `G` with a complete graph `⊤ : SimpleGraph W` preserves the
independence number of every strong power `d`. -/
theorem indepNum_strongPower_graphJoin_top {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) (d : ℕ) :
    (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).indepNum =
      (strongPower G d).indepNum := by
  classical
  apply le_antisymm
  · rcases (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).exists_isNIndepSet_indepNum with
      ⟨s, hs, hcard⟩
    rw [← hcard]
    let v₀ : V := Classical.arbitrary V
    let π : (Fin d → V ⊕ W) → (Fin d → V) := fun f i => Sum.elim id (fun _ => v₀) (f i)
    have hinj : Set.InjOn π (s : Set (Fin d → V ⊕ W)) := by
      intro f hf g hg hπ
      by_contra hne
      exact hs hf hg hne
        (strongPower_graphJoin_top_adj_of_proj v₀ G hne fun i => Or.inl (congrFun hπ i))
    have hind : (strongPower G d).IsIndepSet ((s.image π : Finset (Fin d → V)) : Set (Fin d → V)) := by
      rw [Finset.coe_image, isIndepSet_iff]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne hadj
      have hfg_ne : f ≠ g := fun h => hne (congrArg π h)
      exact hs hf hg hfg_ne (strongPower_graphJoin_top_adj_of_proj v₀ G hfg_ne hadj.2)
    calc
      s.card = (s.image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (strongPower G d).indepNum := hind.card_le_indepNum
  · rcases (strongPower G d).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
    rw [← hcard]
    let ι : (Fin d → V) → (Fin d → V ⊕ W) := fun f i => Sum.inl (f i)
    have hinj : Function.Injective ι := fun f g hfg =>
      funext fun i => Sum.inl.inj (congrFun hfg i)
    have hind : (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).IsIndepSet
        ((s.image ι : Finset (Fin d → V ⊕ W)) : Set (Fin d → V ⊕ W)) := by
      rw [Finset.coe_image, isIndepSet_iff]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne hadj
      have hfg_ne : f ≠ g := fun h => hne (congrArg ι h)
      refine hs hf hg hfg_ne ⟨hfg_ne, fun i => ?_⟩
      exact (hadj.2 i).imp Sum.inl.inj id
    calc
      s.card = (s.image ι).card := (Finset.card_image_of_injective s hinj).symm
      _ ≤ (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).indepNum := hind.card_le_indepNum

/-- Joining any nonempty finite graph `G` with a complete graph preserves Shannon capacity:
`Θ(G + K_W) = Θ(G)` (`arXiv:2403.10985v1`, §5.1 Theorem 11). -/
theorem shannonCapacity_graphJoin_top {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) :
    shannonCapacity (graphJoin G (⊤ : SimpleGraph W)) = shannonCapacity G := by
  unfold shannonCapacity
  congr 1
  funext n
  rw [indepNum_strongPower_graphJoin_top]

/-- Corollary of the `√|V|` lower bound along Meiburg's §5.1 Theorem-11 graph-join sequence:
for every nonempty finite graph `G : SimpleGraph V` and every `m : ℕ`, the graph join
`G_m = graphJoin G (⊤ : SimpleGraph (Fin m))` (`G + K_m`) satisfies
`shannonCapacity G_m = shannonCapacity G`, whereas both commuting-operator NPO values satisfy
`√(|V| + m) ≤ value` (hence diverge to `+∞` as `m → ∞` rather than converging to `Θ(G)`). -/
theorem meiburg_theorem11_join_amplification_diverges {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) :
    let Gm := graphJoin G (⊤ : SimpleGraph (Fin m))
    shannonCapacity Gm = shannonCapacity G ∧
      Real.sqrt ((Fintype.card V : ℝ) + (m : ℝ)) ≤ meiburgForwardCommutingValue Gm ∧
      Real.sqrt ((Fintype.card V : ℝ) + (m : ℝ)) ≤ meiburgBackwardCommutingValue Gm := by
  let Gm := graphJoin G (⊤ : SimpleGraph (Fin m))
  have hcard : (Fintype.card (V ⊕ Fin m) : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) := by
    simp [Fintype.card_sum, Fintype.card_fin]
  refine ⟨shannonCapacity_graphJoin_top G, ?_, ?_⟩
  · simpa [hcard] using sqrt_card_le_meiburgForwardCommutingValue Gm
  · simpa [hcard] using sqrt_card_le_meiburgBackwardCommutingValue Gm

/-- **Model-Fidelity Justification: Unmixed §6.4.1 / Appendix-B Transitions vs. Literal §6.2 Mixed
Formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1`** (supporting the unmixed transition choice; whether the
finite-dimensional tensor-product value equals the commuting-operator value under the literal §6.2
mixed inequality remains open):
On `C_5 = SimpleGraph.cycleGraph 5`, Meiburg's Appendix-A 6-state reversible-DFA witness
`meiburgC5NPO` satisfies the unmixed `IsMeiburgBackwardNPO` constraints and attains exact maximum
real right eigenvalue `√5` (`√5 ≤ meiburgBackwardFiniteTensorValue C_5`), whereas it violates
`IsLiteralMixedCoreValid` and every `k`-state §6.4.1 reversible-DFA embedding satisfying the literal
§6.2 mixed condition (under either forward or backwards closure) is capped at `≤ 2 < √5`. -/
theorem meiburg_section62_literal_mixed_dichotomy :
    (IsMeiburgBackwardNPO (SimpleGraph.cycleGraph 5) meiburgC5NPO ∧
      HasMaxHermitianSqEigenvalue (objectiveOp meiburgC5NPO) (Real.sqrt 5) ∧
      Real.sqrt 5 ≤ meiburgBackwardFiniteTensorValue (SimpleGraph.cycleGraph 5) ∧
      ¬ IsLiteralMixedCoreValid (SimpleGraph.cycleGraph 5) meiburgC5NPO) ∧
    (∀ {k : ℕ} (M : ReversiblePartialDFA (Fin 5) k)
      (op : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin k × Fin k))),
      (∀ g : Fin 5, op.U_L g = kronLeft (dfaSubpermOp M g)) →
      (∀ h : Fin 5, op.U_R h = kronRight (dfaSubpermOp M h)) →
      op.D = finMaskCLM (fun p : Fin k × Fin k => p.1 = p.2) →
      (IsMeiburgLiteralForwardNPO (SimpleGraph.cycleGraph 5) op ∨
        IsMeiburgLiteralBackwardNPO (SimpleGraph.cycleGraph 5) op) →
      ∀ {lam : ℝ}, HasHermitianSqEigenvalue (objectiveOp op) lam →
        lam ≤ 2 ∧ lam < Real.sqrt 5 ∧ lam < shannonCapacity (SimpleGraph.cycleGraph 5)) :=
  ⟨⟨meiburgC5NPO_backwardValid, meiburgC5NPO_hasMaxEigenvalue_sqrt5,
    sqrt_five_le_meiburgBackwardFiniteTensorValue_cycleGraph5, meiburgC5NPO_not_literalMixed⟩,
   fun {_} M op hUL hUR hD hvalid {_} hlam =>
     c5_dfaTensor_literalMixed_lt_shannonCapacity M op hUL hUR hD hvalid hlam⟩

/-- **Exact Reversible-Automaton Capacity Equality on All Finite Vertex-Transitive Graphs**
(Meiburg, *IEEE Trans. Inform. Theory* **71**(5), 3305–3316, May 2025, Section 5 & Appendix A):
For every nonempty finite simple vertex-transitive graph `G`, both its Section 3 strongly connected
normal-form reversible capacity `sccReversibleCapacity G` and its unrestricted Section 5 reversible
capacity `reversibleCapacity G` equal its Shannon capacity `shannonCapacity G`. -/
theorem meiburg_reversibleCapacity_eq_shannonCapacity_vertexTransitive
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hvt : IsVertexTransitive G) :
    sccReversibleCapacity G = shannonCapacity G ∧
      reversibleCapacity G = shannonCapacity G :=
  ⟨sccReversibleCapacity_eq_shannonCapacity_of_isVertexTransitive hvt,
   reversibleCapacity_eq_shannonCapacity_of_isVertexTransitive hvt⟩

/-- **Quantum Tensor-Product Collapse Under Meiburg's Literal §6.2 Mixed-Positivity Formulation**:
For every nonempty finite simple graph `G : SimpleGraph V`, both forward- and backwards-closed
literal §6.2 finite-dimensional quantum tensor-product suprema across all `ℂ^{d_A} ⊗ ℂ^{d_B}`
(`d_A, d_B : ℕ`) and all quantum operator assignments equal `(G.indepNum : ℝ)` (`= α(G)`), while on
complete graphs `(⊤ : SimpleGraph V)` both unrestricted (infinite-dimensional) spatial
tensor-product suprema also collapse to `1`. (Infinite-dimensional spatial tensor-product values on
non-complete graphs and general non-tensor commuting-operator values under literal §6.2 remain
open.) -/
theorem meiburg_literalMixed_quantum_tensor_collapse
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    meiburgLiteralForwardFiniteTensorValue G = (G.indepNum : ℝ) ∧
      meiburgLiteralBackwardFiniteTensorValue G = (G.indepNum : ℝ) ∧
      meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph V) = 1 ∧
      meiburgLiteralBackwardSpatialTensorValue (⊤ : SimpleGraph V) = 1 :=
  ⟨meiburgLiteralForwardFiniteTensorValue_eq_indepNum G,
   meiburgLiteralBackwardFiniteTensorValue_eq_indepNum G,
   meiburgLiteralForwardSpatialTensorValue_top_eq_one,
   meiburgLiteralBackwardSpatialTensorValue_top_eq_one⟩

end TruthMines.ShannonCapacityComputability
