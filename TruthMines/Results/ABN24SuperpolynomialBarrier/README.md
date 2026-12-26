# Super-Polynomial Energy-Density Barrier for `ABN24` Tensor-Network Circuit-to-Hamiltonian Soundness

## Problem and Literature Context

- **Primary External Open Question:** Anurag Anshu, Nikolas P. Breuckmann, and Quynh T. Nguyen, *Circuit-to-Hamiltonian from tensor networks and fault tolerance* (STOC 2024, [`arXiv:2309.16475v2`](https://arxiv.org/abs/2309.16475)), Section 1 (pp. 2–3) and Section 8, first open question (pp. 38–39).
- **Recent Literature Role Toward Quantum PCP:** Nikolas P. Breuckmann, Louis Golowich, and Umesh Vazirani, *Fault-Tolerant Quantum Computation with Adversarial Errors* (FOCS 2026, [`arXiv:2608.16857v2`](https://arxiv.org/abs/2608.16857)), Section 1.2 (pp. 5–6), establishes adversarial quantum fault tolerance against `N^{1 - o(1)}` errors per timestep and explicitly identifies `ABN24`'s `1 / poly(D)` spectral soundness conjecture for `H_parent` as the main remaining missing piece toward quantum PCPs with sub-polynomial promise gap `≥ 1 / N^{o(1)}`.

In `ABN24` Theorem 4.3 (p. 13), for circuits of depth `D = O(log n)` and inverse-polynomial injectivity parameter `δ = O(D^{-0.51})`, every state of energy density at most `δ^{200 D} / (D + 1)` with respect to `H_parent = H_in + H_prop` has output marginal `1/10`-close in trace distance to a `400 δ² D`-noisy mixed state in the Definition 4.2 coherent-superposition adversarial hull `adv_{400 δ² D}(W)`. `ABN24` Section 8 asks whether spectral soundness holds at *some* inverse-polynomial energy density `1 / poly(D)` (in particular when the Section 8 high-Pauli-weight penalty `H^low` is adjoined so low-energy states have small bulk Pauli-error density, isolating robust teleportation of `H_in` across depth `D` as the sole remaining step).

## Main Result (`Claim.abn24_superpolynomial_soundness_barrier`)

We resolve `ABN24`'s `1 / poly(D)` spectral soundness question negatively across **all** candidate inverse-polynomial energy-density thresholds simultaneously.

Specifically, for every admissible inverse-polynomial injectivity schedule `0 < δ(D) ≤ C₀ · D^{-κ}` with `κ > 1/2` (covering `ABN24` Theorem 4.3's `κ = 0.51`), every adversarial noise constant `K_adv > 0` (covering `K_adv = 400`), and every candidate inverse-polynomial energy-density threshold `c₁ · D^{-c}` (`c₁ > 0, c > 0`), for all sufficiently large circuit depths `D`, on `n = 2^D` wires (`D = log₂ n` and all `a = n` inputs initialized to `|0⟩`), we construct:

1. A non-degenerate depth-`D` circuit `W` where every layer partitions all `n` wires into `n / 2` disjoint 2-qubit unitary gates (`IsWirePartitionLayer`) and the final layer is the identity (`W_{D-1} = I`, `ABN24` Remark 4.9), together with its exact zero-energy frustration-free ground state `|Ψ_gs⟩`; and
2. An explicit **Signed-Syndrome Metastable Logical-Flip State** `|Ψ⟩` achieving:
   - **Super-polynomial energy-density collapse:** `0 ≤ ⟨Ψ | H_parent | Ψ⟩` and `⟨Ψ | H_parent | Ψ⟩ / m_terms < c₁ · D^{-c}` (decaying as `D^{-Θ(log D)} = D^{-ω(1)}`);
   - **Exact bulk Bell-weight indistinguishability (`H^low` invariance):** `⟨Ψ | H^low | Ψ⟩ = ⟨Ψ_gs | H^low | Ψ_gs⟩` identically for **every** choice of shifted-EPR regions and weight threshold `τ`; and
   - **Macroscopic trace-distance failure against `adv_{K_adv · δ(D)^2 · D}(W)`:** `traceDistance ψ_out ρ > 9 / 10` for every `(K_adv · δ(D)^2 · D)`-noisy mixed state `ρ` in Exact Definition 4.2 `IsABN24NoisyMixed`.

Consequently, Theorem 4.3's super-polynomial energy-density regime cannot be improved to any `1 / poly(D)` threshold even after adjoining `ABN24` Section 8's `H^low` terms.

## Proof Architecture

1. **Rotated Clifford Block Decomposition (`RotatedBellBasis.lean`):** In `ABN24`'s rotated unitary frame `V = ∑_{P⃗} |Φ_{P⃗}⟩⟨Φ_{P⃗}| ⊗ W_{P⃗}`, `V† H_in V` acts diagonally on the rotated computational basis `|x_rot⟩` while coupling `p_{0, j} ↔ p_{0, j} · Z_j` with sign `(-1)^{(x_rot)_j}`, every bulk Clifford propagation term `V† h_U^{(ℓ)} V` (`ℓ < D - 1`) acts trivially on `|x_rot⟩` and annihilates each forward-propagated syndrome coset `∑_{p⃗ ∈ C_J} δ^{|p⃗|} |Φ_{p⃗}⟩` individually, and every final-layer identity check `V† h_g^{(D-1)} V` acts solely on the layer-`(D - 1)` Bell pairs of gate `g`.
2. **Exact Space-Time Syndrome Pebbling Barrier on Dyadic `CNOT` Fanout Trees (`TreePebblingBarrier.lean`):** On a height-`k` binary `CNOT` fanout tree (`m = 2^k` wires) preceded by a root Hadamard layer and padded to depth `D`, the symmetrized minimum space-time fault weight `μ_k(y) = min(g_0(y), g_0(y ⊕ 1^m))` is subadditive (`μ_k(a ⊕ b) ≤ μ_k(a) + μ_k(b)`) and forces every sibling-pair walk from `0^m` to `1^m` to cross `μ_k ≥ ⌊k / 2⌋`. Partitioning low-weight connected components into `{K, 1^m ⊕ K}` pairs produces an antisymmetric sign `τ(y ⊕ 1^m) = -τ(y)` that is locally constant across all final-layer gates whenever the bulk fault count is below `⌊(k - 2) / 4⌋`.
3. **Sub-Block Parallelization at Scale `m(D) = 2^{k(D)}` (`MetastableFlipEnergy.lean`, `AdversarialTraceSeparation.lean`, `Solution.lean`):** Setting `k(D) = ⌊((2κ - 1) / 4) log₂ D⌋` (`m(D) ≤ D^{(2κ - 1)/4}`) and tiling `R = 2^{D - k(D)}` parallel disjoint blocks on `n = R · m(D) = 2^D` wires yields `(3 m(D) D δ(D)^2)^{Θ(k(D))} = D^{-Θ(log D)} < c₁ · D^{-c}` while ensuring `(K_adv · δ(D)^2 · D) · m(D) → 0`, so every coherent faulted basis vector in `adv_{K_adv · δ(D)^2 · D}(W)` leaves `> 99%` of the `R` blocks untouched in `|GHZ_+⟩`—annihilated identically by the majority `|GHZ_-⟩` test projector `P_test`—whereas `Tr(P_test ψ_out) > 9 / 10`.
