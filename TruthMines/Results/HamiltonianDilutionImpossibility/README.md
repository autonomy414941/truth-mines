# Impossibility of Constant-Unfaithfulness Quantum Hamiltonian Dilution

This package (`TruthMines.Results.HamiltonianDilutionImpossibility`) proves the unconditional
existential impossibility of **constant-unfaithfulness** (`δ > 0`) and **constant-incoherence**
(`ε > 0`) **quantum Hamiltonian dilution** across all polynomial interaction-strength regimes
`J(n) = C_J n^{p_J}` (including `J = O(1)`), answering the information-theoretic
constant-unfaithfulness and constant-incoherence quantum Hamiltonian dilution open question of
Aharonov and Zhou (*Hamiltonian Sparsification and Gap-Simulation*, *10th Innovations in
Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs **124**, pp. 2:1–2:21,
[`doi:10.4230/LIPIcs.ITCS.2019.2`](https://doi.org/10.4230/LIPIcs.ITCS.2019.2); extended version
*Hamiltonian Sparsification and Gap-Simulations*,
[`arXiv:1804.11084v2`](https://arxiv.org/abs/1804.11084), §1.2 printed p. 3, §2.1–2.2 pp. 4–7,
§3.2 pp. 8–9, §5 p. 13 / ITCS p. 2:17, and Appendix E pp. 31–32).

## Headline Theorem and Mathematical Delta

| Claim in `Statement.lean` | Primary Literature Baseline | Mathematical Delta Proved Here |
| :--- | :--- | :--- |
| `Claim.impossibility_of_constant_unfaithfulness_quantum_dilution` | **Aharonov–Zhou (ITCS 2019 / `arXiv:1804.11084v2`)**:<br>• **Degree reduction vs. dilution:** While `Theorem 1` proves degree-reduction impossibility (for `H_A` at constant incoherence and for the unique-ground-state Dicke family `H_B` at constant unfaithfulness via Hastings–Koma correlation decay), Hastings–Koma does not apply to dilution because a diluter may have unbounded degree and constant graph diameter (§3.2, pp. 8–9).<br>• **Information-theoretic dilution at `0`-incoherence (`Theorem 4`):** On `H_A` (`M₀(n) = Θ(n²)`), `Theorem 4` (ITCS `Theorem 15`) proves information-theoretic dilution impossibility only at `0`-incoherence (or `1/poly(n)` incoherence), whereas `Propositions 2–3` (ITCS `Propositions 17–18`) construct explicit `O(n)`-term diluters for `H_A` at `0`-unfaithfulness (`δ = 0`) and at constant incoherence `ε > 0` with polynomial strength.<br>• **Conditional computational dilution lower bound (`Theorem 5`, Appendix E):** `Theorem 5` (ITCS `Theorem 16`, Appendix E pp. 31–32) proves a conditional *computational* lower bound (`coNP ⊈ NP/poly`) against polynomial-time classical algorithms finding `[r, O(n^{k - ξ}), J]`-diluters for classical `k`-local Hamiltonians at `δ < 1/√2`, `w̃ ≤ 1/2` (under an `O(n^{k - ξ})`-bit encoding-description hypothesis) via a vertex-cover communication reduction using `O(log(M/κ))`-bit term rounding and `Lemma 6` ground-space perturbation; information-theoretically, whenever `n = o(M₀(n))`, every classical diagonal Hamiltonian with `M₀(n)` terms admits a `1`-local `[1, n, γ]`-diluter at `δ = 0`. Information-theoretic dilution impossibility at constant unfaithfulness or constant incoherence is posed as open (§1.2 p. 3, §3.2 pp. 8–9, §5 p. 13 / ITCS p. 2:17). | Constructs an unconditional existential spectrally gapped `2`-local `n`-qubit family `H(n)` with:<br>• `M₀(n)` genuine two-site bounded-norm (`‖H_X‖ ≤ 1`) simultaneous-flip interaction terms (`M₀(n) / n → +∞`, `M₀(n) = Θ(n^{3/2} / (log n)^{1/2})`),<br>• unique pure ground state (`IsRankOneProjector (P n)`, zero ground-state energy spread `w_n = 0`), uniform spectral gap `spectralGap (H n).matrix ≥ 1/5`, and exact `M₀(n)`-term self-simulation (`δ = ε = w_sim = 0`),<br>such that for **every** fixed simulator locality `k_sim ≥ 1`, simulator qudit dimension `d_sim ≥ 2`, `(a, D, g)`-localized or `η`-localized isometric encoding `V` (**with arbitrary simulator size `m`, arbitrary ancilla dimension `d_anc ≥ 1`, and no bit-length restriction on `V`**), constant errors `δ ≥ 0` (`δ + 2η < 1`) and `ε ≥ 0` (`ε + 2η < 1`), simulator energy spread `w_sim ∈ [0, 1)`, polynomial strength `J(n) = C_J n^{p_J}`, and `M(n) = o(M₀(n))`, for all `n ≥ n₀` no `k_sim`-local `[r, M(n), J(n)]`-diluter `Hsim` can incoherently or coherently gap-simulate `H(n)`. |

### Scope, Open Regimes, and Relation to Full-Spectrum Sparsification

1. **Comparison with Aharonov–Zhou's rounding argument (`Appendix E` & `Lemma 6`) and new ingredients:**
   Aharonov and Zhou (`arXiv:1804.11084v2`, Lemma 6 and Appendix E, pp. 31–32) introduced `O(log(M/κ))`-bit
   diluter term rounding and Rayleigh ground-space perturbation for a communication/computational
   reduction on classical diagonal Hamiltonians (which whenever `n = o(M₀(n))` always admit `n`-term existential diluters
   pinning a single computational-basis ground state). Establishing *information-theoretic*
   impossibility requires replacing classical communication hardness with two unconditional
   ingredients:
   - **Superlinear entangled ground-state packing (`Θ(M₀(n) log n) = Θ(n^{3/2} (log n)^{1/2})` bits):**
     Any `n`-qubit diagonal Hamiltonian has computational-basis eigenstates, and even continuous
     single-qubit product-state nets at polynomial precision have metric entropy `O(n log n)` bits.
     In `GraphBlock.lean` and `MultiBlockPacking.lean`, each `K`-qubit block (`K = 2s`) couples
     single-site vertex penalties `(1/4)|1⟩⟨1|_v` (assigned via `edgeOwner`) and `(1/4)|11⟩⟨11|_e`
     with off-diagonal pair-flip terms `-(θBlock / √m₀)(|00⟩⟨11| + |11⟩⟨00|)_e` (`θBlock = 1/200`,
     `m₀ = |E|`). Variational spectral analysis establishes a unique ground state with uniform gap
     `γ(H) ≥ γBlock = 1/5` and imprints each constant-size edge subset `E` into the `2`-excitation
     amplitudes so any two equal-sized valid edge sets `E₁, E₂` (`|E₁| = |E₂|`, `2|E₁ ∩ E₂| ≤ |E₁|`)
     have ground-state overlap at most `1 - cOverlap` (`cOverlap = 1 / 2000000`). Concatenating
     two greedy large-alphabet Hamming-distance codes (`hamming_code_exists` over growing alphabets
     within and across `packK n = ⌊log₂ n⌋` disjoint `2s`-qubit blocks) produces
     `2^{(M₀(n) ⌊log₂ n⌋)/2048}` Hamiltonians whose unique ground states have pairwise overlap at
     most `(1 - cOverlap)^{⌊(log₂ n)/2⌋}`, strictly outgrowing the `O((n + M(n)) log(n J(n)))` covering-net
     capacity (including the `n`-block localized encoding contribution) of `M(n) = o(M₀(n))` diluters at polynomial strength `J(n)` since `M₀(n) / n → +∞`.
   - **Eliminating encoding bit-length assumptions via active-wire restriction and `V_freeᴴ`
     contraction:** An `(a, D, g)`-localized encoding `V_L = U V_block` (`m` simulator qudits,
     arbitrary ancilla dimension `d_anc = (∏_i dA_i) · d_free`) can contain an unquantized
     high-dimensional free-ancilla isometry `V_free` on `m - |⋃_i S_i|` wires, where `m` is
     unbounded. In `DiluterEncodingAndGram.lean`, conjugating `Hsim` by `Uᴴ` restricts all `M`
     lightcone terms and the `n` encoded system blocks `S_i` (`|S_i| ≤ a`) to at most
     `N_act ≤ a n + k_sim g^D M` active wires, trace cyclicity bounds `2 dA_i ≤ d_sim^a` on each
     system block, and `‖V_freeᴴ‖ ≤ 1` contracts out the entire free-ancilla register without
     quantizing `V_free` or bounding `m` or `d_anc`.
2. **Existential nature and open regimes:**
   - The family `H(n) = codeHam n (selectedCode n)` is **existential** (selected via a finite
     geometric union bound `∑_{b=2}^n 2^{-b} ≤ 1/2 < 1` across diagonalization levels `b`), not an
     explicit polynomial-time constructible fixed family; establishing constant-unfaithfulness
     dilution impossibility for an explicit polynomial-time constructible family across bounded and polynomial strengths remains open (note that Aharonov–Zhou's Dicke family `H_B` admits a polynomial-strength history-state simulator via linear-size Dicke-state preparation circuits).
   - The theorem rules out dilution across **arbitrary polynomial interaction strengths**
     `J(n) = C_J n^{p_J}` (including `J = O(1)` at `p_J = 0`). **Superpolynomial interaction
     strengths** `J(n) = n^{ω(1)}` (such as exponential perturbation-gadget scales where
     `log J(n)` exceeds the `Θ(log n)` per-term bit capacity of `CodeIdx n`) remain open.
   - The threshold conditions `δ + 2η < 1` and `ε + 2η < 1` are natural sufficient regimes for
     nontrivial overlap after passing from an `η`-localized encoding `V` to its `(a, D, g)`-localized
     reference `V_L` (`δ' = δ + 2η`). At `η = 0`, `δ = ε = 1` is trivially achievable by a `1`-term
     pure ancilla projector (`P_sim ⊥ Range(V)` gives `‖P_sim - Q P_sim‖ = 1`); exact sharpness of
     the `2η` coefficient for `η > 0` is not claimed.
3. **Distinction from full-spectrum operator sparsification:**
   Recent Hamiltonian sparsification results (such as [`arXiv:2605.02211`](https://arxiv.org/abs/2605.02211),
   *Many Hamiltonians Are Sparsifiable*, May 2026, and [`arXiv:2606.09728`](https://arxiv.org/abs/2606.09728),
   *Quantum Cut Sparsifiers*, October 2026) study full-spectrum additive or multiplicative operator
   approximation on the original `n`-qubit space without ancilla registers or encoded low-energy
   subspaces, whereas Aharonov–Zhou gap-simulation (`Definitions 2–5`) allows arbitrary ancilla
   qudits, localized isometric encodings, and high-energy spectrum modifications while requiring
   preservation of the spectral gap and ground-state observables.

## Proof Architecture

1. **Two-Site Pair-Flip Block Hamiltonian, Variational Gap `1/5`, and Ground-State Sensitivity (`GraphBlock.lean`)**:
   - Defines `graphBlockHam E hE` on `K` qubits for any valid nonempty `2`-uniform edge set `E`
     (`K ≥ 2`, `m₀ = |E|`): single-site vertex penalties `(1/4)|1⟩⟨1|_v` assigned via `edgeOwner`
     plus `(1/4)|11⟩⟨11|_e` and off-diagonal pair-flip `-(θBlock / √m₀)(|00⟩⟨11| + |11⟩⟨00|)_e`
     (`θBlock = 1/200`).
   - Proves exact `2`-site support, `HasSimultaneousSiteFlip`, local spectral norm `‖H_e‖ ≤ 1`,
     variational ground-state uniqueness and spectral gap `spectralGap ≥ γBlock = 1/5`, and the
     `2`-excitation amplitude separation bound `‖⟨ψ(E₁) | ψ(E₂)⟩‖ ≤ 1 - cOverlap`
     (`cOverlap = 1/2000000`) whenever `|E₁| = |E₂|` and `2 |E₁ ∩ E₂| ≤ |E₁|`
     (`graphBlockGroundVec_overlap_le`).
2. **Disjoint-Block Tensor Packing and `2^{Θ(M₀(n) log n)}` Large-Alphabet Ground-State Code (`MultiBlockPacking.lean`)**:
   - Proves commuting-block spectral gap inheritance and exact tensor-product ground-state structure
     (`disjointBlocksHam_spec`), constructs a two-level greedy large-alphabet Hamming-distance code
     over growing alphabets (`hamming_code_exists` combined with `edgeSetOfWord_spec`) across
     `packK n = ⌊log₂ n⌋` disjoint `2s`-qubit bipartite blocks, and proves `codeHam_spec`,
     `tendsto_M0_div_n_atTop`, and `codeGroundVec_packing_and_overlap`
     (`2^{(M₀(n) ⌊log₂ n⌋)/2048} ≤ |CodeIdx n|`, pairwise overlap `≤ (1 - cOverlap)^{⌊(log₂ n)/2⌋}`).
3. **Circuit Lightcones, Active-Register Quantization Net, and Bessel–Selberg Gram Bound (`DiluterEncodingAndGram.lean`)**:
   - Proves `incoherent_of_coherent` (`δ = ε` via `P_sim - Q_full P_sim = (I - Q_full)(P_sim - Q_anc)`),
     `incoherent_localized_of_etaLocalized` (`δ' = δ + 2η`), `circuit_lightcone` (`|Y| ≤ |X| g^D`),
     `quasiGroundspace_perturbed_projector_lower`, `card_le_of_isIsometryMatrix` (`2 dA_i ≤ d_sim^a`),
     `gram_collision_bound` (`K τ₀ ≤ 1 + K η_ov`), and active-register net quantization
     (`DiluterNetType`, `card_diluterNetType_le`, `netDecodedSum_le_one`, `exists_net_point_of_simulates`).
4. **Power-of-`2` Net Counting and Multi-Scale Geometric Diagonalization (`MultiScaleSelection.lean`, `Solution.lean`)**:
   - At each level `b ≥ 2`, bounds every net fiber by `8 b²` via `gram_collision_bound`, bounds
     `(badLevelSet b n).card * 2^b ≤ |CodeIdx n|` for `n ≥ N_level b` via exact `ℕ` power-of-`2`
     estimates, selects `selectedCode n` avoiding all active levels `2 ≤ b ≤ n` via
     `∑_{b=2}^n 2^{-b} ≤ 1/2 < 1`, and proves `impossibility_of_constant_unfaithfulness_quantum_dilution`.

## Modules

- `Statement.lean`: `LocalHamiltonian`, `groundEnergy`, `spectralGap`, `IsQuasiGroundspace`,
  `CoherentGapSimulates`, `IncoherentGapSimulates`, `IsLocalizedEncoding`, `IsEtaLocalizedEncoding`,
  and `Claim.impossibility_of_constant_unfaithfulness_quantum_dilution`.
- `GraphBlock.lean`: single-block pair-flip `2`-local Hamiltonian `graphBlockHam`, variational
  spectral gap `γBlock = 1/5`, and ground-state overlap separation `1 - cOverlap`.
- `MultiBlockPacking.lean`: multi-block tensor lifting, greedy growing-alphabet Hamming packing
  codes, superlinear term count `M0 n`, and `codeGroundVec_packing_and_overlap`.
- `DiluterEncodingAndGram.lean`: gap-simulation reductions, circuit lightcones, Rayleigh
  perturbation, `V_freeᴴ` contraction, `gram_collision_bound`, and `DiluterNetType`.
- `MultiScaleSelection.lean`: level-`b` fiber collision counting, power-of-`2` net bounds, and
  finite geometric union bound (`main_dilution_impossibility`).
- `Solution.lean`: public entry point exporting
  `impossibility_of_constant_unfaithfulness_quantum_dilution`.

## Verification

```sh
lake build TruthMines.Results.HamiltonianDilutionImpossibility.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/HamiltonianDilutionImpossibility/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```