# Impossibility of Constant-Unfaithfulness Quantum Hamiltonian Dilution

This package (`TruthMines.Results.HamiltonianDilutionImpossibility`) proves the unconditional
existential impossibility of **constant-unfaithfulness** (`δ > 0`) and **constant-incoherence**
(`ε > 0`) **quantum Hamiltonian dilution** across all polynomial interaction-strength regimes
`J(n) = C_J n^{p_J}` (including `J = O(1)`), answering the constant-unfaithfulness quantum
Hamiltonian dilution open question of Aharonov and Zhou (*Hamiltonian Sparsification and
Gap-Simulation*, *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*,
LIPIcs **124**, pp. 2:1–2:21, [`doi:10.4230/LIPIcs.ITCS.2019.2`](https://doi.org/10.4230/LIPIcs.ITCS.2019.2);
extended version *Hamiltonian Sparsification and Gap-Simulations*,
[`arXiv:1804.11084v2`](https://arxiv.org/abs/1804.11084), §1.2 printed p. 3, §2.1–2.2 pp. 4–7,
§3.2 pp. 8–9, §5 p. 13 / ITCS p. 2:17, and Appendix E pp. 31–32).

## Headline Theorem and Mathematical Delta

| Claim in `Statement.lean` | Primary Literature Baseline | Mathematical Delta Proved Here |
| :--- | :--- | :--- |
| `Claim.impossibility_of_constant_unfaithfulness_quantum_dilution` | **Aharonov–Zhou (ITCS 2019 / `arXiv:1804.11084v2`)**:<br>• **Degree reduction vs. dilution on `H_A`:** For the diagonal classical-code family `H_A` (`M₀(n) = Θ(n²)`), `Theorem 1` proves impossibility of constant-incoherence (`ε > 0`) degree reduction (`r = O(1)`), and `Theorem 4` proves impossibility of `0`-incoherence (`ε = 0`) dilution (`M = o(n²)`), whereas `Proposition 2` constructs an explicit `3`-local incoherent `[2, n - 1, 1]`-diluter for `H_A` at `0`-unfaithfulness (`δ = 0`, `M = n - 1 ≪ Θ(n²)`).<br>• **`0`-unfaithfulness dilution impossibility on `H_B`:** `Theorem 5` proves impossibility of `0`-unfaithfulness (`δ = 0`) dilution for an entangled non-commuting family `H_B`, while explicitly posing constant-unfaithfulness (`δ > 0`) dilution impossibility as an open question (§1.2 p. 3, §3.2 pp. 8–9, §5 p. 13 / ITCS p. 2:17).<br>• **Information-theoretic counting framework (`Lemma 6` & `Appendix E`, pp. 31–32):** Introduces diluter rounding and Rayleigh ground-state perturbation/decoding to argue that if an `n`-qubit family could pack superlinearly many bits of distinguishable ground-state information beyond the `O(M log n)` description complexity of a diluter (assuming bounded encoding complexity), constant-unfaithfulness dilution would fail. | Constructs an unconditional existential spectrally gapped `2`-local `n`-qubit family `H(n)` with:<br>• `M₀(n)` genuine two-site bounded-norm (`‖H_X‖ ≤ 1`) simultaneous-flip interaction terms (`M₀(n) / n → +∞`, `M₀(n) = Θ(n^{3/2} / (log n)^{1/2})`),<br>• unique pure ground state (`IsRankOneProjector (P n)`, zero ground-state energy spread `w_n = 0`), uniform spectral gap `spectralGap (H n).matrix ≥ 1/5`, and exact `M₀(n)`-term self-simulation (`δ = ε = w_sim = 0`),<br>such that for **every** fixed simulator locality `k_sim ≥ 1`, simulator qudit dimension `d_sim ≥ 2`, `(a, D, g)`-localized or `η`-localized isometric encoding `V` (**with arbitrary simulator size `m`, arbitrary ancilla dimension `d_anc ≥ 1`, and no bit-length restriction on `V`**), constant errors `δ ≥ 0` (`δ + 2η < 1`) and `ε ≥ 0` (`ε + 2η < 1`), simulator energy spread `w_sim ∈ [0, 1)`, polynomial strength `J(n) = C_J n^{p_J}`, and `M(n) = o(M₀(n))`, for all `n ≥ n₀` no `k_sim`-local `[r, M(n), J(n)]`-diluter `Hsim` can incoherently or coherently gap-simulate `H(n)`. |

### Scope, Open Regimes, and Relation to Full-Spectrum Sparsification

1. **Attribution to Aharonov–Zhou (`Appendix E` & `Lemma 6`) and two new ingredients:**
   The diluter-quantization and Rayleigh ground-state decoding paradigm originates in Aharonov and
   Zhou (`arXiv:1804.11084v2`, Lemma 6 and Appendix E, pp. 31–32). Making that counting strategy
   unconditional requires overcoming two mathematical obstructions:
   - **Superlinear ground-state packing (`Θ(M₀(n) log n)` bits vs. the `≤ n`-bit diagonal/product
     barrier):** Any diagonal Hamiltonian on `n` qubits has computational-basis eigenstates (`≤ n`
     bits of ground-state identity), and tensor-product states carry `O(n)` bits at constant
     overlap resolution. In `GraphBlock.lean` and `MultiBlockPacking.lean`, each `2s`-qubit block
     couples a single-site diagonal penalty `(1/4) ∑_v |1⟩⟨1|_v` (`+ (1/4) |11⟩⟨11|_e` per active
     edge) with off-diagonal pair-creation/annihilation terms `-(θ / √m₀)(|00⟩⟨11| + |11⟩⟨00|)_e`
     (`θ = 1/10`). First-order perturbation around `|0^{2s}⟩` imprints the chosen bipartite edge
     subset `E ⊆ K_{s,s}` into the `2`-excitation amplitudes of the unique ground state while
     preserving a uniform spectral gap `γ(H) ≥ 1/5`, yielding `2^{Θ(M₀(n) log n)}` pairwise
     near-orthogonal ground states (`|⟨ψ_c | ψ_{c'}⟩| ≤ (1 - c₀)^{⌊(log₂ n)/2⌋}`, `c₀ = 1 / 2000000`).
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
     dilution impossibility for an explicit family (such as Aharonov–Zhou's `H_B`) remains open.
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
   qudits, localized isometric encodings, and high-energy spectrum modifications while requiring preservation
   of the spectral gap and ground-state observables.

## Proof Architecture

1. **Two-Site Pair-Flip Block Hamiltonian, Uniform Gap `1/5`, and Ground-State Sensitivity (`GraphBlock.lean`)**:
   - Defines `graphBlockHam E hE` on `K` qubits (`4 ≤ K`) for any valid `2`-uniform edge set `E`
     with `m₀ = |E|` edges: single-site vertex penalties `(1/4)|1⟩⟨1|_v` assigned via `edgeOwner`
     plus `(1/4)|11⟩⟨11|_e` and off-diagonal pair-flip `-(θ / √m₀)(|00⟩⟨11| + |11⟩⟨00|)_e` (`θ = 1/10`).
   - Proves exact `2`-site support, `HasSimultaneousSiteFlip`, local spectral norm `‖H_e‖ ≤ 1`,
     Perron–Frobenius uniqueness of the ground state (`spectralGap ≥ γBlock = 1/5`), and the
     `2`-excitation amplitude separation bound `‖⟨ψ(E₁) | ψ(E₂)⟩‖ ≤ 1 - cOverlap` (`cOverlap = 1/2000000`)
     whenever `|E₁ Δ E₂| ≥ |E₁| / 4`.
2. **Disjoint-Block Tensor Packing and `2^{Θ(M₀(n) log n)}` Ground-State Code (`MultiBlockPacking.lean`)**:
   - Proves commuting-block spectral gap inheritance and exact tensor-product ground-state structure
     (`disjointBlocksHam_spec`), constructs a constant-relative-distance binary code across
     `k = ⌊log₂ n⌋` disjoint `2s`-qubit bipartite blocks (`hamming_code_exists`), and proves
     `codeHam_spec`, `tendsto_M0_div_n_atTop`, and `codeGroundVec_packing_and_overlap`
     (`2^{(M₀(n) log₂ n)/2048} ≤ |CodeIdx n|`, pairwise overlap `≤ (1 - cOverlap)^{⌊(log₂ n)/2⌋}`).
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
- `GraphBlock.lean`: single-block pair-flip `2`-local Hamiltonian `graphBlockHam`, uniform spectral
  gap `γBlock = 1/5`, and ground-state overlap separation `1 - cOverlap`.
- `MultiBlockPacking.lean`: multi-block tensor lifting, binary Hamming packing code, superlinear
  term count `M0 n`, and `codeGroundVec_packing_and_overlap`.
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
