# Witness-Preserving Uniform Quantum PCP Strong Error Reduction

This package (`TruthMines.Results.StrongErrorReductionQPCP`) formalizes a deterministic polynomial-time verifier-to-verifier compiler achieving **witness-preserving strong error reduction** and **de-adaptivization** for polynomial-time uniform constant-query quantum probabilistically checkable proof (`QPCP`) systems over the fixed finite universal gate set

```text
UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli},
```

resolving the witness-preserving de-adaptivized strong error reduction question at the intersection of Buhrman, Helsen, and Weggemans ([`arXiv:2403.04841v3`](https://arxiv.org/abs/2403.04841), *Quantum* **9**, 1791, 2025), Weggemans's PhD thesis (*Quantum versus classical resources in computational complexity*, Universiteit van Amsterdam, 2025, Chapters 6–7, pp. 137, 165), and Weggemans, Folkertsma, and Cade ([`arXiv:2302.11578`](https://arxiv.org/abs/2302.11578), Section 6.1.1).

## Headline Theorem and Mathematical Delta

| Claim in `Statement.lean` | Primary Literature Baseline | Mathematical Delta Proved Here |
| :--- | :--- | :--- |
| `Claim.uniform_qpcp_witness_preserving_strong_error_reduction` | **Buhrman–Helsen–Weggemans (2025)** ([`arXiv:2403.04841v3`](https://arxiv.org/abs/2403.04841), Definitions 4/4a/5/5a pp. 12–13, Lemma 2 p. 13, Claim 1 p. 14 & App. A pp. 48–50, Protocol 3 & Theorem 3 & Remark 3 pp. 30–31):<br>• `Lemma 2` + `Remark 3` amplifies completeness and soundness exponentially (`1 - 2^{-Ω(R)}` vs. `2^{-Ω(R)}`), **blowing up the quantum proof length from `M` to `R · M` qubits** (restricted to tensor-product proofs until `QMA(2) = QMA` assumptions are invoked).<br>• `Protocol 3` / `Theorem 3` removes adaptivity on an unchanged `M`-qubit proof via internal coherent dummy tomography (`q' = O(q 2^q / (c - s)^2)`), achieving only a **constant completeness-soundness gap** (no simultaneous error reduction).<br>• `Claim 1` upgrades an adaptive verifier to `1 - 2^{-Ω(n)}` near-perfect completeness at `O(1)` query expansion, **increasing soundness toward `1`** rather than amplifying soundness.<br>• **Weggemans–Folkertsma–Cade (2023)** ([`arXiv:2302.11578`](https://arxiv.org/abs/2302.11578), §6.1.1) establishes witness-preserving strong error reduction only for **classical** proofs (`QCPCP`), where non-demolition proof copying avoids quantum disturbance. | Deterministic `FinTM2` polynomial-time compiler `gen ↦ genNA` transforming any `P`-uniform `q`-query adaptive `QPCP` family (`1 ≤ q`, rational brackets `s(x) < c(x)`, target schedules `ε_c(x) = (p_c_err(|x|) + 2)⁻¹` and `ε_s(x) = exp(-(p_s_exp(|x|) + 1))`) into a `P`-uniform **non-adaptive** `QPCP` family on the **exact same witness length** `(genNA x).M = (gen x).M` with duplicate-free in-range queries `(genNA x).ValidDistinctQueriesNA`, query bound<br>`q'(x) ≤ q · (1024 · 2^q / ((c - s)^2 · ε_c) + 2048 · 4^q · (1 + log(1 / ε_s)) / (c - s)^3)`,<br>a **single shared pure honest witness** `|ψ*⟩⟨ψ*|` simultaneously achieving `≥ c_in(x)` on `gen x` and `≥ 1 - ε_c(x)` on `genNA x`, and **universal mixed-state soundness** `≤ ε_s(x)` against arbitrary `M(x)`-qubit states. |

### Uniformity Model and Quantitative Trade-Offs

1. **Per-instance hardcoded-input `P`-uniformity (`BHW25` Remark 1, p. 12):** Following Remark 1 of Buhrman–Helsen–Weggemans (2025), uniformity is formalized in the per-instance circuit-generation model: a deterministic polynomial-time two-stack Turing machine (`FinStackTM2ComputableInPolyTime`) maps each classical instance `x : List Bool` to the explicit gate description of an adaptive or non-adaptive verifier over the fixed finite gate set `UnivGate` via injective `CircuitSym` serializers (`encodeGateAdaptive_injective`, `encodeGateNonAdaptive_injective`), with instance-dependent classical parameters hardcoded into the synthesized circuit.
2. **Polynomial completeness error vs. exponential soundness error:** Under witness preservation `(genNA x).M = (gen x).M`, the empirical `R`-sample Hamiltonian `Ĥ(S) = R⁻¹ ∑_{r < R} E_{S_r}` fluctuates by `Θ(1 / √R)` in operator norm around its mean `2^{-q} H₀`, rotating the top eigenvector on `R · q` queried qubits relative to the global top eigenvector of `H₀`. Consequently:
   - **Completeness error decays polynomially** in the query expansion: `1 - c'(x) = ε_c(x) = O(q / q'(x))` (`q'(x) = O_q(1 / ((c - s)^2 ε_c) + log(1 / ε_s) / (c - s)^3)`). In particular, this theorem **does not subsume** `BHW25` Claim 1's `1 - 2^{-Ω(n)}` near-perfect completeness at `O(1)` query expansion (nor exponential completeness amplification achievable classically via sequential majority voting or quantumly via `BHW25` Lemma 2's `R · M`-qubit tensor-product proof expansion).
   - **Soundness error decays exponentially** in the query expansion: `ε_s(x) = exp(-(p_s_exp(|x|) + 1)) = 2^{-Ω(q'(x) / q)}` against **all** `M(x)`-qubit mixed states `ξ'`.
3. **Constant-query (`O(1)`) and Marriott–Watrous sub-`2^{-M(x)}` regimes:**
   - For degree-`0` constant schedules `(p_s_num, p_c_num, p_den, p_c_err, p_s_exp)`, the compiled non-adaptive query count `(genNA x).q'` is bounded by an explicit `|x|`-independent constant `O(1)` on an unchanged `M(x)`-qubit proof.
   - Setting `p_s_exp = pM + C 2` and `p_c_err = C 1` drives universal mixed-state soundness down to `e^{-(pM(|x|) + 3)} ≤ e^{-(M(x) + 3)} < (1/6) · 2^{-M(x)}` while keeping `(genNA x).M = (gen x).M` and `(genNA x).q' ≤ M(x)`. On YES instances, the **witness-free maximally mixed state** `DensityMatrix.uniform (QubitBasis (genNA x).M)` is accepted with probability at least `(1 - 1/3) · 2^{-M(x)} = (2/3) · 2^{-M(x)}`, cleanly separating YES (`≥ (2/3) · 2^{-M(x)}`) from NO (`< (1/6) · 2^{-M(x)}`) without blowing up the `2^{-M(x)}` trace normalization as `R · M`-qubit parallel repetition would.

## Proof Architecture

1. **Operator-Valued Empirical Concentration (`EmpiricalConcentration.lean`)**:
   - Proves a self-contained finite-dimensional **operator Hoeffding / Bernstein / Chernoff concentration bound** via trace-exponential (Golden–Thompson / Lieb convexity bypass using scalar coordinate union bounds in the eigenbasis of the mean Hamiltonian on NO instances, and operator second-moment variance `<ψ*| (Ĥ(S) - μ)² |ψ*>` Chebyshev concentration along the exact top eigenvector `|ψ*>` of `H₀` on YES instances).
   - Establishes `emp_variance_bound`: because `0 ≼ E_ω ≼ I`, the centered operator variance satisfies `∑_ω p_ω (E_ω - μ)² = ∑_ω p_ω E_ω² - μ² ≼ ∑_ω p_ω E_ω = μ`, yielding the linear `1 / ε_c` scaling in `R` (`R_yes = O(2^q / ((c - s)^2 ε_c))`) rather than quadratic `1 / ε_c^2`, alongside the union-over-eigenvalues Chernoff tail across all `2^M` eigenvalues on NO instances (`R_no = O(4^q (M_eff_cancel) → O(4^q log(1 / ε_s) / (c - s)^3))` via local `q' ≤ R q`-qubit block-diagonalization of the empirical Hamiltonian!).
2. **First-Hit Bell Teleportation & Exact Marriott–Watrous Jordan Decomposition (`MarriottWatrousTeleport.lean`)**:
   - Proves the exact `2 × 2` Jordan-subspace invariance of alternating projections `(P₀, P₁)` (`P₀ = |0_anc⟩⟨0_anc| ⊗ I_M`, `P₁ = W_stepᴴ P_good W_step`) in the eigenbasis of the effective operator `H_eff = V₀ᴴ P₁ V₀`: every `2 * N_half`-step measurement record `rec` acts diagonally on the `H_eff`-eigenbasis with exact binomial stay-count weight `Binomial(2 * N_half, λ_i)`, completely avoiding lossy `O(N_half^2)` operator-norm perturbation bounds and saving an `M(x)` factor in query complexity on NO instances.
   - Combines `T`-trial postselection-free first-hit Bell teleportation (`1 - (1 - 2^{-2q})^T ≥ 1 - ε_c / 4`) with exact binomial Chernoff tail bounds (`binom_upper_tail_exp`, `binom_lower_tail_exp`) to prove `strong_error_reduction_analytic_core`.
3. **Gate-Level Deferred-Measurement Circuit Template (`CircuitTemplateStrong.lean`)**:
   - Synthesizes `selectTemplateStrong` (`R = 2^{r₀}` dummy Bell trials + coherent deduplication into `q' = min (R · q) M` distinct proof indices) and `verifyTemplateStrong` (`2 * N_half` alternating coherent Marriott–Watrous steps `W_step · MeasGood · W_step†` and `MeasZero`, reversible stay-bit computation `mwStayComputeCircuit`, quadratic one-hot dynamic-programming popcount `oneHotCountCircuit`, and threshold readout `k_thresh ≤ stayCount`).
4. **Polynomial-Time `FinTM2` Compiler (`UniformCompilerTM.lean`)**:
   - Implements integer bit-length arithmetic (`ceilLog2`), parameter schedules (`strongLogR`, `strongT`, `strongN`, `strongKThresh`), explicit polynomial size envelopes (`polyStrongWorkspace`, `polyStrongGates`), and a verified polynomial-time `FinTM2` transducer (`composeStrongUniformCompilerTM_nonempty`).
5. **Semantic Bridge and Main Proof (`BridgeAndCompiler.lean`, `Solution.lean`)**:
   - Proves `0 ≼ scaledPathEffect D S ≼ I` and `∑_S p_S E_S = 2^{-q} H₀` from stage unitarity (`one_sub_scaledPathEffect_posSemidef`, `meanHam_scaledPathEffect_eq`).
   - Evaluates `mwStepTemplate` on the fixed-selection active subspace to prove `V₀ᴴ P₁ V₀ = empHam (2 ^ r₀) E_trunc S` (`effOp_mwP1M_eq_empHam`), evaluates `naOutcomeOp (compileTemplateStrong ...) J true` across all `(d_valid, rec, wk)` branches (`naOutcomeOp_compileTemplateStrong_true`), proves `compiledAcceptHam_trace_eq_mwBinomFilter`, and discharges `uniform_qpcp_witness_preserving_strong_error_reduction` in `Solution.lean`.

## Modules

- `Statement.lean`: `UnivGate`, `GateAdaptiveVerifier`, `GateNonAdaptiveVerifier`, `CircuitSym` serializers, and `Claim.uniform_qpcp_witness_preserving_strong_error_reduction`.
- `EmpiricalConcentration.lean`: operator variance bound along `|ψ*⟩` and finite-dimensional empirical Hamiltonian concentration.
- `MarriottWatrousTeleport.lean`: exact `2 × 2` Jordan binomial filter identity `marriottWatrous_filter_trace` and `strong_error_reduction_analytic_core`.
- `CircuitTemplateStrong.lean`: `UnivGate`-level deferred-measurement circuit templates `selectTemplateStrong`, `verifyTemplateStrong`, and `compileGateStrong`.
- `UniformCompilerTM.lean`: explicit parameter schedules, polynomial workspace/gate bounds, and `FinTM2` polynomial-time compiler proof.
- `BridgeAndCompiler.lean`: POVM normalization, first-hit Bell-teleportation amplitude identity, `2 * N_half`-step deferred-measurement matrix evaluation, and `compileStrongInstance_correct`.
- `Solution.lean`: public entry point exporting `uniform_qpcp_witness_preserving_strong_error_reduction`.

## Verification

```sh
lake build TruthMines.Results.StrongErrorReductionQPCP.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/StrongErrorReductionQPCP/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```
