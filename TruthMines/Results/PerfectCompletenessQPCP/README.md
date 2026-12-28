# Constant-Query Uniform Non-Adaptive Simulation and Witness-Preserving Soundness Amplification for Perfect-Completeness Quantum PCPs

## External Open Problem Addressed

In the proof-checking formulation of the Quantum PCP Conjecture
(Aharonov, Arad, and Vidick, *ACM SIGACT News* **44**(2), 47–79 (2013),
[`arXiv:1309.7495`](https://arxiv.org/abs/1309.7495)), Buhrman, Helsen, and Weggemans
(*Quantum* **9**, 1791 (July 11, 2025), [`arXiv:2403.04841v3`](https://arxiv.org/abs/2403.04841),
[`doi:10.22331/q-2025-07-11-1791`](https://doi.org/10.22331/q-2025-07-11-1791)) introduced the
general adaptive quantum PCP model (`Definition 4`, p. 12; `Definition 5`, p. 13) and proved that
constant-query non-adaptive quantum PCPs (`Definition 4a`, p. 12; `Definition 5a`, p. 13) can
simulate adaptive ones with imperfect completeness (`Theorem 3`, pp. 30–31: completeness $2/3$,
soundness $1/3$). Because their reduction learns every matrix entry of the induced $q$-local
Hamiltonian via Hadamard tests (`Theorem 1` / `Algorithm 1`, pp. 20–22), it introduces additive
tomography error $\epsilon > 0$ and failure probability $\delta > 0$, destroying **perfect
completeness** ($c = 1$). In **Section 1.4 (*"Quantum PCPs with perfect completeness"*, p. 9)**,
Buhrman, Helsen, and Weggemans ask:

> *"A major downside of our technique—leveraging the QPCP to local Hamiltonian quantum reduction—is
> that it fails to preserve perfect completeness, which is due to the Hamiltonian being learned only
> up to some small error. It is an open question whether other techniques can be used to obtain
> similar results in the perfect completeness setting, for example whether non-adaptive quantum PCPs
> can simulate adaptive ones when the number of quantum proof queries is only allowed to be
> constant."*

In the next paragraph of **Section 1.4 (*"Strong error reduction"*, p. 9; cf. `Claim 1`, p. 14, and
`Appendix A`, pp. 48–50)**, they separately discuss Marriott–Watrous witness-preserving strong error
reduction for general completeness $c < 1$ (noting that `Claim 1` was established only for already
non-adaptive verifiers). The general $c < 1$ strong-error-reduction question remains outside our
scope: all results in this package hold specifically in the **perfect-completeness ($c = 1$)**
setting, where bypassing Hamiltonian tomography simultaneously gives constant-query non-adaptive
simulation, witness-preserving soundness amplification on a single $M$-qubit witness copy $\xi$, and
exact restoration of the reduced post-execution witness state (`outputWitnessState ξ = ξ`).

## Summary of Main Results and Scope-Qualified Comparison

| Aspect | Buhrman–Helsen–Weggemans (*Quantum* **9**, 1791 (2025), Theorem 3) | `TruthMines.Results.PerfectCompletenessQPCP` (`uniform_adaptive_to_nonadaptive_perfect_completeness` & `compileGateNonAdaptive_simulation`) |
| :--- | :--- | :--- |
| **Completeness regime** | General $0 \le s < c \le 1$, outputting $c' = 2/3, s' = 1/3$ ($c = 1$ is not preserved due to Hadamard-test error $\epsilon, \delta > 0$) | **Restricted to input $c = 1$, preserved exactly ($c' = 1$)** |
| **Non-adaptive query count $q'$** | $O\!\left(\dfrac{q \cdot 16^q}{(c - s)^2}\right)$ drawn uniformly from a subset of index combinations across the $R$-copy $R \cdot M$-qubit register (`Remark 3`) | $\min(R q, M) \le R q = O\!\left(q + \dfrac{q \cdot 2^q}{1 - s} \max\!\left(0, \log \dfrac{1}{s'}\right)\right)$ on a single $M$-qubit register under an $x$-dependent query distribution ($R = \max\!\bigl(1, \lceil \frac{54 \cdot 2^q}{1 - s} \ln \frac{1}{s'} \rceil_+\bigr)$) |
| **Quantum witness register** | $R \cdot M$ qubits via $R$ tensor copies $\xi^{\otimes R}$ (`Lemma 2` weak error reduction) | **Single $M$-qubit witness $\xi$, restored unchanged (`outputWitnessState ξ = ξ`) on $c = 1$ inputs** |
| **Gate set & circuit uniformity** | Length-indexed $V_n$ (on $1^n$, with $n$-qubit input register $\lvert x\rangle$) over any universal gate set | **Per-instance $V_x$ (on $x \in \{0,1\}^*$, cf. `Remark 1`) over `UnivGate` $=\{H, S, S^\dagger, T, T^\dagger, X, Z, \mathrm{CNOT}, \mathrm{Toffoli}\}$ via polynomial-time `TM2` (`[∀ k, Fintype (tm.Γ k)]`)** |

*(Because BHW25 Theorem 3 handles general $c < 1$ and draws queries uniformly from a restricted
subset of index combinations across the $R$-fold repeated $R \cdot M$-qubit witness register
$\xi^{\otimes R}$ (`Remark 3`, p. 31, touching each supposed proof copy once), whereas our compiler
requires $c = 1$, fixes `UnivGate`, acts on a single $M$-qubit witness register, and induces an
input-dependent query distribution, the $2^q$ vs. $16^q$ query bound applies within that $c = 1$,
input-dependent-distribution regime. For nontrivial targets $0 < s' \le 1$, $\max(0, \log(1/s')) = \log(1/s')$,
with the one-round floor $q$ dominating when $s' \ge 1$ or $s' \to 1^-$ and simplifying to
$O\!\left(\frac{q \cdot 2^q}{1 - s} \log \frac{1}{s'}\right)$ for $0 < s' \le 1/2$.)*

### Main Theorems

1. **`uniform_adaptive_to_nonadaptive_perfect_completeness`** ([`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)):
   For every constant query count $q \ge 1$, every soundness $s \in [0, 1)$, every target soundness
   $s' > 0$, and every bitstring promise problem $P : \mathrm{PromiseProblem}\;(\mathrm{List}\;\mathrm{Bool})$,
   $$\mathrm{UniformAdaptiveQPCP1}\;q\;(\lambda \_.\, s)\;P \;\Longrightarrow\; \mathrm{UniformNonAdaptiveQPCP1}\;(\mathrm{amplificationRounds}\;q\;s\;s' \cdot q)\;(\lambda \_.\, s')\;P,$$
   with `Polynomial ℕ` upper bounds in $n = |x|$, injective flat `CircuitSym` serializations
   (`encodeGateAdaptive_injective`, `encodeGateNonAdaptive_injective`), polynomial-time circuit
   generation via `FinStackTM2ComputableInPolyTime` (Mathlib's `Turing.TM2ComputableInPolyTime`
   plus `[∀ k, Fintype (tm.Γ k)]`), exact perfect completeness $c' = 1$, and exact single-copy
   witness restoration `outputWitnessState ξ = ξ`.
2. **`compileGateNonAdaptive_simulation`** ([`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)):
   Instance-level zero-error `UnivGate` compilation theorem for `D_NA := compileGateNonAdaptive R T D`
   ($R \ge 1$, $T \ge 1$, `ValidDistinctQueries D.toVerifier`), establishing:
   - unchanged proof length `D_NA.M = D.M`, query count `D_NA.q' = min (R * q) D.M`, duplicate-free
     in-range simultaneous queries (`ValidDistinctQueriesNA D_NA.toVerifier`), and explicit
     $\{+, *\}$-polynomial gate bounds `* (1 + 7 * totalStageGates D)`;
   - exact perfect completeness and single-copy witness restoration (`acceptProbNA ξ = 1` and
     `outputWitnessState ξ = ξ` whenever `acceptProb ξ = 1`);
   - a **pointwise single-state rejection lower bound** valid for **every** $M$-qubit density matrix
     $\xi$ without assuming uniform soundness across witnesses:
     $$\frac{D.\mathrm{toVerifier}.\mathrm{rejectProb}\;\xi - 8 \cdot 2^q \cdot D.M^q / T}{27 \cdot 2^q} \;\le\; D_{\mathrm{NA}}.\mathrm{toVerifier}.\mathrm{rejectProbNA}\;\xi;$$
   - **multi-round soundness decay**: for every $s \in \mathbb{R}$ satisfying the trial-count
     condition $16 \cdot 2^q \cdot D.M^q \le (1 - s) T$ and universal input soundness
     $(\forall \rho,\; \mathrm{IsDensityMatrix}\;\rho \to D.\mathrm{toVerifier}.\mathrm{acceptProb}\;\rho \le s)$,
     every $M$-qubit density matrix $\xi$ satisfies
     $$D_{\mathrm{NA}}.\mathrm{toVerifier}.\mathrm{acceptProbNA}\;\xi \;\le\; \left(1 - \frac{1 - s}{54 \cdot 2^q}\right)^R.$$
   *(Section 3 of [`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean) also exposes the
   supporting black-box template interface `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`
   for indexed verifier families with arbitrary unitary stages.)*
3. **`adaptiveBasisSwitch_uniformAdaptiveQPCP1` & `adaptiveBasisSwitch_nonvacuity`** ([`AdaptiveWitness.lean`](AdaptiveWitness.lean)):
   Constructs an infinite bitstring promise problem `adaptiveBasisSwitchPromise` (`yes` and `no`
   both infinite) and a polynomial-time `TM2`-generated $2$-query adaptive basis-switching verifier
   family `adaptiveBasisSwitchGateGen` whose second query depends nontrivially on the first queried
   proof qubit across every $x \in \mathrm{yes}$ (following path $(0, 1)$ with probability $1$ on
   $|0^M\rangle$ and $0$ on $|1^M\rangle$), instantiating the main theorems end-to-end.

## Model Fidelity and Scope Relative to BHW25 Definitions 4–5a and Remark 3

1. **Per-instance hardcoded circuits ($x \mapsto V_x$) vs. length-indexed input-register families ($1^n \mapsto V_n$)**:
   BHW25 `Definitions 1, 4, 4a, 5, and 5a` (pp. 10, 12–13) generate one verifier $V_n$ per input
   length $n$ on unary input $1^n$ and initialize an $n$-qubit input register $A$ in $|x\rangle$
   ($x \in \{0,1\}^n$), so the proof size $p_2(n)$ and query count are uniform across all $n$-bit
   inputs. Following BHW25 `Remark 1` (p. 12, *"We will often write $V_x$ to denote the verifier
   with the input $x$ hardcoded"*), `UniformAdaptiveQPCP1` and `UniformNonAdaptiveQPCP1` instead
   require a single polynomial-time `TM2` mapping each bitstring $x : \mathrm{List}\;\mathrm{Bool}$
   to a hardcoded verifier `gen x` whose proof size, workspace width, index width, and gate count
   are bounded by explicit `Polynomial ℕ` functions of $n = |x|$. While `UniformAdaptiveQPCP1`
   permits `(gen x).M` to vary among equal-length inputs up to `pM.eval x.length`,
   `compileGateNonAdaptive` preserves `(genNA x).M = (gen x).M` and sets
   `(genNA x).q' = min (R * q) (gen x).M`, so any input family whose proof size depends only on
   $|x|$ retains a length-determined proof size and query count after compilation.
2. **Fixed exact universal gate set `UnivGate`**:
   BHW25 `Definition 4` (targeted at $c = 2/3, s = 1/3$) allows stage circuits over any universal
   gate set. In the exact $c = 1$ regime (analogous to $\mathrm{QMA}_1$), approximate Solovay–Kitaev
   gate translation introduces nonzero completeness error, so the formalized classes fix the exact
   universal gate set `UnivGate` $= \{H, S, S^\dagger, T, T^\dagger, X, Z, \mathrm{CNOT}, \mathrm{Toffoli}\}$,
   which is closed under exact inversion and zero-error `1`-controlled expansion (`ctrlUnivGate`,
   at most $7$ gates per stage gate using one clean borrowed wire `selCtrlScratchWire`).
3. **Duplicate-free adaptive queries (`ValidDistinctQueries`)**:
   BHW25 `Definition 4` (p. 12) makes the standing assumption that at each adaptive step $t$, the
   probability of measuring an index $i_t$ equal to any previously queried index $i_{t'}$ ($t' < t$)
   is zero, noting that duplicate queries give no extra power and can be avoided when $M \ge q$ by
   redirecting any out-of-range or repeated index to an unqueried index in $\{0, \dots, M - 1\}$
   before accessing the proof. `ValidDistinctQueries` formalizes this standing in-range,
   duplicate-free invariant directly as a hypothesis of `compileGateNonAdaptive_simulation` and
   `UniformAdaptiveQPCP1`.
4. **Input-dependent query distribution vs. BHW25 `Remark 3`**:
   `NonAdaptiveQPCPVerifier` implements `Definition 4a`'s two-phase execution (`selectUnitary`
   acting solely on the verifier workspace with zero proof queries, a single joint PVM measuring an
   in-range duplicate-free $q'$-tuple `ValidDistinctQueriesNA`, and `verifyUnitary` acting only on
   those $q'$ proof qubits). Its induced query distribution depends on $x$ (sampling $R$ independent
   local Bell-pair dummy runs of $V_x$, retaining all $R$ ordered paths in `selPathWire`, and
   reversibly deduplicating and $< M$-padding their union to $q' = \min(R q, M)$ distinct indices)
   on a single $M$-qubit witness register, rather than being uniform over a subset of $q'$-index
   combinations across an $R$-fold repeated $R \cdot M$-qubit witness register (touching each
   supposed proof copy once under parallel repetition) as in BHW25 `Remark 3` (p. 31).

## Module Architecture (`15` Submodules, `0` `sorry`)

1. **[`Statement/Defs.lean`](Statement/Defs.lean)**: Qubit registers, mixed density matrices (`IsDensityMatrix`),
   `AdaptiveQPCPVerifier`, `NonAdaptiveQPCPVerifier`, post-execution reduced witness state
   `outputWitnessState`, template instructions (`TemplateStep` / `TemplateCircuit`), and concrete
   `UnivGate` verifiers (`GateAdaptiveVerifier`, `GateNonAdaptiveVerifier`) with `CircuitSym`
   alphabet.
2. **[`JordanAmplification.lean`](JordanAmplification.lean)**: Dummy maximally-mixed path
   majorization $p_{\mathrm{rej}}(\xi; S) \le 2^q Q(S)$, exact initial-subspace kernel invariance
   (`jordan_reflection_ker_zero`: for unitary $U$, $P_{\mathrm{in}} v = v$ and
   $(P_{\mathrm{rej}} U) v = 0$ imply $(P_{\mathrm{rej}} U W^K) v = 0$ for all $K \in \mathbb{N}$),
   integer-comparator Jordan angle amplification on $K = \mathrm{integerGroverSteps}\;q\;T\;N$
   (`sin_sq_integerGroverSteps_ge`: for $T, N \ge 1$ and $0 \le \lambda \le B := \min(1, 2^{q+1} N / T)$,
   proves $\sin^2((2K + 1)\arcsin\sqrt{\lambda}) \ge \frac{2}{9B}\lambda$ by setting $K = 0$ when
   $2T < 9 \cdot 2^{q+1} N$ and, when $9 \cdot 2^{q+1} N \le 2T$ so $K \ge 1$ and $B = 2^{q+1} N / T \le 2/9$,
   bounding $\varphi = (2K + 1)\arcsin\sqrt{\lambda}$ via `sin_sq_grover_analytic_lower` by
   $\varphi^2 \le \frac{242}{100} = 2.42 < (\frac{\pi}{2})^2$ alongside $(2K + 1)^2 B > \frac{18}{25}$),
   and Chebyshev binomial concentration (`chebyshev_binomial_window`).
3. **[`GateSemantics.lean`](GateSemantics.lean)**: Little-endian binary index bijections,
   duplicate-free adaptive probability conservation (`sum_adaptivePrefixOp_conjTranspose_mul`,
   `acceptProb_add_rejectProb_eq_one`, `sum_dummyPathProb_eq_one`), zero-rejection kernel
   characterization, and unitarity of `TemplateCircuit` and `UnivGate` circuits.
4. **[`ReversiblePrimitives.lean`](ReversiblePrimitives.lean)**: Clean-ancilla reversible equality,
   prefix-match, one-hot popcount, controlled phase-flip, and controlled-SWAP subcircuits.
5. **[`CircuitLayout.lean`](CircuitLayout.lean)**: Disjoint workspace wire layout
   (`compiledWorkspaceWidth`), fixed verifier-independent circuit templates `selectTemplate` and
   `verifyTemplate`, syntactic template inversion `invertTemplateCircuit`, and black-box template
   instantiation `compileNonAdaptive`.
6. **[`ClassicalSubcircuits.lean`](ClassicalSubcircuits.lean)**: Computational-basis and diagonal
   reflection specifications for the subcircuits of `selectTemplate` and `verifyTemplate`
   (multi-target Bennett uncomputation, `dedupPadCircuit`, `estScheduleComputeCircuit`,
   `routeSwapCircuit`, `ctrlReflRejCircuit`, `ctrlReflInCircuit`, and `selCtrlScratchWire`
   isolation).
7. **[`CircuitSemantics.lean`](CircuitSemantics.lean)**: Subsystem wire-embedding functor
   `mapTemplateCircuit` and local Bell-pair dummy trial unitary semantics reproducing
   `dummyPathProb` without touching the proof register.
8. **[`SelectSemantics.lean`](SelectSemantics.lean)**: Proof that `selectTemplate` satisfies
   `ValidDistinctQueriesNA`, retains all $R$ independent dummy paths in `selPathWire`, and covers
   every sampled wire inside the deduplicated $q'$-tuple $J$.
9. **[`RoundKraus.lean`](RoundKraus.lean)**: Single-round routed block-encoding unitary, local
   Jordan iterate Kraus operators, and the single-round pass CP map `singleRoundPassMap`.
10. **[`VerifySemantics.lean`](VerifySemantics.lean)**: Full `verifyTemplate` semantics,
    non-adaptive Kraus trace identities for `acceptProbNA`, `rejectProbNA`, and
    `outputWitnessState`, $R$-round Kraus factorization across retained orthogonal `selPathWire`
    branches, exact completeness and single-copy witness restoration `outputWitnessState ξ = ξ`,
    pointwise rejection lower bound, and multi-round soundness decay.
11. **[`UniformGateCompiler.lean`](UniformGateCompiler.lean)**: Exact zero-error `1`-controlled
    `UnivGate` synthesis (`ctrlUnivGate`), `compileGateNonAdaptive`, semantic equivalence with
    `compileNonAdaptive`, and explicit $\{+, *\}$-polynomial template length bounds
    `selectTemplatePolyBound` and `verifyTemplatePolyBound`.
12. **[`PolyTimeUniformity.lean`](PolyTimeUniformity.lean)**: application of the shared
    [finite-stack TM2 machines](../../Core/Complexity/FiniteStackTM2/README.md) to the balanced-tree working alphabet `TreeSym`, bounded `forLoop`
    combinator, `natClog2`, and `ctrlExpandRaw`.
13. **[`UniformCompilerTM.lean`](UniformCompilerTM.lean)**: Injective `CircuitSym` serializations
    (`encodeGateAdaptive_injective`, `encodeGateNonAdaptive_injective`,
    `encodeTimedGateAdaptive_injective`), unary polynomial evaluator `polyEvalComp`,
    `compileGateNonAdaptive_finStackTM2ComputableInPolyTime`, `composeUniformCompilerTM`, and
    `UniformAdaptiveQPCP1` / `UniformNonAdaptiveQPCP1`.
14. **[`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)**: Main theorems
    `compileGateNonAdaptive_simulation` and
    `uniform_adaptive_to_nonadaptive_perfect_completeness` (plus supporting template interface
    `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`).
15. **[`AdaptiveWitness.lean`](AdaptiveWitness.lean)**: Infinite bitstring promise problem
    `adaptiveBasisSwitchPromise`, polynomial-time `TM2`-generated $2$-query adaptive basis-switching
    verifier family `adaptiveBasisSwitchGateGen`, `adaptiveBasisSwitch_uniformAdaptiveQPCP1`, and
    `adaptiveBasisSwitch_nonvacuity`.
