# Division-Free Arithmetic Circuit Exponents for the Unit Tetrahedron and Arbitrary Fourth-Order Tensors

Over **every** field $K$ (`[Field K]`, arbitrary characteristic, with **no** algebraic-closure or characteristic-zero hypothesis), let $C_K(T)$ (`circuitSize T`) denote the minimum number of binary $\{+, -, \times\}$ gates in a division-free arithmetic circuit DAG computing the formal set-multilinear coefficient polynomial

$$\operatorname{coeffPoly}(T) = \sum_{a \in \prod_{i \in S} A_i} T(a) \prod_{i \in S} X_{i, a_i} \in K\bigl[X_{i, u}\bigr]$$

of a tensor $T : \bigl(\prod_{i \in S} A_i\bigr) \to K$, and let $\widetilde{C}_K(T) = \limsup_{N \to \infty} C_K\bigl(T^{\otimes_K N}\bigr)^{1/N}$ (`asymptoticCircuitSize T`) denote its asymptotic division-free arithmetic circuit size.

This package establishes two unconditional closed-form upper bounds over every field $K$:

1. **Unit-Tetrahedron Division-Free Arithmetic Circuit Exponent (`tetrahedron_asymptoticCircuitSize_le`, `tetrahedronCircuitExponent_le`)**:
   For every integer $n \ge 1$, the unit-weight tetrahedron graph tensor $\mathsf{GT}_n(K_4)$ (`tetrahedronTensor K n`, on four legs of dimension $n^3$) satisfies

   $$\widetilde{C}_K\bigl(\mathsf{GT}_n(K_4)\bigr) \le n^{\frac{3}{2} - \sqrt{2} + \frac{3}{2}\sqrt{1 + 4\sqrt{2}}},$$

   and hence **uniformly for every integer base $n \ge 2$**, its base-$n$ circuit exponent `tetrahedronCircuitExponent K n` $= \log_n \widetilde{C}_K\bigl(\mathsf{GT}_n(K_4)\bigr)$ satisfies

   $$\mathrm{tetrahedronCircuitExponent}\;K\;n = \log_n \widetilde{C}_K\bigl(\mathsf{GT}_n(K_4)\bigr) \le \frac{3}{2} - \sqrt{2} + \frac{3}{2}\sqrt{1 + 4\sqrt{2}} \approx 3.9559184846\dots$$

2. **Universal Worst-Format Fourth-Order Division-Free Arithmetic Circuit Exponent (`fourthOrder_asymptoticCircuitSize_le`, `fourthOrderCircuitExponent_le`)**:
   For every $4$-element leg set $S$ (`Fintype.card S = 4`), finite leg alphabets $A : S \to \mathrm{Type}*$ with $|A_i| \le n$ ($n \ge 1$), and **every** fourth-order tensor $T : (\forall i \in S, A_i) \to K$,

   $$\widetilde{C}_K(T) \le n^{\frac{3}{4} - \frac{\sqrt{2}}{2} + \frac{3}{4}\sqrt{1 + 4\sqrt{2}}},$$

   and hence **uniformly for every integer base $n \ge 2$**,

   $$\log_n \widetilde{C}_K(T) \le \frac{3}{4} - \frac{\sqrt{2}}{2} + \frac{3}{4}\sqrt{1 + 4\sqrt{2}} \approx 1.9779592423\dots$$

## Comparison with Prior Literature

- **Unit-tetrahedron graph tensor $\mathsf{GT}_n(K_4)$**: **Z. Wang, Y. Cao, H. Li, & X.-S. Gao (Nov 27, 2026)** ([arXiv:2611.37796v1](https://arxiv.org/abs/2611.37796), Proposition 38 & §9.2) proved $27 / 8 \le \tau(K_4) \le 4 - \frac{23}{120000} \approx 3.99980833$ using square matrix multiplication ($\omega < 2.371339$) via subcubic $4$-cycle contraction, and **H. Zhou (Dec 7, 2026)** ([arXiv:2611.38525v3](https://arxiv.org/abs/2611.38525), eq. (39) & Table 4) established the same upper bound $\Gamma^C_K(K_4) \le 4 - \frac{23}{120000}$ and noted $\Gamma^C_K(K_4) = \tau(K_4)$. Note that asymptotic tensor *rank* of $\mathsf{GT}_n(K_4)$ is locked at $\Gamma_K(K_4) = 4$ by balanced $2+2$ matricization ($n^4$ flattening matrix rank across the four crossing edges; [Wang–Cao–Li–Gao Proposition 2](https://arxiv.org/abs/2611.37796), whereas each individual leg has dimension $n^3$ so slice rank is at most $n^3$), so any sub-$4$ exponent strictly requires multi-stage division-free circuits rather than depth-$1$ bilinear rank decompositions. Our bound $\frac{3}{2} - \sqrt{2} + \frac{3}{2}\sqrt{1 + 4\sqrt{2}} \approx 3.95591848$ improves $4 - \frac{23}{120000} \approx 3.99980833$, enlarging the saving below $4$ from $\frac{23}{120000} \approx 0.00019167$ to $\approx 0.04408152$ (nearly $230\times$, specifically $\approx 229.99\times$).
- **Universal fourth-order circuit exponent $\gamma_4(K)$ vs. Khoruzhii's rank barrier $\sigma_4(K) = 2$**: While Khoruzhii (2026) proved that the universal worst-format fourth-order asymptotic tensor *rank* exponent equals $\sigma_4(K) = 2$, **C. Brand, R. Curticapean, P. Kaski, B. Li, I. Orzel, T. Seppelt, & J. Wang (CCC 2026)** ([arXiv:2602.11975](https://arxiv.org/abs/2602.11975)) showed how complete-graph $K_d$ contraction breaks the rank barrier for higher-order arithmetic circuit exponents, and **H. Zhou (Dec 7, 2026)** ([arXiv:2611.38525v3](https://arxiv.org/abs/2611.38525), Abstract, §1.6, eq. (39), & Table 5) achieved the record $\gamma_4(K) \le 2 - \frac{23}{240000} \approx 1.99990417$. Our bound $\gamma_4(K) \le \frac{3}{4} - \frac{\sqrt{2}}{2} + \frac{3}{4}\sqrt{1 + 4\sqrt{2}} \approx 1.97795924$ enlarges the saving below $\sigma_4(K) = 2$ from $\frac{23}{240000} \approx 0.00009583$ to $\approx 0.02204076$ (nearly $230\times$, specifically $\approx 229.99\times$).
- **Mechanism**: Combining the integral shifted fermionic Fock-space crossing decomposition (`TruthMines/Core/NumberTheory/Transcendence/Shared/SpectralBooks/`, already on `main`, adapted under Apache-2.0 from `openai/math`) at rate $(\alpha, \alpha, 0)$ over $\mathbb{Z} \to K$ with Zhou's completely positive pairwise price bound (`TruthMines.Results.OddTensorRank`) on rectangular matrix multiplication $\langle 2^{2 d - c}, 2^{d + c}, 2^{2 d - c}\rangle$ yields the rational exponent family $4 + (\sqrt{2} - 2)\alpha + \frac{9\alpha^2}{4(1+\alpha)}$ for $\alpha = c/d \in (0, 1/4)$, minimized at $\alpha^* = \frac{3}{\sqrt{1 + 4\sqrt{2}}} - 1$, followed by an explicit Yates layer-by-layer Kronecker circuit ($8 M n^{6 M + 1}$ gates) reducing $T^{\otimes 4 M}$ for any fourth-order tensor $T$ to $\mathsf{GT}_{(n^2)^M}(K_4)$.

## Architecture

| Module | Contents |
| --- | --- |
| [`Circuit.lean`](Circuit.lean) | Tensor-specific constructions using the [shared division-free formal-polynomial DAG and composition](../../Core/Complexity/ArithmeticCircuit/README.md): `coeffPoly`, `kroneckerPower`, `circuitSize`, `asymptoticCircuitSize`, non-vacuity (`exists_circuit_eval`, `isBoundedUnder_circuitRoot`), and `asymptoticCircuitSize_le_of_eventually_pow` |
| [`RectangularMatMul.lean`](RectangularMatMul.lean) | Rectangular matrix multiplication rank bound `matMulTensor_asymptoticRank_le` ($\widetilde{R}_K(\langle P, Q, P\rangle) \le 2^{2 a + (2 b - a)^2/(4 b)}$ over every field $K$) and $L$-level block-recursive shared-DAG matrix multiplication circuits (`blockMatMulCircuit`, `paddedMatMulCircuit`) |
| [`TetrahedronCrossing.lean`](TetrahedronCrossing.lean) | Unit-weight tetrahedron tensor `tetrahedronTensor`, Kronecker scale invariance, integral shifted fermionic crossing circuit decomposition, and `tetrahedron_asymptoticCircuitSize_le` / `tetrahedronCircuitExponent_le` |
| [`KroneckerVectorCircuit.lean`](KroneckerVectorCircuit.lean) | The existing Yates vector circuit, its gate count, and its formal-polynomial output, checked using only the shared circuit representation and Mathlib |
| [`FourthOrderUniversal.lean`](FourthOrderUniversal.lean) | Alphabet zero-padding, complete-graph $4$-star substitution into $\mathsf{GT}_{Q^2}(K_4)$, application of the independently compiled Yates vector circuit, monotone Kronecker projection, and uniform-format bound `uniformFourthOrder_asymptoticCircuitSize_le` |
| [`Main.lean`](Main.lean) | Arbitrary-format fourth-order headline theorems `fourthOrder_asymptoticCircuitSize_le` and `fourthOrderCircuitExponent_le`, and top-level re-export of all definitions and tetrahedron bounds |
| [`Statement.lean`](Statement.lean) / [`Solution.lean`](Solution.lean) | Public `Claim.*` specifications and kernel-checked proofs for the six tetrahedron and universal fourth-order asymptotic circuit-size and exponent bounds (`Claim.tetrahedron_asymptoticCircuitSize_le`, `Claim.tetrahedronCircuitExponent_le`, `Claim.fourthOrder_asymptoticCircuitSize_le`, `Claim.fourthOrderCircuitExponent_le`, `Claim.tetrahedronCircuitExponentBound`, `Claim.fourthOrderUniversalCircuitExponentBound`) |
