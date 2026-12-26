# Frobenius–Jordan Crossing-Wire Compression, Ballot Filtration Dimension, Sharpened Clique Compression, and the Two-Partition `C₄`-Incidence Barrier

Machine-checked resolution of the crossing-wire cut-rate question and `2`-orientation balanced
rectangle barrier in Ryan Williams's distributed-diagonalization circuit lower-bound framework
(*"A Simpler Superlinear Circuit Lower Bound for Linear Space"*, Dec 13, 2026, Sections 3, 4, 9,
and Section 12, Open Question 1).

## Main Results (`Statement.lean` / `Solution.lean`)

1. **`frobeniusJordanCrossingFiltrationAndCut` (`Claim.frobeniusJordanCrossingFiltrationAndCut`)**:
   - **Exact Ballot Filtration Dimension**: Simultaneous conjugation in $\mathrm{GL}_4(\mathbb{F}_2)^{\otimes b}$ block-diagonalizes the homogeneous crossing-wire operators $H_{b, d}$ into $\mathbb{F}_2[N_1, \dots, N_b]$ on nilpotent $2 \times 2$ Jordan blocks $N_i^2 = 0$, and an integer Ballot Monomial Basis reduction proves that for every chunk size $b \ge 1$ and threshold $r \le b$,
     $$\dim_{\mathbb{F}_2} V_r^{(b)} = \sum_{j = 0}^r \binom{2b + 1}{j}.$$
   - **Crossing-Algebra Outer-Block Lower Bounds & Threshold Uniqueness**: For every $w \ge 1$ and every subset family $\mathcal{F} \subseteq 2^{\mathrm{Fin}\,w}$ in the $2^w$-dimensional crossing algebra, the upward and dual Boolean-lattice Möbius transforms (`mobiusUp`, `mobiusDual`) yield exact outer-block rank lower bounds on `crossingRowOp w 𝓕` and `crossingColOp w 𝓕`, rule out simultaneous outer-degree cutoffs when $\theta + \theta' + 1 < w$, and prove that $\mathcal{F}_{\mathrm{half}} = \{S \subseteq \mathrm{Fin}\,w : |S| \le \lfloor w / 2 \rfloor\}$ is the unique family achieving $(\lfloor w / 2 \rfloor, \lfloor (w - 1) / 2 \rfloor)$.
   - **Universal `ε`-Free Crossing-Wire Lemma**: Establishes the non-asymptotic integer inequality
     $$27^w \left(\sum_{j = 0}^{\lfloor w / 2 \rfloor} \binom{2w + 1}{j}\right)^2 \le 256^w \qquad (\forall w \ge 1)$$
     and deduces `HasCrossingWireSplit w ⌈(4 - (3 / 2) log₂ 3) w⌉₊` ($\approx 1.622556\,w$ bits, strictly improving Williams's Lemma 3.1 bound $\lceil 9w / 5 \rceil = \lceil 1.8\,w \rceil$ for all $w \ge 1$).

2. **`sharpenedCliqueCompressionBeyondNineteenTwentieths` (`Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths`)**:
   - Combines the $\lceil (4 - \frac{3}{2}\log_2 3) w \rceil$-bit crossing-wire split with grid-rectangle decoupling, transpose duality, and finite random-permutation exponential moment concentration to compress any $N$-site width-$w$ mod-$2$ communication clique ($N = g^2$, $g = k b$, $b = O_{p, q}(\log k)$) into $2^{\binom{g}{2}^2}$ width-$w'$ $k$-cliques preserving `PartyClique.value` over $\mathbb{F}_2$ with site-function-independent balanced ownership fibers of size $k b^2$, for **every** rational ratio
     $$\frac{p}{q} \in \left(\frac{12 - 3 \log_2 3}{8},\, 1\right), \qquad \frac{12 - 3 \log_2 3}{8} \approx 0.905639 < \frac{19}{20} = 0.95.$$
   - Across $d$ iterated rounds (`Williams 2026, Section 9, Step 1`), lowering the per-round compression threshold from $19/20$ to $(12 - 3\log_2 3)/8$ raises the compression exponent from $\log_2(20/19) \approx 0.07400$ to $3 - \log_2(12 - 3\log_2 3) \approx 0.14299$.

3. **`balancedTwoPartitionRectangleBarrier` (`Claim.balancedTwoPartitionRectangleBarrier`)**:
   - Proves via $K_{s, s}$-free $C_4$-incidence counting on the partition intersection multigraph that for **every** pair of balanced $k$-partitions $P_A, P_C : \mathrm{Fin}\,N \to \mathrm{Fin}\,k$ ($N = k s$, $k \ge 2$, $s \ge 1$), any family $\mathcal{M}$ of pairwise edge-disjoint locally evaluable $(P_A, P_C)$-crossing rectangles in $K_N$ satisfies
     $$4|\mathcal{M}| \le N(s - 1)^2,$$
     with **exact equality** $4|\mathcal{M}| = N(s - 1)^2$ constructed via cyclic affine shifts whenever $s \mid k$. Consequently, at most a $(N/k - 1)^2 / (N - 1) < N / k^2$ fraction of edges of $K_N$ can participate in locally evaluable rectangles, forcing quadratic site blow-up $N = \Omega(k^2)$ for any constant-factor $2$-orientation rectangle compression.

## Module Structure

- `Statement.lean` — Formal definitions and claim specifications (`Claim.*`).
- `FrobeniusJordanAlgebra.lean` — $\mathrm{GL}_4(\mathbb{F}_2)$ Jordan conjugation, bit-flip column duality, Möbius transforms, outer-block rank lower bounds, and threshold uniqueness.
- `BallotSliceDimension.lean` — Integer Ballot Monomial Basis reduction mod $2$, rank-nullity Pascal lower bound, and `2`-step Pascal summation identity.
- `FrobeniusJordanFiltration.lean` — Exact filtration dimension formula, non-asymptotic $27^w S(w)^2 \le 256^w$ induction, and proof of `Claim.frobeniusJordanCrossingFiltrationAndCut`.
- `PermutationConcentration.lean` — $2b$-step permutation prefix exposure and Hoeffding moment bound proving `exists_perm_bucket_pair_cost_le`.
- `GridRectangleDecoupling.lean` — Half-rectangle corner decoupling of $K_{g^2}$ and transpose involution duality `(r, c) ↔ (c, r)`.
- `RowBucketCompression.lean` — Zero-padded row-bucket mod-$2$ clique compressor, locality proof, and Fubini value-preservation theorem.
- `CliqueCompression.lean` — Proof of `Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths`.
- `TwoPartitionBarrier.lean` — Proof of `Claim.balancedTwoPartitionRectangleBarrier`.
- `Solution.lean` — Tactic-free public theorem exports matching `Statement.lean`.
