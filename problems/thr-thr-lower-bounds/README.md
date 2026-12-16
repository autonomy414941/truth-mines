# THR o THR Lower Bounds (Linear Threshold Circuit Depth-2)

Status: parked

## Target
Exhibit an explicit polynomial-time Boolean family outside polynomial-size unrestricted depth-two linear threshold circuits (`THR o THR`, arbitrary real weights, biases, and fan-in at both layers). Primary concrete target: inner product mod 2, $H_n(x,y) = (-1)^{x \cdot y \bmod 2}$ on $2n$ bits—for every $C > 0$ and sufficiently large $n$, no $s \le n^C$ real affine forms $L_i$, weights $a_i$, and bias $b$ satisfy $H_n(x,y)(b + \sum_i a_i \mathbf{1}[L_i(x,y) \ge 0]) > 0$ everywhere. No bounded-weight, polynomial-bound, or restricted-gate fallback. References: L. Chen (`arXiv:1805.10698`), Chen–Tal–Wang (`ECCC 2026/039`), Alman–Williams (`arXiv:1611.05558`), Williams ETG / spiky-blocky notes, Tomar (`arXiv:2612.00720`).

## Setup and Central Gap
- **Blocky decomposition (`argument`):** Splitting inputs into $(x,y)$, each bottom threshold gate decomposes into $O(n)$ blocky matrices (equality between independently assigned row/column labels via the first differing bit of sorted ranks), so any score matrix $M$ with sign $H_n$ is a sum of $m = \mathrm{poly}(n)$ weighted blockies. Under `openai/math` Family 379, the square spectral price $\exp_2(P(1,1)/2)$ of each blocky is $\le N = 2^n$, while $H_n$ costs $N^{(1+\sqrt{2})/2}$.
- **Central gap (`argument`):** Standard tensor-price bounds are not invariant under arbitrary positive entrywise rescaling of $H_n$. The 05:04 dyadic remainder criterion below handles sparse odd parts (ruling out prior dyadic scalar carry counterexamples), but a general threshold score can have very large, densely distributed odd parts where no known method forces a useful signed remainder. Both the real quotient route and the sparse-rank route also remain open.

## Exploratory Analytic Progress (Unformalized — No Lean Proof or PR Yet)
Full derivations and timestamps are preserved in `logs/20261216T050900Z-codex-tensor.md`.

1. **Dyadic remainder criterion (05:04, `argument` + `computation`):** Conditional on `openai/math` Family 382 Thm 8.1 and §8 signed extension, if $F$ is a sum of $m$ dyadic-weighted blockies (denominator bits $B = \mathrm{poly}(n)$) with $F - V \in 2^q \mathbb{Z}$ entrywise, $\|V\|_\infty \le 2^a$, and $|\mathbb{E}[H V]| \ge 2^{-a}$ ($a \ge 1$), this is impossible when $\min(n,q) \gg \log m + a + \log(n+B)$.
   - *Consequence:* Rules out highly lacunary dyadic power scores and all odd mantissas up to $n^{1-\eta}$ ($\eta > 0$ fixed) as polynomial weighted-blocky Walsh sign scores at polynomial height.
   - *Numerical sanity checks (`computation`):* Checked 5,376 pure power cases, all 4,368 two-phase entries through $n=3$, 2,241 small mantissa cases, gate/placement inequalities, and 168 numerical spectral tests.
2. **Quotient barrier (11:50, `argument`):** Conditional on ATG §§3–4 and Thm 8.1, if $P, Q$ each sum $\le m_0$ rationally weighted blockies ($\log_2 m_0 \le n^{0.25}$), $Q$ nowhere zero, and $v = P/Q$ satisfies $0 \le H v \le 1$ off a bad set $E$ of density $\le n^{-0.2}$, then $\mathbb{E}[\mathbf{1}_{\neg E} H v] \le n^{-0.001}$ eventually (no height constraint).
   - *Reduction:* Reduces the target to constructing a nonnegative low-rank approximant $Q$ ($\mathrm{rank} \le 2^{n^{0.1}}$) with $2^{-n^{0.1}} \le Q/|A| \le 2^{n^{0.1}}$ on $\ge n^{-0.0005}$ of all pairs (for a rank-$r = \mathrm{poly}(n)$ score $A$ with sign $H$ off $\le n^{-0.2}$ holes).
3. **Stronger one-sided interpolation and Cartesian averaging lemma (19:07, `argument`):** Assuming Family 379 prices and Family 382 Thm 8.1, for $M$ a sum of $m \le 2^{n^{0.1}}$ real weighted blockies with $H M \ge 0$ off density $2^{-3 n^{0.04}}$, setting $x = M/t$ ($t = t_{\mathrm{row}} t_{\mathrm{col}} > 0$ separable) and $v = 2x/(1+x^2)$, eventually either $\mu = \mathbb{E}_{\mathrm{good}}|v| < 2^{-n^{0.04}}$ or $\delta \rho / \mu^2 > n^{0.07}$. Rules out polynomially many uniformly populated dyadic bins, though not very slow tail decay (e.g., $2^{-i/n^C}$ across $n^{C+1}$ bins).
4. **Robust Walsh price (03:17, `argument`):** Full robust Walsh price is available asymptotically for Frobenius cosine $2^{-o(k)}$ on $k$-letter words via twirling and lifting forces through the signed two-phase swap.

## Ruled Out and Explicit Counterexamples
- **Direct algebraic/tensor-price transfer (`argument`):** Direct reduction from `THR o THR` to Strassen/Hilbert tensor-price bounds or `openai/math` Family 379/382 exact algebraic circuit separations fails without a sign-rank bridge (arbitrary real weights and positive entrywise rescalings break multilinear invariants).
- **Scalar arguments ignoring product geometry (`argument` + `computation`):** Encounter explicit carry distributions; a weighted Vandermonde dual forces total degree $\Omega(\eta k s)$ on typical word histograms (though dyadic power instances are later ruled out for actual blocky Walsh scores by the 05:04 criterion).
- **Balanced ellipsoid / gauge-sum covariance recipe (`argument` + `computation`):** For $Q = \operatorname{tr}(\sqrt{M_x}\sqrt{N_y})$ with $M_x = (\mathbb{E}_y v_y v_y^\top / a^2)^{-1}$, the lower bound fails even when summing $2^{n^{0.1}}$ gauges $M \mapsto G M G^*$, $N \mapsto G^{-*} N G^{-1}$, on weighted sparse-intersection counterexamples (with bias $-1+\varepsilon$).
- **Recursive rational folds (`argument`):** Compressing log-range via $x \mapsto x/(1+(x/U)^2)$ multiplies degree cost across branches when lifting back to $x$.
- **Sparse-rank route obstructions (`argument` + `computation`):** Capped entropy clipping fails on mixed 4-cycles with high codegrees; oriented projection estimates are obstructed by a tensorized hypercube code; alternate bucket clipping is obstructed by an affine-line grid; single-step sampling still leaves iterating covers across dense old masks.
- **Signed permutation tensor $D_t(C)$ route (`argument`):** A uniform price bound for each label antisymmetrizer contradicts the clique example; dimension alone and ordinary polynomial masks miss by $\mathrm{poly}(m)$ per slot.

## Next
- **Arithmetic / dyadic route:** Handle **dense large odd parts**—e.g., dual obstruction via relations among low-degree gate monomials with small integer coefficients, independent digit tests, or multi-modulus heights—rather than per-scalar interpolation.
- **Quotient / sparse-rank / $D_t(C)$ routes:** Construct a nonnegative low-rank magnitude approximant $Q \approx |A|$ for the 11:50 quotient barrier, or exploit local independence between large row groups and forbidden colors in the $D_t(C)$ route.
- See `logs/20261216T050900Z-codex-tensor.md` for full unformalized derivations, parameters, and numerical check summary before resuming.

## Branch / PR
None (exploratory analysis only).
