# Pair compression and reset thresholds for maximal prefix code decoders

Status: open

## Target

Improve the standing O(n log^3 n) upper bound on the reset threshold (and O(n log^2 n) upper bound on pair compression) for n-state synchronizing literal decoders A_T = (Q, Sigma, delta) of finite k-ary maximal prefix codes T ([Berlinkov and Szykula, Corollary 3](https://arxiv.org/abs/1412.8363); [Berlinkov, Ferens, Ryzhikov, and Szykula, Corollary 23](https://hal.science/hal-04488204); [Volkov, Item B4](https://arxiv.org/abs/2508.15655)). The height bound (h - 1)(4h - 5) ([Chadha](https://arxiv.org/abs/2611.05675)) is quadratic in n when tree height h = Theta(n).

## Verified reductions and structural identities

- **Argument (Kraft stationary law and logarithmic normalization).** Every maximal prefix code decoder A_T is strongly connected, and under the uniform letter distribution P(a) = 1/k its unique stationary distribution is alpha(q_v) = k^(-|v|) / L(T) with L(T) = sum_{q_u in Q} k^(-|u|) < ceil(log_k n) + 1 by Kraft's identity.
- **Argument (root-pair peak-depth identity).** Every state q_u in Q has a non-empty word z_u of length <= ceil(log_k n) with q_u . z_u = q_eps, so every pair {p, q} either merges or reaches a root-pair {q_eps, q_{y_0}} within ceil(log_k n) letters. Splitting a shortest merging word w from {q_eps, q_{y_0}} at all intermediate root-visits 0 = t_0 < t_1 < ... < t_M = |w| visits pairwise distinct partners y_0, ..., y_{M-1} in Q \ {eps} (M <= n - 1). Listing the Type 2 indices i_1 < ... < i_K (where y_i u_i in T and y_{i+1} = u_i in Q \ {eps}), telescoping across intermediate Type 1 climbs (u_i in T, Delta_i = |y_{i+1}| - |y_i|) yields the exact peak-depth decomposition
  |w| = (|y_{i_1}| - |y_0|) + |y_{i_2}| + ... + |y_{i_K}| + (|y_{M-1}| + Delta_{M-1}),
  with |y_{M-1}| + Delta_{M-1} <= n. Moreover, any Type 2 segment with Delta_i > |y_i| forces u_i[1..Delta_i - 1] to be the prefix of length Delta_i - 1 of the periodic ray y_i^infty.
- **Argument (one-cluster root-hitting reduction).** Let w_0 of length <= r = ceil(log_k n) satisfy |R| <= r for R = Q . w_0 (Lemma 2). If there exists u in Sigma^(<= B) such that w* = u w_0 has only one cycle C on R (so |C| <= r and w*-tree height h_* <= r on Q), then uniform averaging over W_1 = { (w*)^(h_* + i) : 0 <= i < |C| } with W_2 = Sigma^(<= n - 1) produces stationary distribution beta = (1 / |C|) 1_C with DS(beta) = |C| - 1 <= r - 1, yielding
  rt(A_T) <= h_* |w*| + (|C| - 1)(n - 1 + (h_* + |C| - 1)|w*|) <= r(B + r) + (r - 1)(n - 1 + (2r - 1)(B + r)).
  Thus B = O(log_k n) implies rt(A_T) = (1 + o(1)) n log_k n, and even B = O(n) implies rt(A_T) = O(n log_k^2 n).

## Computational evidence and obstructions

- **Computation (pair compression <= n).** Exhaustive enumeration of all 266,798 binary maximal prefix code decoders for 2 <= n <= 12 (Catalan C_2..C_12) and all 9,523 ternary decoders for 2 <= n <= 7 shows pt(A_T) <= n for every synchronizing decoder tested (pt(A_T) <= n - 1 for all binary n != 5; max ternary pt = 1, 1, 2, 3, 3, 5 for n = 2..7). Adversarial period-p Frobenius spines (up to n = 311, asymptotic ratio floor(p/2) * p / (2^p - 1) <= 2/3), double-dumbbell trees (up to n = 243, ratio <= 0.626), perturbed compositions T_0^d (up to n = 729), and simulated annealing at n = 15, 25, 40, 60 (attaining pt = 12, 18, 26, 41 with <= 2 Type 2 drops) all satisfy pt(A_T) < n. Equivalently, on the zero-state induced automaton hat{R} = Q . (w_0 z*) with q_eps . (w_0 z*) = q_eps, the minimax word length in T^* needed to reach q_eps across all synchronizing binary decoders for 2 <= n <= 10 is exactly n - 1.
- **Computation and argument (one-cluster u w_0 test and Suskevich group caution).** Across all 290,510 binary trees for 2 <= n <= 12 (including all 172 non-synchronizing trees in this range), a one-cluster word u w_0 on R exists with |u| <= 2, and adversarial simulated annealing at n = 16, 24, 32 requires at most |u| <= 3. For general n, a universal proof of the one-cluster route on arbitrary prefix codes would have to exclude or bypass non-cyclic Suskevich permutation groups (such as V_4 on degree 4) via synchronizability of A_T (allowing |u| = O(n)).

## Next

Either (1) bound the Type 2 peak-depth sum |y_{i_1}| + ... + |y_{i_K}| by O(n log_k n) using Kraft subtree node charges, or (2) prove that synchronizability of A_T yields a word u of length O(n) making u w_0 one-cluster (or <= 2 cycles via TwoCycleReset) on R = Q . w_0.
