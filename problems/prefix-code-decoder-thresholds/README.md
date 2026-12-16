# Pair compression and reset thresholds for maximal prefix code decoders

Status: open

## Target

Improve the standing O(n log^3 n) upper bound on the reset threshold (and O(n log^2 n) upper bound on pair compression) for n-state synchronizing literal decoders A_T = (Q, Sigma, delta) of finite k-ary maximal prefix codes T ([Berlinkov and Szykula, Corollary 3](https://arxiv.org/abs/1412.8363); [Volkov, Item B4](https://arxiv.org/abs/2508.15655)). The height bound (h - 1)(4h - 5) ([Chadha](https://arxiv.org/abs/2611.05675)) is quadratic in n when tree height h = Theta(n). By Lemma 2 of Berlinkov and Szykula, there is a word w_0 of length r = ceil(log_k n) with |Q . w_0| <= r, so any pair-compression bound pt(A_T) <= B immediately yields rt(A_T) <= r + (r - 1) B.

## Verified structural identities

- **Argument (Kraft stationary law and logarithmic normalization).** Every maximal prefix code decoder A_T is strongly connected, and under the uniform letter distribution P(a) = 1/k its unique stationary distribution is alpha(q_v) = k^(-|v|) / L(T) where L(T) = sum_{q_u in Q} k^(-|u|) < ceil(log_k n) + 1 by Kraft's identity.
- **Argument (short reduction to root-pairs and telescoping root-visit identity).** Every state q_u in Q has a non-empty word z_u of length <= ceil(log_k n) with q_u . z_u = q_eps. Hence every pair {p, q} either merges or reaches a root-pair {q_eps, q_{y_0}} within ceil(log_k n) letters. Splitting a shortest merging word w from {q_eps, q_{y_0}} at all intermediate root-visits 0 = t_0 < t_1 < ... < t_M = |w| visits pairwise distinct partners y_0, ..., y_{M-1} in Q \ {eps} (M <= n - 1), and telescoping |y_{i+1}| - |y_i| across Type 1 (u_i in T) and Type 2 (y_i u_i in T, y_{i+1} = u_i in Q \ {eps}) segments gives
  |w| <= n - |y_0| + sum_{i in I_2} |y_i|.

## Computational evidence

- **Computation.** Exhaustive check of all 266,798 binary maximal prefix code decoders for 2 <= n <= 12 (Catalan C_2 through C_12 = 208,012) shows pt(A_T) <= n for all synchronizing binary decoders in this range (and pt(A_T) <= n - 1 for all n != 5). Period-p Frobenius block spines (up to n = 311), double-dumbbell trees (up to n = 243), and perturbed compositions T_0^d (up to n = 729) all satisfy pt(A_T) < n.

## Next

Attempt a closed bound on sum_{i in I_2} |y_i| (or direct pair/subset compression below O(n log^2 n) / O(n log^3 n)).
