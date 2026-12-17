# Avoiding a pair of states

Status: parked

## Target

[Ferens, Szykuła and Vorel, Lower Bounds on Avoiding Thresholds, MFCS 2021, Conjecture 14](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) asks whether every avoidable pair in an n-state complete deterministic automaton is avoidable in O(n²) steps. No restriction on alphabet size or synchronization. Aim to prove this or get an unconditional subcubic bound.

The related synchronizing [Conjecture 15](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) ([Szykuła, Conjecture 5](https://arxiv.org/abs/2608.24245)) asks for O(kn). Study lower bounds for this as well, including k=2, with a binary strongly connected synchronizing construction.

## Central gap

Theorem 9 of Ferens, Szykuła, and Vorel gives O(n² + n f(n)) for f(n) the one-state avoiding threshold, yielding O(n³). Any unconditional o(n³) upper bound (even for synchronizing automata at k=2, where only O(n³) is known) cannot work solely by compressing Q to rank o(n) without using the target pair {q₁, q₂}, since by Theorem 12 of that paper compressing to rank o(n) in o(n³) steps implies a subcubic Černý reset bound.

## Verified progress

- **Lean.** [PR #581](https://github.com/tomato414941/truth-mines/pull/581) proves a binary strongly connected synchronizing lower bound of `k (3 floor((n - k - 1) / 2) + 2)` for `1 <= k <= n - 3`, giving `(3/2 - o(1)) k n` for `k = o(n)` and `3n - 5` (odd `n`) / `3n - 8` (even `n`) at `k = 2`.
- **Argument (degree-2 inclusion-exclusion `drop_two` and dimension-`n` simultaneous-coverage dichotomy).**
  - On `V₂ = Q^Q (+) Q^{binom(Q, 2)}` (dimension `N₂ = n(n + 1) / 2`), define `L_a(e_x) = e_{x.a}`, `L_a(e_{x,y}) = e_{x.a, y.a}` if `x.a != y.a` and `0` if `x.a = y.a`, and `Phi(v) = v_{q₁} + v_{q₂} - v_{q₁, q₂}`. For `psi(X) = 1_X (+) 1_{binom(X, 2)}`, `L_a(psi(X)) = psi(X.a)` whenever `|X.a| = |X|`, while any `{q₁, q₂}`-avoiding word `w_*` satisfies `Phi(L_{w_*}(psi(S))) = 0` even when `w_*` is non-injective on `S`. Krylov stabilization on `ker Phi` proves directly that for every `S subseteq Q` from which `{q₁, q₂}` is avoidable, some word `u` of length `<= n(n + 1) / 2` either avoids `{q₁, q₂}` from `S` or shrinks `|S.u| < |S|`.
  - On `Q^Q` with linear functional `f(x) = x(q₁) + x(q₂)` (`dim(ker f) = n - 1`), `subspace_stabilization_obstruction` proves unconditionally (without synchronization or strong connectivity) that for any `S subseteq Q` from which `{q₁, q₂}` is avoidable, some word `u` of length `<= n` either avoids `{q₁, q₂}` from `S`, compresses `|S.u| < |S|`, or covers `{q₁, q₂} subseteq S.u` simultaneously. Consequently, if `q₁` and `q₂` merge in `M = dist_merge(q₁, q₂)` steps, `{q₁, q₂}` is avoidable from `Q` in at most `(n - 1)(n + M) + 2` steps (subcubic whenever `M = o(n²)`).

## Ruled out

- **Argument.** Subquadratic growth in full generality is impossible by the `1 + ((n - 2)/3)²` lower family `K(2, l)` of Ferens, Szykuła, and Vorel (Theorem 8), and constant-factor improvements to quadratic `f(n)` do not lower the cubic exponent in Theorem 9.
- **Argument (star obstruction and simultaneous-steering bottleneck in the protected-graph extension of PR #576).** Tracking the minimum vertex cover `tau(G_t(w))` of protected edges/loops `E subseteq Q.w` (`|E| in {1, 2}`) preserves `d(v) + tau(G_t(w)) <= n`, and a single final call to `drop_two` when `d + tau = n` costs only `n(n + 1) / 2 = O(n²)`. However: (i) in the backward `protect_many` step, `m + 1 - d` injective short paths to `q₁` can all map a single protected vertex `y_* in Q.v` to `q₂`, creating a star graph of size `m + 1 - d` whose vertex cover number stays `tau = 1`; and (ii) in the forward `protect_one` step (even on two disjoint bottom SCCs `C₁ |_| C₂` where `G_t(w)` is bipartite and `tau = nu`), growing `tau` requires steering `(q₁, q₂)` simultaneously in `Q x Q`, costing up to `Theta(n²)` per edge on `K(2, l)`.
- **Argument & Computation (multi-relay extension of PR #581 and Černý-synchronized `K(2, l)`).** Extending [PR #581](https://github.com/tomato414941/truth-mines/pull/581) from `s = 2` segments (`1` midpoint) to `s >= 3` segments of length `L` (`s - 1` relay points `y_j = j L`) remains strongly connected and synchronizing, but simultaneous shifts `y_0 -> y_1, ..., y_{s-2} -> y_{s-1}` under `a^L b` force `W_0 - W_{s-1} <= L + 1` and cap the leading potential slope at `((s + 2) / (2s)) k n`, peaking uniquely at `s = 2` (`3/2 k n`) and dropping to `5/6 k n` at `s = 3` because multiple targets Pipeline along the relays in parallel. Making `K(2, l)` synchronizing by adding a Černý merge letter `c` on the `(l + 1)`-cycle of `D` (fixing `t_0` on `T`) collapses the `{p_l^D, t_0}`-avoiding threshold from `1 + l²` to `2l + 2 = O(n)` via `a_1^l c a_1^l a_R`. Multi-alphabet SA (`n = 6..10`, `|Sigma| = 2, 3`) confirms `|Sigma| = 3` does not exceed binary synchronizing 2-avoiding thresholds (`<= 3n - 1` for `n <= 10`).

## Next

1. For synchronizing automata at `k = 2`, couple the `(n - 1)(n + M) + 2` bound (fast when `M = dist_merge(q₁, q₂) = o(n²)`) with the structure of the `M`-edge shortest merge chain `P_0 = {q₁, q₂} -> P_1 -> ... -> P_{M-1}` when `M = Theta(n²)` to obtain an unconditional `o(n³)` 2-avoiding bound in synchronizing automata.
2. For general automata (Conjecture 14), combine FSV's preimage-duality (`B_1 = u_2^{-1}(q_1)`: small `|B_1|` has few states to avoid before `u_2`, whereas large `|(X.v) cap B_1| = m` drops rank by `m - 1` under `u_2`) with a multi-word family of `q₂`-avoiding words `u_2` to prevent `|(X.v) cap B_1| = 2` from recurring `Theta(n)` times at cost `Theta(n²)` each.

## Branch / PR

[PR #581](https://github.com/tomato414941/truth-mines/pull/581), branch `binary-avoiding-lower`, merged; general upper bound and `O(kn)` synchronizing bound remain open.
