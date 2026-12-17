# Avoiding a pair of states

Status: open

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


### Stationary descent and exact obstruction

For positive letter probabilities on a strongly connected DFA, write pi for the stationary row vector. Every avoidable nonempty target S admits strict pi-mass decrease in its inverse image in at most n-1 letters: otherwise the mean pi equality at each word length implies equality for all words up to n-1; stabilize the span of M_w (1_S - pi(S) * 1), and extend equality to all words, contradiction to avoidance. In a synchronizing strongly connected automaton all proper targets remain avoidable. In the general strongly connected case, if rho is minimum image rank, the positive-letter chain on rho-images is irreducible (any word mapping Q onto a rho-image maps every minimum image onto it); choosing a uniform point within a stationary minimum image gives pi, since every letter acts injectively on a minimum image. An unavoidable set has expected intersection at least one, hence mass at least 1/rho. Thus a starting avoidable target of mass <=1/rho also supports safe iteration. With n-r equal-mass states and r arbitrary exceptional masses there are at most (n-r+1)*2^r distinct attainable masses. This gives an O(2^r n^2) bound in the safe classes, hence subcubic for r=o(log n) (argument), linear for fixed r and bounded starting mass in units of common state mass. The linear algebra is classical; novelty of the stated parameter bound remains to review.

The safety condition matters: use a=(1,0,1,4,4), b=(4,4,3,0,2) on states 0,...,4, stationary integer masses (4,5,6,3,12) for uniform letters. This DFA is strongly connected, and exact subset BFS enumerates reachable images with masks 31,19,29,20,18,12,17,9. Target {2,4} is avoided by abbb but its a-preimage {3,4} is unavoidable, despite mass dropping 18 to 15. Do not claim generic monotone descent. Next: handle high-mass target pairs without assuming they stay out of the hitting-set family; check whether minimal-image incidence gives a different dimension potential.


### Next upper-bound branch
Focus on synchronizing automata with target-pair merge distance of quadratic order, i.e. the regime not covered by the existing short-merge reduction. The proposed test is to combine the shortest merge chain in the unordered pair automaton with the degree-two Krylov witness, charging repeated compressions to distinct pair coordinates. A plain span restart after each compression gives the existing cubic bound; a reusable filtration across compression steps is not established. A successful amortization would give a subcubic upper bound for the unresolved synchronizing two-target case without asking for low-rank compression independent of the targets.


Slow-pair amortization branch paused (other work on this card is unchanged). In the Cerny automaton a half-turn target pair needs at least (floor(n/2)-1)(n-1) rotations to merge, yet a two-defect-letter word avoids any target pair in at most 2n letters. For H_t the graph of all pairs mergeable by t, a vertex-cover bound tau(H_t)>m is exactly a rank-only compression guarantee for all images missing m states; iterating those guarantees alone does not bypass the subcubic reset obstacle. Reopen this branch only with a bound tailored to images simultaneously containing the two target states, or a genuinely reusable degree-two filtration across compression steps. These are hand arguments, not a verified upper-bound improvement.


### Machine-checked linear defect-one subclass

Lean 4 TruthMines.AvoidingPairs.avoid_pair_transitive_permutations gives 3n for every avoidable pair if a permutation subalphabet acts transitively and some letter has rank n-1; synchronization and primitivity are not needed. Short backwards transport either exposes the missing output away from the unique double fiber, or forces a commuting fixed-point-free involution and its two-state blocks. If all letters pull those blocks back to blocks, the target is unavoidable; otherwise some block has a preimage of size at most one or an ordinary pair. The full Lean proof was checked with standard axioms only. PR-scoped build and static checks passed. Branch research/linear-pair-avoidance-defect-one (head 524d3b28) published on fork. Ready PR not confirmed: GraphQL returned an internal error, REST returned no body, and prior exact-head lookup was empty. General conjectures 14 and 15 remain open.


### Target-pair layer and transitive permutations

For a transitive permutation subalphabet, the orbit of a pair has uniform vertex incidence, hence for any letter the average inverse-image cardinality over that orbit is two. If inverse images of an avoidable pair first leave size two by growing, the orbit of that preceding pair has some shrinking choice instead. Follow legal size-two steps and permutation steps until a shrink is available; shorten this route in the finite pair layer to <= binom(n,2)-1 steps. One shrinking step leaves a singleton or empty set, and a singleton can be avoided in <=n via a missing output and transitive permutations. Thus binom(n,2)+n for this whole subclass, with no rank assumption (argument, Lean bridge in progress).

More generally, let E be the graph of pairs reachable by inverse steps preserving size two. If the start edge carries positive weight in some fractional perfect matching of E, absence of shrinking edges means a balanced fractional matching can be pushed under every letter, remains balanced, and never leaves E. This exact invariant (arbitrary k) is Lean-checked in scratch; orbit-incidence and layer-diameter wrappers remain. A general no-increase assumption fails: four-state a=(1,1,3,1), b=(2,2,2,0), strongly connected and synchronizing, has target {1,2} avoided by bba even though both one-letter inverse images have cardinality three. The backed-up 3n submission remains unchanged; no retry during communications handoff.
