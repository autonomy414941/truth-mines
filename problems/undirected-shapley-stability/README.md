# Price of stability of general undirected Shapley network design games

Status: open

Can the best pure Nash social cost be bounded by a constant times optimum for arbitrary terminal pairs? The ordinary price of stability remains open.

**Literature (checked statements).** Mamageishvili, arXiv:2612.09624 Theorems 1 and 2, gives O(log log n) for multicast and O((log log n)^2) for unrestricted games via global potential minimizers. Huang and Yuan, arXiv:2612.04364 §6, identify the gap between O(log log n) and Ω(sqrt(log log n)) for potential minima. The latter is due to Kawase and Makino, TCS 2013, DOI 10.1016/j.tcs.2013.02.031 (METR 2011-38 Theorem 18). The ordinary broadcast price of stability is constant. PR #437 gives an unrestricted lower bound. Closed draft #456 studied constant multicast PoS via local descent.

**Lean, merged PR #724, all nine modules built and audited.** The potential-optimal price of stability in undirected broadcast games is at least log log n / (768 log log log n) for every sufficiently large n. This holds for strictly positive costs and exactly one player at every non-root vertex. It applies to every global minimum of Rosenthal's potential. It quantifies the obstruction to using global minima, without giving a divergent lower bound for ordinary PoS.

**Lean (in progress, branch `shapley-pos-loglog`, commit `d545da99ae`, 4 of 8 modules built with 0 `sorry`).** Formalizing the O(log log n) upper bound on every global minimizer of Rosenthal's potential for arbitrary terminal pairs directly on `TruthMines.ShapleyNetworkDesignPoS.ShapleyNetworkGame`. Built and verified:
- `Harmonic.lean`: harmonic sum bounds, log inequalities, Rosenthal potential vs. social cost and OPT.
- `Recurrence.lean`: `close_squared_threshold_recurrence` closing the squared-threshold band recurrence with explicit constant `20 * C^2 + 8 * C * K + 24 * C`.
- `BourgainRouting.lean`: completely elementary finite-sum Bourgain O(log |U|) cut-metric embedding (`bourgain_cut_metric_ineq`, factor `64 * k`), derivative-free Euclidean projection fractional routing (`exists_fractional_routing`), and independent randomized rounding integral routing (`exists_integral_routing`, edge load `≤ 192 * k * cap e` where `k = Nat.clog 2 (2 * |U|) + 1`).
- `CutSampling.lean`: weighted Karger cut-counting induction (`karger_cut_count`), finite-sum MGF binomial lower tail (`binomial_lower_tail_card`), and simultaneous multi-leaf cut-preserving `q`-coloring (`exists_cut_preserving_coloring` with `B ≥ 128 * q * K`).

**Remaining Lean modules (next concrete steps).**
1. `SparseCut.lean`: asymmetric recursive splitting on cuts `(S, T)` (`|S| ≤ |T|`) crossing 0 fixed links (heavy equilibrium segments + OPT links) and `< B` movable links; drop `S`-based crossing players onto their `S`-internal OPT path and suppress `T`-based `S`-excursions into single movable links, giving min-cut `≥ B` at leaves, `≤ B * d` dropped OPT traversals per OPT link, and `≤ B * d` swallowed traversals per heavy segment.
2. `Compression.lean`: zero-cost quotient, pairwise intersection connectedness of potential-minimizing paths, marked ports (`M ≤ n^2 + 3 n`), segment itineraries, and edge-disjoint OPT links.
3. `Charging.lean` and `Main.lean`: assemble the `q` comparison profiles (with `q ≈ G * polylog(n)` so light edges `≤ G` average `≤ 1/2` while heavy edges incur color-averaged additive overload `O(G * polylog(n))` independent of load), invoke `close_squared_threshold_recurrence`, and prove `rosenthalMinimizer_socialCost_le_logLog`, `bestNashSocialCost_le_logLog`, and `priceOfStability_le_logLog`.
4. Full build, verification audit, static gate, fresh prior-art check (retrying Zenodo), and Ready PR.

**Computation.** Previous synthetic check tested the splitting invariants on 20,000 port networks including nested excursions with no failures.
