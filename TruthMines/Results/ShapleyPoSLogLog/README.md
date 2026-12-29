# O(log log n) Price of Stability for General Undirected Shapley Network Design Games

## Problem and Prior Art

In an undirected Shapley network design game (`TruthMines.Results.ShapleyNetworkDesignPoS.ShapleyNetworkGame`,
Anshelevich et al., *FOCS* 2004 / *SIAM J. Comput.* 2008), each of $n$ players connects an
arbitrary source–destination terminal pair $(s_i, t_i)$ by a simple path in a finite simple
undirected graph with nonnegative edge costs, splitting each used edge's cost equally among the
players traversing it. Because the game admits Rosenthal's exact potential function $\Phi$, a pure
Nash equilibrium always exists; the **Price of Stability** (`priceOfStability`) is the ratio
between the minimum social cost over all pure Nash equilibria and the minimum social cost
$\operatorname{OPT}$ over all feasible profiles.

For general (unrestricted multi-pair) undirected Shapley network design games, the standing best
upper bound in the literature is

$$\operatorname{PoS}(G) = O\!\left((\log \log n)^2\right),$$

proved by Mamageishvili (*Random Group Rerouting in Network-Design Games*, `arXiv:2612.09624`,
Theorem 2), whereas the multicast (single-sink) case was shown to be $O(\log \log n)$ (Theorem 1;
see also Huang and Yuan, `arXiv:2612.04364`).
On the lower-bound side for global potential minimizers (the *potential-optimal price of stability*),
Kawase and Makino (*Theor. Comput. Sci.* 482 (2013),
`https://doi.org/10.1016/j.tcs.2013.02.031`; technical report METR 2011-38, Theorem 18) proved an
$\Omega(\sqrt{\log \log n})$ lower bound in the number of players, and Huang and Yuan
(`arXiv:2612.04364`, §6) reported that bound and highlighted the gap to $O(\log \log n)$.
This repository's merged PR #724 (`TruthMines.Results.BroadcastPotential.potentialOptimal_lower`)
subsequently raised the potential-optimal lower bound to $\Omega(\log \log n / \log \log \log n)$
on the same `ShapleyNetworkGame` interface. For the ordinary price of stability over all pure Nash
equilibria, the best known lower bound for general terminal pairs remains a constant.

## Main Results

`TruthMines/Results/ShapleyPoSLogLog/Main.lean` proves the following unconditional Lean 4 upper bounds
(`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`) for every
general undirected `ShapleyNetworkGame` with $n$ players and arbitrary terminal pairs:

1. **`rosenthalMinimizer_socialCost_le_logLog`**: For every global minimizer $\sigma$ of
   Rosenthal's potential and every feasible profile $\tau$,
   $$\operatorname{socialCost}(\sigma) \le C \cdot \log(\log(n + 3) + 2) \cdot \operatorname{socialCost}(\tau).$$
2. **`bestNashSocialCost_le_logLog`**:
   $$\operatorname{bestNashSocialCost}(G) \le C \cdot \log(\log(n + 3) + 2) \cdot \operatorname{optSocialCost}(G).$$
3. **`priceOfStability_le_logLog`** and **`exists_const_priceOfStability_le_logLog`**:
   There exists a universal constant $C > 0$ (`shapleyPoSConst`, not optimized) such that every
   finite undirected Shapley network design game $G$ with $n$ players satisfies
   $$\operatorname{priceOfStability}(G) \le C \cdot \log(\log(n + 3) + 2).$$

This improves Mamageishvili's $O((\log \log n)^2)$ bound for general undirected Shapley network
design games to $O(\log \log n)$, matching this repository's potential-minimizer lower bound
(`TruthMines.Results.BroadcastPotential.potentialOptimal_lower`, PR #724) up to a $\log \log \log n$ factor.

## Proof Architecture

Rather than charging each threshold scale $G$ to all heavier edges via a single multiplicative step
(which incurs $(\log \log n)^2$), we prove a **band potential inequality** at every load threshold
$1 \le G \le n$ that charges light edges ($1 \le \ell_e \le G$) only to $\operatorname{OPT}$ and to
heavy edges in a bounded band $G < \ell_e \le G \cdot (\lceil \log(n+3) \rceil + 1)^5$, while
absorbing the tail $\ell_e > G \cdot M^5$ into $\operatorname{OPT}$ via the coarse
$\operatorname{socialCost}(\sigma) \le 2 \log(n+3) \cdot \operatorname{OPT}$ bound. Closing the
resulting recurrence on a doubly-exponential threshold grid yields $O(\log \log n)$.

* `Harmonic.lean` — Harmonic-number bounds (`harmonicSum_add_le`, `harmonicSum_add_sub_le_log`,
  `avg_log_one_add_le`) and Rosenthal potential vs. social cost comparisons.
* `Recurrence.lean` — Abstract close-squared threshold recurrence
  (`close_squared_threshold_recurrence`), deriving $\operatorname{socialCost}(\sigma) = O(\log \log n) \cdot \operatorname{OPT}$
  from the band potential inequality.
* `BourgainRouting.lean` — Deterministic Bourgain/Linial–London–Rabinovich metric embedding,
  Farkas/LP cut-condition duality, and integral multicommodity path routing with congestion
  $O(\log |U|)$ (`exists_integral_routing`).
* `CutSampling.lean` — Probabilistic cut-preserving $q$-coloring of movable demands via Hoeffding
  concentration and a union bound over all vertex-subset cuts (`exists_cut_preserving_coloring`).
* `SparseCut.lean` — Recursive sparse-cut decomposition of the compressed port network into
  disjoint leaf regions with bounded dropped-player OPT load and bounded swallowed-heavy counts
  (`exists_sparseCutOutput`).
* `Compression.lean` — Equilibrium/OPT network compression into $O(n^2)$ zero-cost component ports
  with pairwise edge-disjoint heavy and light segments (mutually disjoint from each other) and
  pairwise edge-disjoint OPT segments (which may overlap equilibrium segments) (`exists_compressedNetwork`).
* `Charging.lean` — Construction of the $q$-colored deviation profiles (`exists_colored_deviations`),
  parameter inequalities (`charging_param_bounds`), and the band potential inequality
  (`band_potential_inequality`).
* `Main.lean` — Global potential minimizer existence (`exists_rosenthalMinimizer`) and the headline
  $O(\log \log n)$ theorems (`rosenthalMinimizer_socialCost_le_logLog`,
  `bestNashSocialCost_le_logLog`, `priceOfStability_le_logLog`,
  `exists_const_priceOfStability_le_logLog`).
