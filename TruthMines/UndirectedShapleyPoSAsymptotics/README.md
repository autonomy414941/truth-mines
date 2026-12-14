# Non-Global Equilibrium Selection and Asymptotics of the Price of Stability in Undirected Shapley Network Design Games

## Problem and Prior Art

In an undirected Shapley network design game (Anshelevich, Dasgupta, Kleinberg, Tardos, Wexler,
and Roughgarden, *FOCS* 2004 / *SIAM J. Comput.* 38(4):1602–1623, 2008), $n$ players select simple
paths between source–destination terminal pairs in a finite undirected simple graph with
nonnegative edge costs, sharing the cost of each traversed edge equally among its users. A major
open question in algorithmic game theory is whether the **Price of Stability** (`priceOfStability`)
of general undirected (and undirected multicast) Shapley network design games is $O(1)$ or
$\omega(1)$ as $n \to \infty$:

* **Broadcast ($V = \text{terminals}$, single sink)**: Bilò, Flammini, and Moscardelli (*FOCS*
  2013, pp. 638–647; *Games and Economic Behavior* 123:359–376, 2020) proved $\operatorname{PoS} = O(1)$
  by non-global equilibrium selection starting from an optimal spanning tree, bypassing the
  Kawase–Makino lower bound $\operatorname{POPoS} = \Omega(\sqrt{\log\log n})$ on global
  Rosenthal-potential minimizers (*Theor. Comput. Sci.* 482:33–47, 2013).
* **Quasi-bipartite multicast (no edges between Steiner nonterminals)**: Freeman, Haney, and
  Panigrahi (*WINE* 2016 / `arXiv:1610.06515`) proved $\operatorname{PoS} = O(1)$ via potential-decreasing
  terminal homogenization (`Lemma 3`, factor $4$) combined with close/far Steiner vertex absorption
  (`Lemma 11`).
* **General undirected multicast & multi-source games**: Huang and Yuan (*An $O(\log\log n)$ Upper
  Bound on the Price of Stability for Undirected Multicast Shapley Games*, `arXiv:2612.04364`,
  October 2026) and Mamageishvili (*Random Group Rerouting in Network-Design Games*,
  `arXiv:2612.09624`, December 2026) independently established $\operatorname{PoS} = O(\log\log n)$
  for undirected multicast games via global potential minimization, and Mamageishvili established
  $\operatorname{PoS} = O((\log\log n)^2)$ for general multi-source undirected games. On the lower-bound
  side, the best known lower bounds remain constant ($348/155 \approx 2.2452$ by Bilò, Caragiannis,
  Fanelli, and Monaco, *Theory Comput. Syst.* 52:668–686, 2013; improved to $> 7/3$ in
  `TruthMines/ShapleyNetworkDesignPoS`).

Because global potential minimizers are provably $\Omega(\sqrt{\log\log n})$ even on broadcast
instances (Kawase–Makino 2013), resolving $O(1)$ vs. $\omega(1)$ requires **non-global equilibrium
selection** initialized at an optimal Steiner forest/tree $F^\star$ (or constructing a Steiner
branching lock that traps *every* improving path from $F^\star$).

## Machine-Checked Structural Results (Work in Progress toward Asymptotic Resolution)

Building directly on `TruthMines.ShapleyNetworkDesignPoS.Defs` with zero model duplication, zero
`sorry`, and zero `native_decide`, this package establishes three general multi-source structural
modules for non-global equilibrium selection from $F^\star$:

1. **`OptPruning.lean` — Payment Conservation and `OPT`-Cutoff Subgame Equilibrium Lifting**:
   * `sum_playerCost_eq_socialCost`: Exact Shapley payment conservation
     $\sum_{i} C_i(\sigma) = \operatorname{socialCost}(\sigma)$.
   * `isPureNash_liftProfile_of_cost_cutoff`, `priceOfStability_le_optCutoffGame`,
     `exists_isPureNash_supported_in_optCutoff`: Deleting all edges outside an optimal profile
     $\sigma_0$ of cost $\ge \operatorname{OPT}$ preserves $\operatorname{OPT}$ and lifts *every*
     pure Nash equilibrium of the pruned subgame to a pure Nash equilibrium of $G$, confining all
     usable external edges to cost $< \operatorname{OPT}$ and bounding every player's equilibrium
     payment by $\operatorname{OPT}$.

2. **`Homogenization.lean` — Multi-Source Steiner-Connector Prefix Homogenization (Constant `1`)**:
   * `rosenthalPotential_prefixReroute_sub_le`: Simultaneous prefix rerouting of $a_0, \dots, a_{m-1}$
     onto $\sigma(a_m)$ via loop erasure (`Walk.toPath`) across arbitrary source and destination
     connector walks $Q^{\mathrm{src}}_h, Q^{\mathrm{dst}}_h$ (allowing arbitrary Steiner
     nonterminals and distinct source–sink pairs) changes Rosenthal's potential by at most
     $$\Phi(\sigma^{(m)}) - \Phi(\sigma) \le \sum_{j < m} \bigl(C_{a_m}(\sigma) - C_{a_j}(\sigma)\bigr) + \sum_{h < m} H_{h+1}\bigl(c(Q^{\mathrm{src}}_h) + c(Q^{\mathrm{dst}}_h)\bigr).$$
   * `multiSource_homogenization_bound` and `multicast_homogenization_bound`: Weighting prefix
     reroutes by $g_m = \frac{1}{m(m+1)}$ ($1 \le m < k$) and $g_k = \frac{1}{k}$ telescopes all
     intermediate payments identically to zero, proving
     $$C_{a_0}(\sigma) - C_{a_k}(\sigma) \le \sum_{h < k} \frac{H_{h+1}}{h+1}\bigl(c(Q^{\mathrm{src}}_h) + c(Q^{\mathrm{dst}}_h)\bigr) + \sum_{m=1}^k g_m \bigl(\Phi(\sigma) - \Phi(\sigma^{(m)})\bigr),$$
     sharpening the factor $4$ of Freeman–Haney–Panigrahi (*WINE* 2016, Lemma 3) to $1$ while
     removing both the common-sink and terminal-only connector restrictions.
   * `prefixRerouteProfile_support_subset` and `exists_homogenized_profile_in_edgeSet`: Prefix
     rerouting never introduces edges outside $\operatorname{supp}(\sigma) \cup \text{connectors}$,
     yielding finite-termination existence of potential-nonincreasing homogenized profiles inside
     any invariant edge envelope $E_0 \supseteq \operatorname{supp}(\sigma_0)$.

3. **`ActivationAndBounds.lean` — Single-Player Load-`0 -> 1` Activation Barrier & Suffix Social-Cost Bound**:
   * `new_edges_cost_le_playerCost_update` and `singleMove_activation_barrier`: Because prefix
     homogenization introduces zero non-connector edges, external Steiner edges can only enter at
     load $1$ via a single-player potential-decreasing move $\sigma \to \operatorname{update}\ \sigma\ i\ p'$,
     forcing $\sum_{e \in p',\, \operatorname{load}(\sigma, e)=0} c(e) < C_i(\sigma)$. This kills
     static dyadic-wave Steiner obstructions ($T_{\mathrm{wave}}$, where squaring load bands each
     cost $O(\operatorname{OPT})$ and internal nonterminals satisfy $c(e_v) \le 4\,\operatorname{dist}(v, T^\star)$,
     blocking static post-hoc combinations of `arXiv:1610.06515` Lemma 11 and `arXiv:2612.04364`
     band bounds, yet top-band Steiner edges cannot be solo-activated from the homogenized basin of
     $T^\star$).
   * `socialCost_le_of_homogenized_enumeration` and `exists_homogenized_profile_socialCost_le`:
     Summing suffix homogenization bounds across an enumeration of `Player` gives
     $\operatorname{socialCost}(\sigma^\star) \le n \, C_{a_{n-1}}(\sigma^\star) + H_n^2 \sum_{h < n-1} (c(Q^{\mathrm{src}}_h) + c(Q^{\mathrm{dst}}_h))$.

## Roadmap to the Headline Resolution

The remaining step to reach the Ready merge bar is coupling the load-`0 -> 1` single-player
activation barrier (`singleMove_activation_barrier`) and support-confined constant-`1` prefix
homogenization (`exists_homogenized_profile_in_edgeSet`) with dynamic ear/branch re-absorption on
Steiner trees to either close a universal $O(1)$ upper bound from $F^\star$ or isolate an
activation-feasible cascading Steiner lower-bound family with $\operatorname{PoS} = \omega(1)$.
