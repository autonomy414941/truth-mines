# Non-Global Equilibrium Selection and Asymptotics of the Price of Stability in Undirected Shapley Network Design Games

## Problem and Prior Art

In an undirected Shapley network design game (Anshelevich, Dasgupta, Kleinberg, Tardos, Wexler,
and Roughgarden, *FOCS* 2004 / *SIAM J. Comput.* 38(4):1602–1623, 2008), $n$ players select simple
paths between source–destination terminal pairs in a finite undirected simple graph with
nonnegative edge costs, sharing the cost of each traversed edge equally among its users. A major
open question in algorithmic game theory is whether the **Price of Stability** (`priceOfStability`)
of general undirected (and undirected multicast) Shapley network design games is universally $O(1)$
or grows superconstantly ($\omega(1)$) as $n \to \infty$:

* **Broadcast ($V = \text{terminals}$, common sink)**: Bilò, Flammini, and Moscardelli (*FOCS*
  2013, pp. 638–647; *Games and Economic Behavior* 123:359–376, 2020) proved $\operatorname{PoS} = O(1)$
  via non-global equilibrium selection starting from an optimal spanning tree, bypassing the
  Kawase–Makino lower bound $\operatorname{POPoS} = \Omega(\sqrt{\log\log n})$ on global
  Rosenthal-potential minimizers (*Theor. Comput. Sci.* 482:33–47, 2013).
* **Quasi-bipartite multicast (no edges between Steiner nonterminals)**: Freeman, Haney, and
  Panigrahi (*WINE* 2016 / `arXiv:1610.06515`) proved $\operatorname{PoS} = O(1)$ via potential-decreasing
  terminal homogenization (`Lemma 3`, factor $4$) combined with close-vertex absorption (`Lemmas 4–10`,
  for $c(e_v) \ge 64\,\operatorname{dist}_G(v, V(T^\star))$) and quasi-bipartite far-Steiner
  charging (`Lemma 11`).
* **General undirected multicast & multi-source games**: Huang and Yuan (`arXiv:2612.04364`,
  October 2026) and Mamageishvili (`arXiv:2612.09624`, December 2026) independently established
  $\operatorname{PoS} = O(\log\log n)$ for undirected multicast games via global potential
  minimization, and Mamageishvili established $\operatorname{PoS} = O((\log\log n)^2)$ for general
  multi-source undirected games. On the lower-bound side, the best known lower bounds remain
  constant ($348/155 \approx 2.2452$ by Bilò, Caragiannis, Fanelli, and Monaco, *Theory Comput. Syst.*
  52:668–686, 2013; improved to $> 7/3$ in `TruthMines/ShapleyNetworkDesignPoS`).

Because global potential minimizers cost $\Omega(\sqrt{\log\log n})\,\operatorname{OPT}$ even on
broadcast instances (Kawase–Makino 2013), an $O(1)$ upper bound requires constructing *at least
one* non-global pure Nash equilibrium reachable from an optimal Steiner forest/tree $F^\star$ of
cost $O(\operatorname{OPT})$, whereas an $\omega(1)$ lower bound requires proving that *every* pure
Nash equilibrium (reachable or unreachable from $F^\star$) has social cost $\omega(\operatorname{OPT})$.

## Machine-Checked Structural Results (Work in Progress toward Asymptotic Resolution)

Building directly on `TruthMines.ShapleyNetworkDesignPoS.Defs` with zero model duplication, zero
`sorry`, and zero `native_decide`, this package establishes fourteen general structural modules:

1. **`OptPruning.lean` — Payment Conservation and `OPT`-Cutoff Subgame Equilibrium Lifting**:
   * `sum_playerCost_eq_socialCost`: Exact Shapley payment conservation
     $\sum_i C_i(\sigma) = \operatorname{socialCost}(\sigma)$.
   * `isPureNash_liftProfile_of_cost_cutoff`, `priceOfStability_le_optCutoffGame`,
     `exists_isPureNash_supported_in_optCutoff`: Deleting all edges outside an optimal profile
     $\sigma_0$ of cost $\ge \operatorname{OPT}$ preserves $\operatorname{OPT}$ and lifts every pure
     Nash equilibrium of the pruned subgame to a pure Nash equilibrium of $G$ with identical social
     cost, confining usable external edges to cost $< \operatorname{OPT}$ and bounding every
     player's equilibrium payment by $\operatorname{OPT}$.

2. **`Homogenization.lean` — Multi-Source Steiner-Connector Prefix Homogenization (Constant `1`)**:
   * `rosenthalPotential_prefixReroute_sub_le`, `multiSource_homogenization_bound`,
     `multicast_homogenization_bound`: Applying the harmonic-prefix telescoping weights
     $g_m = \frac{1}{m(m+1)}$ ($1 \le m < k$), $g_k = \frac{1}{k}$ of Bilò–Flammini–Moscardelli
     (2013/2020) and Freeman–Haney–Panigrahi (2016, Lemma 3) to *simultaneous* loop-erased
     (`Walk.toPath`) prefix reroutings along arbitrary source and destination connector walks
     $Q^{\mathrm{src}}_h, Q^{\mathrm{dst}}_h$ (allowing arbitrary Steiner nonterminals and distinct
     terminal pairs) yields the sharp constant-`1` inequality
     $$C_{a_0}(\sigma) - C_{a_k}(\sigma) \le \sum_{h < k} \frac{H_{h+1}}{h+1}\bigl(c(Q^{\mathrm{src}}_h) + c(Q^{\mathrm{dst}}_h)\bigr) + \sum_{m=1}^k g_m \bigl(\Phi(\sigma) - \Phi(\sigma^{(m)})\bigr),$$
     improving the factor $4$ of Freeman–Haney–Panigrahi (2016, Lemma 3) to $1$ while removing both
     the common-sink and terminal-only restrictions.

3. **`ActivationAndBounds.lean` — Load-`0 -> 1` Activation Barrier & Component-Wise Sum Bounds**:
   * `new_edges_cost_le_playerCost_update`, `singleMove_activation_barrier`: Every unilateral
     potential-decreasing move $\sigma \to \operatorname{update}\ \sigma\ i\ p'$ pays the full
     unshared cost of all newly activated (`load = 0 -> 1`) edges out of player $i$'s pre-deviation
     payment ($\sum_{e \in p',\, \operatorname{load}(\sigma, e)=0} c(e) < C_i(\sigma)$).
   * `component_playerCost_sum_le_of_homogenized`: Bounds total Shapley payment within any connected
     component of an optimal Steiner forest $F^\star$ without requiring cross-component walks.

4. **`GuardedDynamics.lean` — Reachable Priority Descent, Last-Activation Persistence & Pre-Activation Ball Exclusion**:
   * `PriorityStep`, `no_priorityStep_iff`, `exists_priority_trajectory_equilibrium`: Fixes
     $E_{\mathrm{opt}} = \operatorname{supp}(\sigma_0)$ and prioritizes $E_{\mathrm{opt}}$-confined
     potential-decreasing moves (Phase A), permitting single-player external deviations (Phase B)
     *only* when the current profile is already `IsEoptLocalMin`. Constructs an explicit finite
     trajectory `traj` from $\sigma_0$ to a *single* witness $\sigma_\star$ satisfying
     `G.IsPureNash`, `IsEoptLocalMin`, and $\Phi(\sigma_\star) \le \Phi(\sigma_0)$.
   * `priority_chain_first_activation`, `priority_chain_last_activation`: Every surviving external
     edge $e \in \operatorname{supp}(\sigma_\star) \setminus E_{\mathrm{opt}}$ has a *final*
     load-`0 -> 1` Phase-B activation step `traj[t] -> traj[t + 1]` at an already-homogenized state
     `traj[t]` ($\Phi(\text{traj}[t]) \le \Phi(\sigma_0)$) after which $\operatorname{load}(\text{traj}[s], e) \ge 1$
     persists uninterruptedly for all $t + 1 \le s < |\text{traj}|$, eliminating re-activation
     multiplicity.
   * `isEoptLocalMin_playerCost_le_walkEdgeCost`, `priority_activation_homogenization_ball_bound`:
     Dynamic $E_{\mathrm{opt}}$-walk payment cap and pre-activation homogenization-ball exclusion
     ($K (1 - \theta) c_{\mathrm{new}} < \operatorname{socialCost}(\sigma_t) \le \Phi(\sigma_0)$).

5. **`SteinerContraction.lean` — General-Graph Branching Steiner Contraction ($\gamma < 1$)**:
   * `distToVertexSet`, `distToVertexSet_le_add_walkCost`, `steiner_branching_contraction_bound`,
     `far_steiner_superEdges_le_nine_mul_close`: Eliminates the quasi-bipartite hypothesis of
     Freeman–Haney–Panigrahi (2016, Lemma 11) across the entire regime
     $c(E_v) \le \gamma\,\operatorname{dist}_G(v, U)$ ($0 \le \gamma < 1$; factor $9$ at $\gamma = 1/2$).

6. **`CriticalEar.lean` — General-Graph Critical Ear Transfer, Follower Cascade & Load-`1` Ear Dichotomy**:
   * `playerCost_update_eq_sum_marginalPrice`, `improving_deviation_transfer_at_shared_vertex`:
     Generalizes critical-ear extraction (Freeman–Haney–Panigrahi 2016, Lemma 10) to arbitrary
     undirected graphs with unrestricted Steiner–Steiner edges.
   * `follower_cascade_at_shared_suffix`, `ear_cost_le_four_mul_connector_of_no_absorb_or_abandon`,
     `load_one_ear_absorb_or_abandon_dichotomy`: Proves upward follower cascade and generalizes
     load-`1` close-ear absorption/deletion (Freeman–Haney–Panigrahi 2016, Lemma 7) to multi-edge
     Steiner ears ($c(E_v) > 4 c(Q)$).

7. **`EulerTourCharging.lean` — Multi-Source Nash Load-Decay and Bounded-Load Charging**:
   * `nash_chain_telescoping_bound`, `nash_active_edges_inv_load_sq_le` (extending
     Fiat–Kaplan–Levy–Olonetsky 2006 and Lee–Ligett 2013 to general multi-source connector chains):
     $\sum_{e \in \bigcup_{j \le k} \sigma(a_j)} \frac{c(e)}{x_e(x_e + 1)} \le c(P_{\mathrm{last}}) + \sum_{j < k} (c(Q^{\mathrm{src}}_j) + c(Q^{\mathrm{dst}}_j))$.
   * `bounded_load_edges_cost_le_of_nash`, `potential_bounded_nash_socialCost_le`,
     `exists_priority_equilibrium_with_load_split_bound`: Bounds all active edges of load $\le L$
     across *all* Steiner regimes (including every bounded-load edge in
     $\frac{1}{2}\,\delta(v) < c(E_v) \le 64\,\delta(v)$) by $L(L+1)$ times the connector-tour cost.

8. **`CutAndCascadeBounds.lean` — Heavy-Cut Budget Isolation, Cut-Optimality Cancellation & Cascade Potential Drop**:
   * `isEoptLocalMin_active_prefix_deviation_transfer`,
     `isEoptLocalMin_active_prefix_activation_budget_transfer`: Rules out catalytic overcharging of
     heavy $T^\star$ boundary cuts across already-active bridges — whenever a player $f$ behind a
     heavy cut reaches an active vertex $z_0$ of player $q$ via $\operatorname{supp}(\sigma_t) \cup E_{\mathrm{opt}}$,
     `IsEoptLocalMin` transfers both the improving deviation and the solo-activation budget of all
     zero-load suffix edges from $C_f(\sigma_t)$ to $C_q(\sigma_t)$.
   * `optSocialCost_cut_bridge_lower_bound`, `cut_crossing_activation_budget_cancel`: Rules out
     catalytic overcharging across *inactive* (`load = 0`) cut-crossing bridges — cut optimality of
     $\sigma_0$ (`socialCost σ₀ = optSocialCost`) forces $c(a_{\mathrm{cut}}) \le c(W_{\mathrm{bridge}}) + \delta_{\mathrm{out}}$,
     cancelling $c(a_{\mathrm{cut}})$ from $f$'s solo-activation budget:
     $\sum_{e \in E_{\mathrm{ear}}} c(e) < \delta_{\mathrm{out}} + (C_f(\sigma_t) - c(a_{\mathrm{cut}}))$.
   * `follower_cascade_two_player_potential_drop`: Proves that any zero-load ear $E_{\mathrm{zero}}$
     activated at a vertex $u$ shared by $a \ne b$ induces a two-step follower cascade dropping
     $\Phi$ at both steps by at least $2(C_a(\sigma) - C_a(\sigma')) + \frac{1}{2}\sum_{e \in E_{\mathrm{zero}}} c(e)$.

9. **`BridgeAbsorption.lean` — Constant-Size ($k = 25$) Group Bridge Absorption Across $\frac{1}{2}\delta(v) \le c(E_v)$**:
   * `twentyfive_player_bridge_amortization`: Exact rational harmonic amortization
     $2 H_{25} + (H_{26} - 1) < 25 \cdot \frac{21}{50}$, showing that sharing a bridge walk of cost
     $\le 2\,c(E_v)$ across $25$ terminals amortizes the combined bridge-plus-ear potential overhead
     below $0.42\,c(E_v)$ per player.
   * `groupBridgeAbsorbProfile`, `rosenthalPotential_groupBridgeAbsorb_sub_le`,
     `groupBridgeAbsorb_potential_lt_of_le_two_mul_ear`: Proves that $k = 25$ distinct neighbors
     rerouting simultaneously via `Walk.toPath` along individual $E(T^\star)$-connectors $Q_j$, a
     shared Steiner bridge $W_{\mathrm{bridge}}$ ($c(W_{\mathrm{bridge}}) \le 2\,c(E_v)$), a
     load-$1$ ear $E_v$, and an active suffix $P_w$ strictly decrease `rosenthalPotential` across
     the entire non-contracting regime $\frac{1}{2}\,\delta(v) \le c(E_v)$ whenever each neighbor
     pays at least $C_{\mathrm{pay}}(P_w) + c(Q_j) + \frac{1}{2}\,c(E_v)$.

10. **`MultiScaleCharging.lean` — General-Graph Multi-Scale Disjoint-Interval Charging & `priceOfStability` Reduction**:
    * `harmonicSum_pow_eight_le_linear`: Pure rational/polynomial proof of $(H_n)^8 \le 10^9\,n$
      for all $n \in \mathbb{N}$ (avoiding transcendental logarithm dependencies).
    * `multiScaleChargingConst`, `case1_heavy_boundary_charging_le`,
      `case2_saturated_interval_charging_le`, `multiscale_disjoint_interval_charging_bound`:
      Generalizes the base-$256$ dyadic class charging of Bilò–Flammini–Moscardelli (2013/2020) and
      Freeman–Haney–Panigrahi (2016, Claim 1 & Lemma 13) to arbitrary undirected graphs: given
      within-class pairwise disjoint tour intervals $I(v) \subseteq \{0, \dots, m - 1\}$ along a
      connector family $Q_0, \dots, Q_{m-1}$ where each super-edge $C(v)$ satisfies either the
      heavy-boundary bound (Case 1) or the harmonic saturation budget
      $\frac{1}{512}\,c(C(v)) \le 2 \sum_{\beta \le \alpha_{\max}} 256^{\beta + 1} H^2_{n_{I(v),\beta}}$
      (Case 2), the total non-contracting super-edge cost is at most
      `multiScaleChargingConst` $\cdot \sum_{j < m} c(Q_j)$.
    * `general_graph_contracted_plus_multiscale_cost_le`, `priceOfStability_le_of_isPureNash`,
      `priceOfStability_le_of_multiscale_superEdge_decomposition`: Combines general-graph Steiner
      contraction at $\gamma = 1/2$ (`far_steiner_superEdges_le_nine_mul_close`, factor $9$) with
      `multiscale_disjoint_interval_charging_bound` along a double-tree connector tour
      ($\sum_{j < m} c(Q_j) \le 2\,\operatorname{OPT}$), proving
      `G.priceOfStability ≤ 1 + 20 * multiScaleChargingConst` for every game admitting a pure Nash
      equilibrium $\sigma_\star$ with a valid super-edge forest and disjoint-interval decomposition.

11. **`MulticastForestAndScale.lean` — Cost-Scale Normalization, Positive-Cost Equilibrium Acyclicity & Active-Tree Prefix-Distance Contraction**:
    * `scaleGame`, `priceOfStability_scaleGame_eq`, `small_edges_cost_sum_le`: Exact positive-scale
      invariance of `priceOfStability`, bounding all edges below the base-$256$ class floor
      ($< 256^2$) by $\le \operatorname{OPT}$ after normalizing the total graph cost.
    * `multicast_nash_shared_vertex_suffix_eq`, `multicast_pureNash_no_positiveCost_circuit`,
      `multicast_pureNash_no_positiveCost_cycle`: Proves that in *every* pure Nash equilibrium of an
      undirected multicast game, two players meeting at a common vertex pay identical remaining
      suffix costs to the root $r$, and the positive-cost active edge subgraph contains no closed
      trail (`Walk.IsCircuit`) or simple cycle (`Walk.IsCycle`).
    * `tree_distance_contraction_bound`, `tree_distance_far_superEdges_le_nine_mul_close`,
      `priceOfStability_le_of_tree_distance_multiscale_decomposition`: Replaces ambient graph
      distance $\operatorname{dist}_G(v, U)$ with active-tree prefix distance $d_{\mathrm{tree}}(u)$
      (minimum unshared active-tree prefix cost from a user of $u$), eliminating external
      $T^+$/$Z_S$ bridges and Steiner-subdivision anchor degeneracies while preserving factor-$9$
      contraction for $2\,c(W(v)) < d_{\mathrm{tree}}(v)$ and yielding
      `G.priceOfStability ≤ 2 + 20 * multiScaleChargingConst`.

12. **`TourAndJoinCharging.lean` — Dyadic Class Rearrangement & Full $[0, \infty)$ Steiner-Join Dichotomy**:
    * `harmonicSum_div_antitone`, `sum_antitone_le_sum_range`,
      `weighted_harmonic_rearrangement_le`, `homogenization_dyadic_class_budget_le`,
      `multicast_homogenization_interval_saturation_of_drop`: Converts the constant-`1` prefix
      homogenization inequality (`multicast_homogenization_bound`) directly into the base-$256$
      dominant-class Case-2 saturation budget
      $\Delta \le 2 \sum_{\beta \le \alpha_{\max}} 256^{\beta + 1} H^2_{n_{I, \beta}}$ by grouping
      tour connectors by dyadic class and applying antitone rearrangement of $H_{h+1}/(h+1)$.
    * `join_move_pre_deviation_cost_gt`, `single_neighbor_loadTwo_assisted_absorb`,
      `steiner_join_full_range_potential_drop_dichotomy`: Closes the $[0, \infty)$ bridge-to-ear
      ratio range at every $1 \to 2$ internal Steiner join onto a load-$1$ ear $E_v$ via zero-load
      bridge $B_1$: for $c(B_1) \le \frac{1}{5}\,c(E_v)$, a *single* neighbor $q_0$ absorbs onto the
      post-join load-$2$ ear at marginal price
      $\frac{1}{2}\,c(B_1) + \frac{1}{3}\,c(E_v) \le \frac{13}{30}\,c(E_v) < \frac{1}{2}\,c(E_v)$
      (handling intervals with $< 25$ terminals without group overhead), while for
      $\frac{1}{5}\,c(E_v) < c(B_1) \le 2\,c(E_v)$, the pre-join payment satisfies
      $C_{p_1}(\sigma) > \frac{7}{10}\,c(E_v) + C_{\mathrm{suffix}}$, giving a strict
      $\frac{1}{5}\,c(E_v)$ margin above the $\frac{1}{2}\,c(E_v)$ threshold of $25$-player
      `groupBridgeAbsorbProfile`.

13. **`TerminalTour.lean` — Optimal Euler Double-Tree Walk & Terminal-Shortcut Connector Tour**:
    * `exists_closed_double_tree_walk`, `exists_multicast_opt_euler_walk`, `walkTake`, `walkDrop`,
      `walkSlice`, `exists_multicast_terminal_shortcut_tour`: Constructs from any optimal multicast
      profile $\sigma_0$ ($\operatorname{socialCost}(\sigma_0) = \operatorname{OPT}$) a closed Euler
      double-tree walk of cost $\le 2\,\operatorname{OPT}$ visiting $r$ and every source terminal,
      and slices it by first-visit order into a terminal permutation $a : \operatorname{Fin} n \simeq \operatorname{Fin} n$
      together with edge-disjoint boundary and consecutive terminal-shortcut walks
      $(Q_{\mathrm{left}}, Q_0, \dots, Q_{n-2}, Q_{\mathrm{right}})$ satisfying
      $c(Q_{\mathrm{left}}) + \sum_{j < n-1} c(Q_j) + c(Q_{\mathrm{right}}) \le 2\,\operatorname{OPT}$.

14. **`SuperEdgeForest.lean` — Strict-Positivity Equilibrium Perturbation & Automatic Degree-`2` Super-Edge Forest Extraction**:
    * `posCostPerturbGame`, `isPureNash_of_posCostPerturbGame`, `priceOfStability_le_of_posCost_games`:
      Perturbing edge costs by $+\varepsilon$ below the minimum finite non-Nash potential gap lifts
      every pure Nash equilibrium of the strictly positive-cost game back to a pure Nash equilibrium
      of $G$, eliminating `MakeTree` cycle-breaking altogether.
    * `multicast_posCost_unique_next`, `traceSuperEdge`,
      `exists_multicast_posCost_pureNash_superEdge_forest`: Proves that every pure Nash equilibrium
      $\sigma_\star$ of a strictly positive-cost multicast game forms a strict arborescence rooted at
      $r$ (unique outgoing next hop at every active vertex $u \ne r$) and decomposes automatically
      into a valid degree-$2$ super-edge forest $(d_{\mathrm{tree}}, B, \mathrm{parent}, W)$ with
      terminal-or-branching vertex set $B$ (`u ∈ U ∨ indeg(u) ≥ 2`), pairwise edge-disjoint maximal
      degree-$2$ super-edge paths $W(u)$, exact partition of $\operatorname{supp}(\sigma_\star)$, and
      witnessed active-tree prefix distances $d_{\mathrm{tree}}(u)$ satisfying all structural
      hypotheses of `priceOfStability_le_of_tree_distance_multiscale_decomposition`.

## Remaining Gap to an Unconditional Headline Theorem

With cost-scale/perturbation reduction (`MulticastForestAndScale.lean`, `SuperEdgeForest.lean`),
automatic degree-$2$ super-edge forest extraction (`exists_multicast_posCost_pureNash_superEdge_forest`),
terminal-shortcut Euler tour extraction (`exists_multicast_terminal_shortcut_tour`), and the full
$[0, \infty)$ single-neighbor / $25$-player Steiner-join absorption dichotomy (`TourAndJoinCharging.lean`,
`BridgeAbsorption.lean`) all machine-checked, closing an unconditional $O(1)$ upper bound
`G.priceOfStability ≤ 2 + 20 * multiScaleChargingConst` for general undirected multicast games
reduces to a single trajectory-level step: formalizing the scheduled homogenization + absorption
descent invariant that pairs a reachable pure Nash equilibrium $\sigma_\star$ with within-class
pairwise disjoint tour intervals $(I(w), b(w))$ on `Ref` satisfying Case 1 (heavy boundary) or
Case 2 (`multicast_homogenization_interval_saturation_of_drop`) for every non-contracting large
super-edge $w \in B$ ($d_{\mathrm{tree}}(w) \le 2\,c(W(w))$ and $c(W(w)) \ge 256^2$). Conversely, if
nested multi-branch cascades break within-class interval disjointness along every scheduled
descent, any $\omega(1)$ lower-bound family must violate this single interval-packing witness in
*every* pure Nash equilibrium.
