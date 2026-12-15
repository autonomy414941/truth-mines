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
`sorry`, and zero `native_decide`, this package establishes thirty-four general structural modules:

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

15. **`StaticHarmonicTour.lean` — Static Maximal Right Harmonic Tour Intervals, Automatic Case-1/Case-2 Trichotomy & Bounded-Crowding Interval Coloring**:
    * `harmonicSum_sq_succ_sub_le`: Proves $(H_{n+1})^2 - (H_n)^2 \le \frac{3}{2}$ for all
      $n \in \mathbb{N}$, isolating the exact marginal step growth of the dyadic harmonic budget.
    * `harmonicIntervalBudget`, `IsValidHarmonicRange`, `rightHarmonicEnd`,
      `rightHarmonicInterval`, `rightHarmonicEnd_separated_props`, `rightHarmonicEnd_trichotomy`:
      Formalizes the static maximal right harmonic tour interval $I^+(j, \alpha)$ on any reference
      tour `Ref ⊆ range m` with budget $\frac{1}{16} 256^\alpha$ (Freeman–Haney–Panigrahi 2016,
      Definition 5 & Lemmas 12–13). Proves purely from static interval maximality—with *zero* dynamic
      payment hypotheses—that strict separation $r(j_1) < j_2$ implies both interval disjointness
      $I^+(j_1, \alpha) \cap I^+(j_2, \alpha) = \emptyset$ and strict right-boundary monotonicity
      $r(j_1) < r(j_2)$ (giving Case-1 heavy-boundary injectivity automatically), and that every
      non-wrapping interval $r(j) < m$ satisfies either Case 1 ($\alpha \le \operatorname{cls}(r(j)) + 1$)
      or the exact Case-2 saturation budget
      $\frac{1}{64} 256^\alpha \le \sum_{\beta < \alpha - 1} 256^{\beta + 1} H^2_{n_{I^+, \beta}}$.
    * `exists_interval_coloring_of_forward_crowding_le`,
      `multiscale_crowded_harmonic_tour_charging_bound`: Proves by greedy earliest-start induction
      that forward ball crowding $\le M_0$ (at most $M_0$ same-class items with start position inside
      $[j(w_0), r(w_0)]$) partitions every dyadic class $\alpha$ into $M_0$ strictly separated color
      classes, bounding the total cost of all crowded super-edges by
      $M_0 \cdot \text{multiScaleChargingConst} \cdot \sum_{s \in \mathrm{Ref}} c_{\mathrm{ref}}(s)$.

16. **`WitnessMultiplicityAndReduction.lean` — Enriched Super-Edge Forest, `512`-Multiplicity Active-Prefix Witness Bound & Initial `priceOfStability` Reduction to Witness Crowding**:
    * `traceInternal`, `exists_multicast_posCost_enriched_superEdge_forest`: Upgrades
      `SuperEdgeForest.lean` with simple-path super-edges `(W u).IsPath`, pairwise edge-disjointness
      across all $u \in B$, uniform edge load `edgeLoad σ e = (visitors u).card` along every edge of
      `W u`, active suffix factorization `dropUntil u = (W u).append (dropUntil (parent u))`, and
      internal degree-$2$ isolation outside $B$.
    * `superEdge_base_card_le_edgeFinset_card`, `witness_same_class_close_superEdges_card_le_512`:
      Proves $|B| \le |E|$ and proves by root-to-source path suffix telescoping that **any single
      player $i$ can witness active-tree closeness** ($c(\sigma_i[s_i \to w]) \le 2\,c(W(w))$) **for
      at most $512$ super-edges $w \in B$ of the same dyadic class $\alpha$** (`511 * 256^α ≤ 2 * 256^(α + 1)`).
    * `dyadicClass256`, `multicast_bounded_load_cost_le`, `multicast_full_load_cost_le`,
      `multicast_posCost_socialCost_le_of_witness_ball_crowding`,
      `multicast_priceOfStability_le_of_posCost_witness_ball_crowding`: Combines simultaneous
      minimum-edge-floor (`1 ≤ cost e`) and small-super-edge rescaling (`|E| * 256^2 ≤ optSocialCost`),
      unconditional bounded-load Nash charging (`load ≤ 25` costs $\le 1300\,\operatorname{OPT}$),
      full-load (`load = n`, $\le \operatorname{OPT}$) bounding, factor-$9$ active-tree contraction,
      and `multiscale_crowded_harmonic_tour_charging_bound` along the doubled optimal shortcut tour.

17. **`MonotoneSubgraphAndTourAbsorption.lean` — `IsEoptLocalMin` Arborescence Structure, Single-Ear Extraction, Universal Harmonic Connector-Sharing & Monotone-Subgraph Descent**:
    * `isPureNash_restrictProfile_eoptActiveSubgraph`, `isEoptLocalMin_posCost_unique_next`,
      `exists_single_zeroLoad_ear_of_isEoptLocalMin_not_nash`: Proves that every `IsEoptLocalMin`
      state automatically forms a strict rooted arborescence (without `MakeTree`) and, whenever
      `¬ IsPureNash σ`, extracts a *single* simple zero-load critical ear `E_ear : z → w` with all
      internal vertices inactive in `σ` (generalizing Freeman–Haney–Panigrahi 2016, Lemma 10 to
      arbitrary graphs).
    * `isEoptLocalMin_harmonicRange_playerCost_abs_sub_le`,
      `isEoptLocalMin_playerCost_le_of_rightHarmonicEnd_eq_two_mul`: Proves two-sided payment
      homogenization `|C(a_mod j₁) - C(a_mod j₂)| ≤ 256^α / 16` across every valid harmonic range
      on the doubled optimal tour and caps *every* player's payment at `(17 / 256) * 256^α` under
      full-tour wrap-around (`rightHarmonicEnd = 2n`).
    * `sum_harmonicSum_sub_le_mul_sq`, `rosenthalPotential_tourChainBridgeAbsorb_sub_le`,
      `arbitrary_k_ge_25_bridge_amortization`, `isEoptLocalMin_close_superEdge_sharedPay_le`,
      `isEoptLocalMin_no_load_one_close_superEdge`: Proves $\sum_{h \in F} H_{k-h} \le k(H_{|F|})^2$
      and $2 H_k + (H_{k+1} - 1) < \frac{21}{50} k$ for all $k \ge 25$, ruling out load-$1$
      persistence of close segments at every `IsEoptLocalMin` profile.
    * `IsEdgeSetGlobalMin`, `exists_monotoneSubgraph_equilibrium`,
      `isEdgeSetGlobalMin_degreeTwo_walk_le_historical_walkCost`: Proves shortest-path optimality of
      every degree-$2$ super-edge of a monotone-subgraph equilibrium against all historical paths.

18. **`ExternalSuperEdgeReduction.lean` — Optimal-Heavy Pruning, Global Low-Load-Prefix Elimination & Refined `priceOfStability` Reduction**:
    * `optPartEdgeCost`, `extPartEdgeCost`, `optHeavy_superEdges_walkCost_sum_le_two_mul_socialCost`:
      Eliminates $E_{\mathrm{opt}}$-heavy super-edges (`extPartEdgeCost < (1 / 2) * walkCost`), such
      as $E_{\mathrm{opt}}$-internal caterpillar spines where wrap-around crowding is unbounded,
      bounding their total cost across the entire graph by $\le 2\,\operatorname{OPT}$.
    * `playerLowLoadCost`, `sum_playerLowLoadCost_le_mul_optSocialCost`,
      `lowLoadPrefix_superEdges_walkCost_sum_le`: Double-counts per-player low-load (`load ≤ 25`)
      traversal cost ($\le 32500\,\operatorname{OPT}$) against the $512$-per-scale witness bound and
      base-$256$ geometric summation to eliminate *all* super-edges with
      `walkCost (W w) ≤ 4 * playerLowLoadCost σ (wit w)` ($\le 17106212500\,\operatorname{OPT}$),
      guaranteeing that every surviving witness merges to load $\ge 26$ within distance
      $< \frac{1}{4}\,\operatorname{walkCost}(W(w))$ of its source terminal.
    * `multicast_posCost_socialCost_le_of_external_highLoad_crowding`,
      `multicast_priceOfStability_le_of_external_highLoad_crowding`: Reduces an unconditional
      constant bound `G.priceOfStability ≤ 171062138040 + 10 * C_wrap + 20480 * M₀ * multiScaleChargingConst`
      for all undirected multicast games to bounding `E_wrap` ($\le C_{\mathrm{wrap}}\,\operatorname{OPT}$)
      and proper-ball witness crowding ($\le M_0$) solely on external-heavy, high-load-prefixed,
      high-load (`26 ≤ load < n`), large (`≥ 256²`), close super-edges.

19. **`MonotoneEarMetricAndScheduledAbsorb.lean` — Active-Suffix Critical-Ear Survival, Wrap-Around External-Edge Cap & Arbitrary-`K` Full-Ball Scheduled Absorption**:
    * `ear_edges_subset_toPath_of_inactive_internals`,
      `exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash`,
      `exists_monotoneSubgraph_equilibrium_under_wrapAround`: Proves by degree-$2$ inactive-internal
      incidence that loop erasure (`Walk.toPath`) retains *every* edge of an active-suffix critical
      ear at load $1$, yielding `walkCost E_ear < playerCost σ u`, and proves that under full-tour
      wrap-around (`rightHarmonicEnd = 2n`), monotone-subgraph descent from $H_0 = E_{\mathrm{opt}}$
      reaches a pure Nash equilibrium in which *every* external edge $e \in H_\star \setminus E_{\mathrm{opt}}$
      satisfies `cost e < (17 / 256) * 256^α`.
    * `IsFrozenEoptLocalMin`, `exists_isFrozenEoptLocalMin`,
      `isFrozenEoptLocalMin_harmonicRange_playerCost_abs_sub_le`,
      `frozenActivator_fullBall_abandon_or_absorb_potential_lt`: Proves that freezing a load-$1$
      activator $i = a(j_1 \bmod n)$ on a close segment $W_{\mathrm{mid}}$ ($\ge 256^\alpha$) while
      homogenizing $[j_1 + 1, j_1 + K]$ ($25 \le K < n$) forces **either** solo abandonment of
      $W_{\mathrm{mid}}$ via $Q_{\mathrm{step}}(j_1)$ **or** simultaneous absorption of **all $K$
      players** in $[j_1 + 1, j_1 + K]$ with strict potential drop
      $\Delta\Phi < -\frac{1}{2} K \cdot \operatorname{walkEdgeCost}(W_{\mathrm{mid}})$
      (generalizing Freeman–Haney–Panigrahi 2016, Algorithm 1–2 and Lemmas 12–13 to arbitrary graphs
      and arbitrary ball sizes $25 \le K < n$).

20. **`ScheduledEarDescentDynamics.lean` — Leak-Free Base-Frozen Homogenization & Load-`1 → {0, K + 1}` Post-Activation Transition**:
    * `BaseConfinedExcept`, `IsBaseFrozenLocalMin`,
      `exists_isBaseFrozenLocalMin_preserving_soleUser`,
      `prefixRerouteProfile_baseConfinedExcept`,
      `isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le`,
      `scheduled_postActivation_abandon_or_fullBall_absorb`: Confining all non-activator players
      $p \ne i$ to the pre-activation safe edge set $E_{\mathrm{base}} = \operatorname{supp}(\sigma) \cup E_{\mathrm{opt}}$
      during frozen homogenization prevents intermediate partial-load ($2 \le \text{load} \le 25$)
      leakage onto $W_{\mathrm{mid}}$, guaranteeing that every post-activation close external ear
      either returns completely to load $0$ inside $E_{\mathrm{base}}$ or absorbs the entire
      $K$-player harmonic ball ($25 \le K < n$) in one potential-dropping transition.

21. **`DescendantBallAbsorptionAndTourOpt.lean` — Small-Game Unconditional `O(1)` PoS (`n ≤ 25`), Constructive Shortcut-Tour `OPT` Bound & Descendant-Closed Multiplicity-`M` Full-Ball Absorption**:
    * `multicast_priceOfStability_le_1300_of_card_le_25`, `tourPos_add_25_lt_two_mul_of_ge_26`,
      `optSocialCost_le_terminal_shortcut_tour`: Proves `G.priceOfStability ≤ 1300` unconditionally
      for all nonnegative-cost undirected multicast games with `Fintype.card Player ≤ 25` (so the
      doubled tour automatically affords a forward $25$-step window `j + 25 < 2 * n` in the
      remaining regime $n \ge 26$), and constructively bounds `G.optSocialCost` by the terminal
      shortcut tour cost $c(Q_{\mathrm{right}}) + \sum_{h < n - 1} c(Q_h)$.
    * `descendantTourChainAbsorbProfile`, `descendantTourChainAbsorb_edgeLoad_eq_zero`,
      `rosenthalPotential_descendantTourChainAbsorb_sub_le`,
      `sum_harmonicSum_descendant_tail_le_mul_sq`,
      `baseFrozen_descendantBall_abandon_or_absorb`,
      `scheduled_descendantBall_abandon_or_absorb`: Generalizes Freeman–Haney–Panigrahi 2016
      (Algorithm 2 Lines 34–36 and Lemmas 8 & 12) to arbitrary non-quasi-bipartite graphs:
      simultaneously rerouting pairwise-disjoint upstream visitor groups $D_0, \dots, D_{K - 1}$
      ($M = \sum_{t < K} |D_t| \ge K \ge 25$) along their retained prefixes $P_{\mathrm{lead}}$
      and backward tour connectors onto $(W_{\mathrm{pre}}, W_{\mathrm{mid}}, P_{\mathrm{suf}})$
      satisfies $\sum_{h \in F} H_{\sum_{t \in [h, K)} |D_t|} \le M (H_{|F|})^2$, drops every
      $(\bigcup_{t < K} D_t)$-exclusive abandoned suffix edge immediately to load $0$ (preventing
      residual partial-load branches), and guarantees either solo abandonment of $W_{\mathrm{mid}}$
      or strict potential drop
      $\Delta\Phi < -\frac{1}{2} M \cdot \operatorname{walkEdgeCost}(W_{\mathrm{mid}})$.

22. **`SteinerBranchAbsorptionAndCoalescing.lean` — Internal Steiner-Branch Group Absorption, Subtree-Ear High-Load Trajectory Budgets & Coalesced Super-Edge Elimination**:
    * `upstreamSuperEdgeShortcutProfile`, `upstreamSuperEdgeShortcut_edgeLoad_eq_zero`,
      `rosenthalPotential_upstreamSuperEdgeShortcut_sub_le`: Proves for arbitrary multi-source
      multi-sink undirected Shapley games (without LCA construction or connector-disjointness
      hypotheses) that rerouting all visitors `Vis` of an exclusive upstream super-edge `W_up`
      across any connector `P_conn : w₁ → w₂` onto their downstream tails drops `W_up \ P_conn` to
      load $0$, preserves `EoptConfined`, and changes $\Phi$ by at most
      $H_{|\mathrm{Vis}|} \cdot (\operatorname{walkEdgeCost}(P_{\mathrm{conn}}) - \operatorname{walkEdgeCost}(W_{\mathrm{up}}))$,
      eliminating ancestor-descendant close super-edges along coalesced spines.
    * `siblingSuperEdgeAbsorbProfile`, `siblingSuperEdgeAbsorb_edgeLoad_eq_zero`,
      `rosenthalPotential_siblingSuperEdgeAbsorb_sub_le`,
      `siblingSuperEdgeAbsorb_potential_drop_of_le_card`: Proves that absorbing visitor group
      $\mathrm{Vis}_1$ ($L_1 = |\mathrm{Vis}_1| \ge 1$) of an exclusive super-edge $W_1$ onto a
      disjoint sibling super-edge $W_2$ (load $\ge L_2$) changes $\Phi$ by at most
      $-H_{L_1} c(W_1) + (H_{L_2 + L_1} - H_{L_2}) c(W_2) + L_1 (\operatorname{Pay}_\sigma(P_{\mathrm{suf}, 2}) - \operatorname{Pay}_\sigma(P_{\mathrm{suf}, 1})) + H_{L_1} c(P_{\mathrm{conn}})$,
      where $H_{L_2 + L_1} - H_{L_2} \le 1$ whenever $L_1 \le L_2$ (`harmonicSum_add_sub_le_one_of_le`).
    * `subtreeEarRerouteProfile`, `subtreeEarReroute_edgeLoad_eq_zero`,
      `rosenthalPotential_subtreeEarReroute_sub_le`, `harmonicSum_le_half_of_five_le`,
      `highLoad_subtreeEar_trajectory_cost_le_socialCost`: Proves that simultaneously rerouting all
      $L = |\mathrm{Vis}|$ visitors of $u$ onto a zero-load ear $W_{\mathrm{ear}} : u \to v$
      empties every $\mathrm{Vis}$-exclusive outgoing branch edge $W_{\mathrm{excl}} \subseteq P_{\mathrm{ab}}$
      to load $0$, satisfies
      $\Delta\Phi \le L \cdot \Delta_1 - (L - H_L) c(W_{\mathrm{ear}}) - (H_L - 1) c(W_{\mathrm{excl}})$,
      and caps the cumulative cost of all high-load ($L \ge \max(5, 2 H_n)$) improving subtree-ear
      activations across any finite potential-nonincreasing trajectory from $\sigma_{\mathrm{opt}}$
      by $\operatorname{socialCost}(\sigma_{\mathrm{opt}}) = \operatorname{OPT}$.
    * `steinerBranchTourChainAbsorbProfile`,
      `eoptConfined_steinerBranchTourChainAbsorbProfile`,
      `steinerBranchTourChainAbsorb_edgeLoad_eq_zero`,
      `rosenthalPotential_steinerBranchTourChainAbsorb_sub_le`,
      `scheduled_steinerBranch_abandon_or_absorb`: Upgrades full-ball descendant absorption from
      terminal-factoring groups to internal Steiner branching vertices $w_{\mathrm{br}}(t)$
      ($\operatorname{walkEdgeCost}(P_{\mathrm{br,pre}}(t)) \le \frac{1}{32} \operatorname{walkEdgeCost}(W_{\mathrm{mid}})$),
      reversing $P_{\mathrm{br,pre}}(t)$ inside $\operatorname{supp}(\sigma_{\mathrm{fr}})$ with zero
      new external edges, deleting every $(\bigcup_{t < K} D_t)$-exclusive Steiner super-edge to
      load $0$ even when $D_t$ includes outside-ball terminals, and guaranteeing strict potential
      drop $\Delta\Phi < -\frac{3}{8} M \cdot \operatorname{walkEdgeCost}(W_{\mathrm{mid}})$ for all
      $M = \sum_{t < K} |D_t| \ge K \ge 25$.

23. **`SharedPaySteinerAbsorptionAndSpineFree.lean` — Discrete-Concavity Shared-Pay Steiner-Branch Absorption, Intermediate `IsEoptLocalMin` Arborescences, Coalesced-Spine Disjointness & `(L = 128, Factor 64)` Prefix Pruning**:
    * `harmonicSum_concavity_ineq`, `sharedPay_le_of_walkEdgeCost_and_boundedLoad`,
      `rosenthalPotential_steinerBranchSharedPayAbsorb_sub_le`,
      `scheduled_steinerBranch_sharedPay_abandon_or_absorb`: Proves `H(L') - H(L) ≤ (s - r) / L`
      for all `L' ≤ b + s`, `b + r ≤ L`, `0 < L`, replacing raw prefix walk cost by **Shapley shared
      payment** `∑ e ∈ P_br_pre(t), cost e / edgeLoad σ_fr e ≤ (1 / 32) * walkEdgeCost W_mid` in
      internal Steiner-branch full-ball absorption (`ΔΦ < -(3 / 8) M * walkEdgeCost W_mid`), and
      proves that factor-`2` active-tree closeness (`≤ 2 C`) plus load-`≤ 128` prefix cost
      (`≤ (1 / 64) C`) automatically implies shared payment `≤ (1 / 32) C`.
    * `isEoptLocalMin_posCost_dropUntil_eq`,
      `exists_isEoptLocalMin_posCost_enriched_superEdge_forest`,
      `disjoint_superEdge_visitors_of_eopt_shortcut_min`,
      `same_witness_close_superEdges_card_le_one_of_shortcut_min`: Lifts enriched degree-`2`
      super-edge arborescence extraction to *every* intermediate `IsEoptLocalMin` state and proves
      that any two distinct super-edges linked by an `E_opt`-safe witness connector below
      `min (walkCost (W u₁)) (walkCost (W u₂))` have strictly disjoint visitor sets.
    * `playerBoundedLoadCost`, `sum_playerBoundedLoadCost_le_mul_optSocialCost`,
      `boundedLoad128Prefix_superEdges_walkCost_sum_le`, `surviving_core_witness_sharedPay_le`:
      Eliminates all super-edges with `walkCost (W w) ≤ 64 * playerBoundedLoadCost 128 σ (wit w)`
      at cost `≤ 35598307983360 * OPT` and proves that every surviving active-tree-close super-edge
      automatically satisfies the `(1 / 32)` shared-payment bound.

24. **`TwoSidedHarmonicAndTwoWingAbsorption.lean` — Static Two-Sided Harmonic Overlap-to-Containment & Simultaneous Two-Wing (`Left + Right`) Shared-Pay Steiner-Branch Absorption**:
    * `leftHarmonicStart`, `twoSidedHarmonicIndexBall`, `leftHarmonicStart_trichotomy`,
      `rightHarmonicInterval_overlap_imp_twoSided_subset`,
      `small_twoSidedWings_rightHarmonicInterval_card_le_25`: Formalizes minimal valid left
      endpoints `leftHarmonicStart Ref cls α j ≤ j`, proves the left-boundary Case-1/Case-2
      trichotomy, and proves the general-graph static core of Freeman–Haney–Panigrahi (2016,
      Lemma 12): whenever `j₁ ≤ j₂ ≤ rightHarmonicEnd m Ref cls α j₁`,
      `leftHarmonicStart α j₂ ≤ j₁ ≤ j₂ ≤ rightHarmonicEnd α j₁ ≤ rightHarmonicEnd α j₂`, so the
      entire right ball `[j₁, rightHarmonicEnd α j₁]` is contained inside `twoSidedHarmonicIndexBall α j₂`
      (and whenever `(j - leftHarmonicStart α j) + (rightHarmonicEnd α j - j) < 25`, the right ball
      has cardinality `≤ 25` outright).
    * `twoWingSteinerAbsorbProfile`, `eoptConfined_twoWingSteinerAbsorbProfile`,
      `twoWingSteinerAbsorb_edgeLoad_eq_zero`,
      `rosenthalPotential_twoWingSteinerSharedPayAbsorb_sub_le`,
      `isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le`,
      `scheduled_twoWing_steinerBranch_sharedPay_abandon_or_absorb`: Generalizes frozen payment
      homogenization to arbitrary tour length `m` (including tripled tours `m = 3n` where every
      middle-copy terminal `j₀ ∈ [n, 2n)` has a full tour copy on both sides) and proves that
      whenever `25 ≤ K_L + K_R < n`—even if either wing individually has `< 25` or `0`
      terminals—freezing `a (j₀ % n)` guarantees either solo abandonment of `W_mid` back to load
      `0` inside `E_base` or simultaneous two-wing internal Steiner-branch absorption emptying
      every absorbed Steiner super-edge across **both** wings to load `0` with strict potential
      drop `ΔΦ < -(3 / 8) (M_L + M_R) * walkEdgeCost W_mid`.
25. **`PrefixFreeTwoWingAndTripledTourReduction.lean` — Prefix-Free All-Scale ($K \ge 1$) Two-Wing Absorption, Cross-Wing Root Sharing, Wrap-Around Full-Game Truncation, and Tripled-Tour Core-128 Master Reduction**:
    * `harmonicSum_succ_sub_one_le_half` ($H_{M+1} - 1 \le M / 2$ for all $M$),
      `sum_harmonicSum_tail_le_mul_sq_of_le_sum` ($\sum_{h \in F} H_{\sum_{t \in [h, K)} m_t} \le (\sum_{t < K} m_t) (H_{|F|})^2$
      with zero positivity condition on individual $m_t$),
      `rosenthalPotential_prefixFreeTwoWingAbsorb_sub_le`,
      `scheduled_prefixFree_twoWing_abandon_or_absorb`: Applies discrete harmonic concavity to
      every non-external edge of `(σ_fr i) \ E_ext`, completely removing both the
      `walkEdgeCost W_pre ≤ 2 * walkEdgeCost W_mid` prefix barrier and the `25 ≤ K_L + K_R`
      ball-size floor: for **every** `1 ≤ K_L + K_R < n` and relaxed branch-prefix shared pay
      `≤ (1 / 8) * ∑ e ∈ E_ext, cost e`, base-frozen descent either abandons `E_ext` to load `0`
      inside `E_base` or absorbs both wings with strict potential drop
      `ΔΦ < -(11 / 64) * M * ∑ e ∈ E_ext, cost e`.
    * `isBaseFrozenLocalMin_shared_vertex_suffix_eq`,
      `isBaseFrozenLocalMin_twoWing_anchor_cost_abs_sub_le` (`|C_{q(t₁)} - C_{q(t₂)}| ≤ (3 / 32) * 256^α`),
      `wrapAround_wing_truncation`, `fullGame_wrapAround_trajectory_cost_le` (`≤ (128 / 11) * OPT`
      across all wrap-around `K_L + K_R ≥ n` absorptions),
      `highMultiplicity_absorption_trajectory_cost_le`, and
      `tripledTour_twoSided_wrapAround_playerCost_le` (`C_p(σ) ≤ (17 / 256) * 256^α` whenever
      either `leftHarmonicStart = 0` or `rightHarmonicEnd = 3 * n` from `j₀ ∈ [n, 2n)`).
    * `multicast_priceOfStability_le_33024_of_card_le_128` (unconditional `priceOfStability ≤ 33024`
      for `Fintype.card Player ≤ 128`),
      `multicast_posCost_socialCost_le_of_tripledTour_core128_crowding`, and
      `multicast_priceOfStability_le_of_tripledTour_core128_crowding`: Upgrades the master
      reduction to the tripled tour `m = 3n` (`pos_mid p ∈ [n, 2n)`) and Core-128 super-edges
      (`129 ≤ load < n`, `64 * playerBoundedLoadCost 128 σ (wit w) < walkCost (W w)`), reducing an
      unconditional bound `priceOfStability ≤ 355983080163880 + 10 * C_wrap + 30720 * M₀ * multiScaleChargingConst`
      to `n ≥ 129` on `E_core128`.

26. **`MaximalRootAntichainAndScheduledTrajectory.lean` — Maximal-Arborescence-Root Antichain Partition, Quantifier-Free Concrete Two-Wing Absorption & Complete Finite Scheduled Equilibrium Trajectory**:
    * `isBaseFrozenLocalMin_posCost_dropUntil_eq`, `exists_isEoptLocalMin_confined`: Proves exact
      suffix walk coincidence `((σ a).1).dropUntil u = castDstWalk _ (((σ b).1).dropUntil u)` for
      all non-frozen players `a, b ≠ i_freeze` sharing any vertex `u` at any `IsBaseFrozenLocalMin`
      state of a strictly positive-cost multicast game, and constrained `E_opt`-local descent.
    * `exists_baseFrozen_maximalRoot_twoWing_partition`: Forms the global candidate pool of all
      anchor vertices across `q 0, …, q (K - 1)` with prefix shared pay `≤ (1 / 32) * C₀`, selects
      furthest-downstream roots `w_br t` minimizing remaining `dropUntil` length, and proves
      unconditionally: `w_br t ≠ r`, the **antichain property** (no non-frozen player visits two
      distinct roots `w_br t₁ ≠ w_br t₂`), downstream dominance over every `≤ (1 / 32) * C₀` vertex
      on `σ_fr (q t)`, cross-wing prefix shared pay `≤ (1 / 8) * C₀`, pairwise-disjoint full-root
      visitor partition `D t` (`q t ∈ D t`), exclusion of roots downstream of `E_ext`, and outgoing
      root-edge `e_root t` exclusivity.
    * `scheduled_concrete_twoWing_abandon_or_absorb`, `scheduled_twoWing_macro_step`,
      `exists_scheduled_twoWing_trajectory_equilibrium`: Eliminates all universal branch/partition
      quantifiers from `scheduled_prefixFree_twoWing_abandon_or_absorb`, guaranteeing at every step
      either solo abandonment to load `0` inside `E_base` or simultaneous two-wing absorption
      (`ΔΦ < -(11 / 64) * M * C₀`, emptying every `e_root t ∉ E_base_sub ∪ σ_act i` to load `0`),
      and constructs a complete finite potential-decreasing trajectory `σ 0 = σ₀, …, σ T` to a pure
      Nash equilibrium `σ T` with zero boundary-hitting scale-`≥ 2` activations (`0 < leftHarmonicStart`
      and `rightHarmonicEnd < 3 * n`), proper wing width `< n` on every non-wrap surviving
      scale-`≥ 2` step, and cumulative full-game wrap-around external ear cost `≤ (128 / 11) * OPT`.

27. **`LCATrimmedPrefixDeletionAndHybridTrajectory.lean` — Arborescence Subtree-Ear Cascades and LCA-Trimmed Same-Visitor Prefix Deletion**:
    * `isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil`,
      `isEoptLocalMin_subtreeEar_cascade_step`: Proves unique active-arborescence suffix routing at
      any `IsEoptLocalMin E_opt` state and combines single zero-load ear extraction with full
      visitor-group subtree-ear diversion (`ΔΦ < -(|Vis| - H_{|Vis|}) * walkEdgeCost E_ear`).
    * `lcaBridgeWalk_edges_subset`, `not_mem_lcaBridgeWalk_of_mem_both`,
      `lcaTwoWingAbsorb_edgeLoad_eq_zero`, `rosenthalPotential_lcaTwoWingAbsorb_sub_le`,
      `scheduled_lcaTrimmed_fullPrefix_abandon_or_absorb`: Replaces naive reverse-and-append
      bridges by LCA-trimmed bridges omitting every edge shared by consecutive prefix walks,
      emptying both every non-tour maximal-root outgoing edge `e_root t ∉ σ_act i` and every
      non-tour same-visitor prefix edge `e ∈ takeUntil (w_br t)` (`e ∉ σ_act i`) to load `0` with
      strict potential drop `ΔΦ < -(11 / 64) * M * C₀`.

28. **`HybridLCATrimmedMacroStep.lean` — Hybrid Subtree-Ear Cascade & LCA-Trimmed Two-Wing Macro-Step**:
    * `HasPostRelaxationLCADeletion`, `hybrid_lcaTrimmed_macro_step`: Combines high-load departure
      subtree-ear cascades (`5 ≤ L_ear ∧ 2 * H_n ≤ L_ear`) with two-wing full-game wrap-around,
      high-multiplicity (`H_n ≤ M_abs`), and proper-interior LCA-trimmed absorptions, preserving
      `IsEoptLocalMin E_opt` and post-relaxation load-`0` deletion across `E_opt`-confined descent.

29. **`HybridLCATrimmedTrajectory.lean` — Complete Finite Hybrid Equilibrium Trajectory & Continuous External Survival**:
    * `exists_hybrid_lcaTrimmed_trajectory_equilibrium`: Iterates `hybrid_lcaTrimmed_macro_step`
      from `σ₀` to a pure Nash equilibrium `σ T` with combined external ear cost
      `≤ (203 / 11) * socialCost σ₀` across high-load ear cascades (`≤ 1 * socialCost σ₀`),
      full-game wrap-arounds (`≤ (128 / 11) * socialCost σ₀`), and high-multiplicity absorptions
      (`≤ (64 / 11) * socialCost σ₀`), continuous survival `0 < edgeLoad (σ s) e` (`t + 1 ≤ s ≤ T`)
      from every active external edge's last activation `t < T`, and `HasPostRelaxationLCADeletion`
      on every surviving non-paid scale-`≥ 2` proper-interior step.

30. **`WeightedTourAndResidualTrajectoryReduction.lean` — Weighted Multi-Scale Harmonic Tour Charging & Direct Residual-Step Trajectory Reduction (`C_wrap = 0`)**:
    * `weighted_multiscale_harmonic_tour_charging_bound`: Generalizes
      `multiscale_crowded_harmonic_tour_charging_bound` from unweighted item-count crowding
      (`card ≤ M₀`) to weighted surviving-cost crowding
      `∑ e ∈ Ball(e₀), c_ext e ≤ W₀ * 256 ^ (α e₀ + 1)` via greedy left-to-right ball covering per
      dyadic fiber.
    * `hybrid_trajectory_socialCost_le_of_weighted_residual_crowding`: Connects
      `exists_hybrid_lcaTrimmed_trajectory_equilibrium` directly to
      `G.socialCost (σ T) ≤ (225 / 11 + 6 * W₀ * multiScaleChargingConst) * G.optSocialCost`,
      eliminating `E_wrap` (`C_wrap = 0`) unconditionally and reducing the final equilibrium bound
      purely to weighted surviving-cost crowding on residual proper-interior steps.

31. **`BoundedLoadTwoWingCoalescing.lean` — Bounded-Load ($1 \le L \le L_0$) LCA-Trimmed Two-Wing Coalescing Potential Drop**:
    * `harmonicSum_boundedLoad_coalesce_ineq`,
      `rosenthalPotential_boundedLoadGeneralTwoWingAbsorb_sub_le`,
      `rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le`: Generalizes LCA-trimmed two-wing
      absorption from load-`1`-only external sets `E_ext` to arbitrary bounded-load target edge sets
      `E_low ⊆ pathEdgeFinset (σ i)` (`∀ e ∈ E_low, edgeLoad σ e ≤ L₀`) whenever `2 * L₀ ≤ M`, with
      zero disjointness assumption between absorbed players and existing users of `E_low`, achieving
      negative potential gain `-(M / (2 * L₀ * (L₀ + 1))) * ∑ e ∈ E_low, G.cost e` to handle
      low-load portal entry (`2 ≤ edgeLoad ≤ L₀`).

32. **`AnchorGapMaximalRootPartition.lean` — External-Set-Free Maximal-Arborescence-Root Antichain Partition and Wing Connector Budget**:
    * `isBaseFrozenLocalMin_of_isEoptLocalMin`, `wing_harmonic_connector_budget_le`,
      `exists_anchorGap_maximalRoot_twoWing_partition`: Removes the load-`1` external-set hypothesis
      of `exists_baseFrozen_maximalRoot_twoWing_partition`, extracting a pairwise-disjoint
      maximal-arborescence-root antichain partition `(w_br, P_br_pre, E_br_suf, D, P_in)` at any
      `IsBaseFrozenLocalMin` (and hence any `IsEoptLocalMin E_opt`) profile purely from `0 < C₀` and
      two-wing anchor homogenization `|playerCost σ (q t₁) - playerCost σ (q t₂)| ≤ (3 / 32) * C₀`,
      alongside a reusable `M_W * (256 ^ β / 32)` wing connector harmonic-budget bound.

33. **`ShiftedBallBoundedLoadExclusion.lean` — Shifted-Scale Bounded-Load Two-Wing Ball Exclusion at `IsEoptLocalMin` Profiles**:
    * `isEoptLocalMin_boundedLoad_shiftedBall_exclusion`,
      `isEoptLocalMin_load128_shifted2Ball_width_lt_256`,
      `isEoptLocalMin_load19_shifted1Ball_width_lt_38`: Instantiates
      `rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le` directly at any `IsEoptLocalMin E_opt σ`
      profile (where `lcaTwoWingAbsorbProfile` is `EoptConfined E_opt σ`) at shifted dyadic scale
      `β = α - d` (`81 * L₀ * (L₀ + 1) < 128 * 256 ^ d`, `2 * L₀ < n`, `d + 2 ≤ α`), proving that
      no player `i = a (j₀ % n)` (`n ≤ j₀ < 2 * n`) can traverse a bounded-load (`≤ L₀`) edge subset
      `E_low ⊆ pathEdgeFinset (σ i)` of cost `≥ 256 ^ α` unless the shifted two-sided harmonic ball
      is strictly interior (`0 < leftHarmonicStart (α - d) j₀` and
      `rightHarmonicEnd (3 * n) (α - d) j₀ < 3 * n`, zero wrap-around) and has total two-wing width
      `< 2 * L₀` (`< 256` at `L₀ = 128, d = 2`; `< 38` at `L₀ = 19, d = 1`).

34. **`ShiftedScaleSuperEdgeCharging.lean` — Shifted-Scale Bounded-Width Multi-Scale Charging & Historical Bounded-Load Witness Elimination**:
    * `shifted_ball_bounded_width_charging_bound`,
      `historical_boundedLoad_witness_superEdges_cost_le`: Proves that any super-edge subset whose
      shifted right harmonic intervals (`α w - d`) are strictly interior with integer width
      `< W_width` and per-index fiber multiplicity `≤ B_idx` has total cost across all dyadic scales
      bounded by `(W_width * B_idx * 256 ^ d) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s`, and
      combines this with `isEoptLocalMin_boundedLoad_shiftedBall_exclusion` and
      `witness_same_class_close_superEdges_card_le_512` to bound *all* active-tree-close super-edges
      (`≥ 256 ^ (d + 3)`) whose witness ever traversed load-`≤ L₀` edges of cost `≥ 256 ^ (α w - 1)`
      at any historical `IsEoptLocalMin E_opt` state (including all backward-caterpillar and
      bounded-load portal chain assemblies) by `O(1) * OPT` with zero wrap-around.

## Remaining Gap to an Unconditional Headline Theorem

With unconditional `priceOfStability ≤ 33024` for $n \le 128$ (and $O(L_0^2)$ for any fixed $n \le 2 L_0$),
the complete hybrid trajectory (`exists_hybrid_lcaTrimmed_trajectory_equilibrium`), and historical
shifted-scale bounded-load witness elimination (`historical_boundedLoad_witness_superEdges_cost_le`
in `ShiftedScaleSuperEdgeCharging.lean`, eliminating both `E_wrap` and crowding across all
bounded-load $\le 128$ chain assemblies at every intermediate `IsEoptLocalMin E_opt` state), closing
an unconditional $O(1)$ upper bound reduces solely to super-edges in the intermediate-load window
($129 \le L < 2 H_n$) whose final witness never carried load-$\le 128$ edges of cost
$\ge 256^{\alpha - 1}$ at any `IsEoptLocalMin E_opt` trajectory state.

- `ArborescenceEarTransfer.lean` — loop-free bypass decomposition and visitor-prefix disjointness for single zero-load external ears on `IsEoptLocalMin` arborescences.
- `ClosestVisitorEarTransfer.lean` — minimum-external-cost critical-ear selection (`IsCriticalZeroLoadExtEar`), closest-visitor transfer, and `(Vis.card : ℝ) * walkEdgeCost E_ear < walkEdgeCost P_ab`.
- `StoppedRootPrefixHelpers.lean` — heavy-chain-stopped root prefix validity (`IsStoppedRootPrefixValid`), prefix closure, and external-edge stopping (`ext_edge_of_stoppedRoot_step`).
- `StoppedRootChainDeletion.lean` — earliest-hit outside-visitor assignment and load-`0` internal outgoing-edge deletion on heavy same-visitor chains (`stoppedRoot_heavyChain_exists_deleted_edge`).
- `StoppedRootDirectAnchorAbsorption.lean` — scheduled direct-anchor heavy-chain-stopped two-wing abandon-or-absorb step (`scheduled_stoppedRoot_directAnchor_abandon_or_absorb`) eliminating the `lcaBridgeWalk` backward-walking loophole.
