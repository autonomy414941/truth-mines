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
`sorry`, and zero `native_decide`, this package establishes seven general structural modules:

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
   * `PriorityStep`, `no_priorityStep_iff`, `exists_priority_trajectory_equilibrium`: Fixes the
     reference edge set $E_{\mathrm{opt}} = \operatorname{supp}(\sigma_0)$ and prioritizes
     $E_{\mathrm{opt}}$-confined potential-decreasing moves (Phase A, adding zero edges outside
     $E_{\mathrm{opt}}$), permitting single-player external deviations (Phase B) *only* when the
     current profile is already an $E_{\mathrm{opt}}$-confined local potential minimum
     (`IsEoptLocalMin`). Constructs an explicit finite trajectory `traj` from $\sigma_0$ to a
     *single* witness $\sigma_\star$ satisfying `G.IsPureNash`, `IsEoptLocalMin`, and
     $\Phi(\sigma_\star) \le \Phi(\sigma_0)$.
   * `priority_chain_first_activation`, `priority_chain_last_activation`: Every surviving external
     edge $e \in \operatorname{supp}(\sigma_\star) \setminus E_{\mathrm{opt}}$ has a *final*
     load-`0 -> 1` Phase-B activation step `traj[t] -> traj[t + 1]` at an already-homogenized state
     `traj[t]` ($\Phi(\text{traj}[t]) \le \Phi(\sigma_0)$) after which $\operatorname{load}(\text{traj}[s], e) \ge 1$
     persists uninterruptedly for all $t + 1 \le s < |\text{traj}|$ — partitioning
     $\operatorname{supp}(\sigma_\star) \setminus E_{\mathrm{opt}}$ by final activation step with
     zero re-activation multiplicity.
   * `isEoptLocalMin_playerCost_le_walkEdgeCost`, `priority_activation_homogenization_ball_bound`:
     At every `IsEoptLocalMin` activation state $\sigma_t$, every player $i$'s pre-activation
     payment is capped by $c(W)$ along any $\operatorname{supp}(\sigma_t) \cup E_{\mathrm{opt}}$
     walk $W : \operatorname{src}(i) \to \operatorname{dst}(i)$, and if $K$ distinct players lie
     within $E_{\mathrm{opt}}$-homogenization radius $\theta \, c_{\mathrm{new}}$ of the activating
     player, then $K (1 - \theta) c_{\mathrm{new}} < \operatorname{socialCost}(\sigma_t) \le \Phi(\sigma_0)$.

5. **`SteinerContraction.lean` — General-Graph Branching Steiner Contraction ($\gamma < 1$)**:
   * `distToVertexSet`, `distToVertexSet_le_add_walkCost`, `steiner_branching_contraction_bound`,
     `far_steiner_superEdges_le_nine_mul_close`: Eliminates the quasi-bipartite hypothesis of
     Freeman–Haney–Panigrahi (2016, Lemma 11) across the entire regime
     $c(E_v) \le \gamma\,\operatorname{dist}_G(v, U)$ ($0 \le \gamma < 1$) on arbitrary undirected
     graphs:
     $$\sum_{v \in C} c(E_v) \le \frac{1 + \gamma}{1 - \gamma} \sum_{w \in B \setminus C} \bigl(\operatorname{dist}_G(w, U) + c(E_w)\bigr)$$
     (factor $9$ at $\gamma = 1/2$).

6. **`CriticalEar.lean` — General-Graph Critical Ear Transfer, Follower Cascade & Load-`1` Ear Dichotomy**:
   * `playerCost_update_eq_sum_marginalPrice`, `improving_deviation_transfer_at_shared_vertex`:
     Generalizes critical-ear extraction (Freeman–Haney–Panigrahi 2016, Lemma 10) from
     quasi-bipartite graphs to arbitrary undirected graphs with unrestricted Steiner–Steiner edges.
   * `follower_cascade_at_shared_suffix`: Proves that any strictly improving outward suffix switch
     at an active vertex $u$ immediately induces a strictly improving follow-move for every other
     player sharing that suffix.
   * `ear_cost_le_four_mul_connector_of_no_absorb_or_abandon`,
     `load_one_ear_absorb_or_abandon_dichotomy`: Generalizes the load-`1` close-ear
     absorption/deletion trigger (Freeman–Haney–Panigrahi 2016, Lemma 7) to arbitrary multi-edge
     Steiner ears $E_v$, cancelling post-ear suffix payments identically to force either neighbor
     absorption (`load 1 -> 2`) or ear abandonment (`load 1 -> 0`) whenever $c(E_v) > 4 c(Q)$.

7. **`EulerTourCharging.lean` — Multi-Source Nash Load-Decay and Bounded-Load Charging**:
   * `nash_chain_telescoping_bound`, `nash_active_edges_inv_load_sq_le` (extending
     Fiat, Kaplan, Levy, and Olonetsky, *ICALP* 2006, and Lee and Ligett, *SODA* 2013, to general
     multi-source connector chains): For *every* pure Nash equilibrium $\sigma$,
     $$\sum_{e \in \bigcup_{j \le k} \sigma(a_j)} \frac{c(e)}{x_e(x_e + 1)} \le c(P_{\mathrm{last}}) + \sum_{j < k} \bigl(c(Q^{\mathrm{src}}_j) + c(Q^{\mathrm{dst}}_j)\bigr).$$
   * `bounded_load_edges_cost_le_of_nash`, `potential_bounded_nash_socialCost_le`,
     `exists_priority_equilibrium_with_load_split_bound`: Bounds all active edges of load $\le L$
     across *all* Steiner regimes (including every bounded-load edge in the intermediate band
     $\frac{1}{2}\,\delta(v) < c(E_v) \le 64\,\delta(v)$) by $L(L+1)$ times the connector-tour
     cost, and combines this with $\Phi(\sigma_\star) \le \Phi(\sigma_0)$ on loads $> L$.

## Remaining Gap to the Headline Resolution

With re-activation multiplicity eliminated via `priority_chain_last_activation`, far Steiner
branching ($c(E_v) \le \frac{1}{2}\,\delta(v)$) bounded by `far_steiner_superEdges_le_nine_mul_close`,
close load-`1` ears ($c(E_v) > 4\,c(Q)$) governed by `load_one_ear_absorb_or_abandon_dichotomy`,
and all bounded-load edges ($x_e \le L$) across every regime bounded by
`bounded_load_edges_cost_le_of_nash`, the general-multicast $O(1)$ vs. $\omega(1)$ question is
narrowed strictly to **high-load ($x_e = \omega(1)$) branching Steiner super-edges in the
intermediate window $\frac{1}{2}\,\delta(v) < c(E_v) \le 64\,\delta(v)$ on non-uniform optimal
Steiner trees $T^\star$** (on uniform trees, `priority_activation_homogenization_ball_bound`
restricts solo activation of dyadic-wave bands; on non-uniform $T^\star$ with heavy boundary cuts,
closing $O(1)$ requires charging multiple intermediate-window ears against heavy $T^\star$ boundary
edges without overlap, while an $\omega(1)$ lower bound requires trapping *every* pure Nash
equilibrium in high-load intermediate-window cascades).
