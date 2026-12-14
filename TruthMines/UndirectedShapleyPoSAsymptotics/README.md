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
  valid in arbitrary graphs for $c(e_v) \ge 64\,\operatorname{dist}_G(v, V(T^\star))$) and
  quasi-bipartite far-Steiner charging (`Lemma 11`).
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
`sorry`, and zero `native_decide`, this package establishes five general structural modules:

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

4. **`GuardedDynamics.lean` — Reachable Priority Descent & Homogenized First-Activation Provenance**:
   * `PriorityStep`, `no_priorityStep_iff`, `exists_priority_trajectory_equilibrium`: Fixes the
     reference edge set $E_{\mathrm{opt}} = \operatorname{supp}(\sigma_0)$ and prioritizes
     $E_{\mathrm{opt}}$-confined potential-decreasing moves (Phase A, adding zero edges outside
     $E_{\mathrm{opt}}$), permitting single-player external deviations (Phase B) *only* when the
     current profile is already an $E_{\mathrm{opt}}$-confined local potential minimum
     (`IsEoptLocalMin`). Constructs an explicit finite trajectory `traj` from $\sigma_0$ to a
     *single* witness $\sigma_\star$ that is simultaneously a full pure Nash equilibrium of $G$
     (`G.IsPureNash`) and `IsEoptLocalMin` (hence constant-`1` homogenized along all
     $\operatorname{supp}(\sigma_\star) \cup E_{\mathrm{opt}}$ chains and group-reroute stable on
     $E_{\mathrm{opt}}$).
   * `priority_chain_first_activation`: Every external edge $e \notin E_{\mathrm{opt}}$ used in
     $\sigma_\star$ has an explicit load-`0 -> 1` first-activation step `traj[t] -> traj[t + 1]`
     along `traj` from an already-homogenized profile `traj[t]` via a single-player deviation with
     solo activation budget $< C_i(\text{traj}[t])$.

5. **`SteinerContraction.lean` — General-Graph Branching Steiner Contraction ($\gamma < 1$)**:
   * `distToVertexSet`, `distToVertexSet_le_add_walkCost`, `steiner_branching_contraction_bound`,
     `far_steiner_superEdges_le_nine_mul_close`: Eliminates the quasi-bipartite hypothesis of
     Freeman–Haney–Panigrahi (2016, Lemma 11) across the entire regime
     $c(E_v) \le \gamma\,\operatorname{dist}_G(v, U)$ ($0 \le \gamma < 1$) on arbitrary undirected
     graphs by averaging the triangle inequality across $\ge 2$ children of each degree-2-contracted
     branching Steiner vertex:
     $$\sum_{v \in C} c(E_v) \le \frac{1 + \gamma}{1 - \gamma} \sum_{w \in B \setminus C} \bigl(\operatorname{dist}_G(w, U) + c(E_w)\bigr).$$
     At $\gamma = 1/2$, every far-Steiner branching forest costs at most $9$ times its
     $1/2$-close or terminal bottom boundary.

## Remaining Gap to the Headline Resolution

Combining Freeman–Haney–Panigrahi's general-graph close-edge bound ($c(E_v) \ge 64\,\delta(v)$) with
`far_steiner_superEdges_le_nine_mul_close` ($c(E_v) \le \frac{1}{2}\,\delta(v)$) isolates the entire
general-multicast $O(1)$ vs. $\omega(1)$ question to branching Steiner super-edges in the bounded
aspect-ratio window $\frac{1}{2}\,\delta(v) < c(E_v) \le 64\,\delta(v)$ (exemplified by dyadic-wave
Steiner trees $T_{\mathrm{wave}}$, where global potential minimization picks $T_{\mathrm{wave}}$ at
cost $\Theta(\log\log n)\,\operatorname{OPT}$). Closing a universal $O(1)$ upper bound requires
charging the bounded-window edges activated along the `PriorityStep` trajectory
(`exists_priority_trajectory_equilibrium` + `priority_chain_first_activation`, including any
re-activations) against $\operatorname{OPT}$; conversely, an $\omega(1)$ lower bound requires an
instance where *every* pure Nash equilibrium incurs superconstant cost in this window.
