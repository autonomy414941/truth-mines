# Improved Lower Bounds on the Price of Stability of Undirected Shapley Network Design Games

## Problem and Prior Art

In an undirected Shapley network design game (Anshelevich, Dasgupta, Kleinberg, Tardos, Wexler,
and Roughgarden, *FOCS* 2004 / *SIAM J. Comput.* 38(4):1602–1623, 2008), each player selects a
simple path connecting a source–destination terminal pair in a finite simple undirected graph with
nonnegative edge costs, and the cost of each used edge is split equally among the players whose
paths traverse it. Because the game admits Rosenthal's exact potential function, at least one pure
Nash equilibrium always exists; the **Price of Stability** (`priceOfStability`) is the ratio
between the minimum social cost over all pure Nash equilibria and the minimum social cost over all
feasible strategy profiles.

For multi-source undirected Shapley network design games, the standing best lower bound in the
literature is

$$\frac{348}{155} \approx 2.24516129,$$

established by Bilò, Caragiannis, Fanelli, and Monaco (*SAGT* 2010, LNCS 6386, pp. 90–101;
*Theory of Computing Systems* 52(4):668–686, 2013) via a recursive block gadget with $m = 3$ floor
segments and $p = 2$ overlapping length-2 chords, and re-confirmed as the best known lower bound in
December 2026 (Mamageishvili, *Random Group Rerouting in Network-Design Games*, `arXiv:2612.09624`).

## Main Results

`TruthMines/Results/ShapleyNetworkDesignPoS/Main.lean` proves two pure-kernel Lean 4 lower-bound theorems
(`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`):

1. **`exists_shapleyNetworkGame_pos_gt_seven_thirds`**: There exists a finite simple undirected
   Shapley network design game `G` with distinct player terminals, strictly positive edge costs on
   every graph edge, and positive optimal social cost satisfying

   $$\frac{7}{3} < \operatorname{PoS}(G),$$

   realized explicitly by the depth-$t = 8$, $\varepsilon = 1$ instance `posGame 8 1`
   ($\operatorname{PoS} \ge \frac{37042}{15875} - \frac{21167}{15875}\left(\frac{33}{160}\right)^8 > \frac{7}{3} \approx 2.33333333 > \frac{348}{155}$).

2. **`exists_shapleyNetworkGame_pos_ge_sub`**: For every $\delta > 0$, there exists a finite simple
   undirected Shapley network design game `G` with distinct player terminals, strictly positive
   edge costs on every graph edge, and positive optimal social cost satisfying

   $$\frac{39745444}{17025863} - \delta \le \operatorname{PoS}(G) \qquad \left(\frac{39745444}{17025863} \approx 2.3344158237\right).$$

## Construction and Proof Architecture

Each recursive block replaces an active edge of scale $c$ by $k = 6$ series copies of an 8-vertex
overlapping-chord gadget with $m = 7$ floor segments $(0,1),\dots,(6,7)$ (each subdivided into
$k = 6$ sub-edges) and $p = 4$ length-4 chords $(0,4), (1,5), (2,6), (3,7)$. The gadget edge-weight
family $x(\varepsilon) = (1 - \varepsilon) x_0 + \varepsilon x_1$ and recursive attenuation ratio
$\alpha(\varepsilon) = (1 - \varepsilon)\alpha_0 + \varepsilon \alpha_1$ ($\varepsilon \in (0, 1]$)
interpolate between the exact rational LP boundary

$$x_0 = \frac{(1283472,\,2254752,\,5470640,\,1571104,\,3630720,\,3250992,\,3993150;\;4914192,\,4914192,\,4322640,\,4139590)}{21454830}, \quad \alpha_0 = \frac{4428967}{21454830}$$

and the strict interior witness

$$x_1 = \frac{(1198,\,2102,\,5099,\,1463,\,3385,\,3032,\,3721;\;4579,\,4579,\,4028,\,3856)}{20000}, \quad \alpha_1 = \frac{4125}{20000} = \frac{33}{160}.$$

* `Defs.lean` — Standard finite undirected `ShapleyNetworkGame`, Rosenthal's potential
  (`exists_isPureNash`), and `priceOfStability`.
* `Properness.lean` — Pairwise acyclicity (`nash_pair_isAcyclic`) and common sub-path uniqueness
  (`nash_subpath_eq`) in any pure Nash equilibrium under positive edge costs.
* `GadgetCheck.lean` — Pure-kernel (`by decide`) finite certification over all pairwise-proper
  4-chord profiles and external crossings (`gadget_h0_equilibrium`, `gadget_h_pos_bound`).
* `TwoTerminal.lean` — Crossing and escape sub-path extraction across two-terminal interior cuts.
* `RecursiveGraph.lean` — Recursive depth-$t$ graph `posGraph t`, game `posGame t ε`, two-terminal
  cuts at block/gadget/segment granularity, direct-profile social cost, and bottom-floor spanning
  tree upper bound $\operatorname{OPT} \le \alpha(\varepsilon)^{-t}$.
* `BlockInduction.lean` — Edge-cut classification, series-chain crossing lemmas, gadget path
  projection to `genVPaths`, and floor sub-edge non-increasingness (`floor_choice_step`).
* `GadgetBridge.lean` — Single-gadget equilibrium cost translation (`singleGadget_analysis`), chord
  confinement (`chord_confined_step`), and full bottom-up block induction (`blockInvariant_all`).
* `Main.lean` — Top-down uniqueness proving every pure Nash equilibrium uses all direct edges
  (`posGame_nash_all_direct`), yielding the closed-form lower bound `posGame_priceOfStability_ge`
  and both headline theorems.
