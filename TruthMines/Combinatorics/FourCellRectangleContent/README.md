# Resolution of the Four-Cell Rectangle-Content Conjecture

This package resolves **Problem 3 ("The four-cell lemma / rectangle-content bound")** of
[Ruhollah Majdoddin, *Lowered crossover points of Anthropic's subexponential 3-SAT algorithm*](https://arxiv.org/abs/2610.41622)
(`arXiv:2610.41622v1`, §4.4, §4.8, and §5 Problem 3) in the affirmative over every field $F$, for
every finite nonempty bond alphabet $A$, arbitrary finite nonempty internal cell state spaces
`Loc z`, and **arbitrary over-full pieces** across the merge cuts.

## Verbatim Conjecture and Claim-to-Lean Parity

In Majdoddin's rewrite-and-merge model (`arXiv:2610.41622v1`, Definition 4.2 and §4.3):

* **Four-cell reduction (§4.3)**: Under two merges $P_1, P_2$, any configuration $C$ meeting at
  most two groups of each merge falls into four cells $\{00, 01, 10, 11\}$ ("times a factor
  internal to the cells") as the graph tensor $f_C$ of a four-cell multigraph with edge
  multiplicities $d$ ($00 \leftrightarrow 11$), $a$ ($01 \leftrightarrow 10$), $v_1$
  ($00 \leftrightarrow 10$), $v_2$ ($01 \leftrightarrow 11$), $h_1$ ($00 \leftrightarrow 01$),
  and $h_2$ ($10 \leftrightarrow 11$), crossed by Merge 1 ($S_1 = \{00, 01\} \mid \{10, 11\}$,
  $r_1 = d + a + v_1 + v_2$ edges) and Merge 2 ($S_2 = \{00, 10\} \mid \{01, 11\}$,
  $r_2 = d + a + h_1 + h_2$ edges).
* **Block identities `(L2)` and cost `(L4)`**: On each block of $m$ bits ($|A| = 2^m$), `(L2)`
  writes $\alpha f_C = \sum_{i \in I} \pi_i$ ($\alpha \neq 0$, $|I| \le 2^{o(m)}$), and `(L4)`
  charges each piece $\pi_i$ its $\log_2$ flattening rank
  $\mathrm{c}_k(\pi_i) = \log_2 \operatorname{rank}(\pi_i; S_k)$ across merge $S_k$. In
  Proposition 4.6 ($\mathrm{c} \ge rm - \log_2 |I_C|$) and Lemma 4.11
  ($\mathrm{c}_1 \ge r_1 m - 2\log_2 |I_C|$, $\mathrm{c}_2 \ge r_2 m - 2\log_2 |I_C|$ for at most
  three nonempty cells), per-block bounds hold up to an additive $O(\log_2 |I_C|)$ term.
* **Over-full pieces (§4.4)**: Because cell legs retain both endpoints of edges internal to a
  merge side (e.g., $h_1$ lies inside $\{00, 01\}$ of $S_1$), side $\{00, 01\}$ of $S_1$ has
  dimension $|A|^{v_1 + v_2 + 2h_1} |\mathrm{Loc}(00)| |\mathrm{Loc}(01)|$ ($= 2^{m(v + 2h_1)}$ on
  the $4$-cycle when $\mathrm{Loc} = \mathrm{Unit}$), so an individual piece $\pi_i$ can have
  flattening rank exceeding $|A|^{r_1}$ or $|A|^{r_2}$.
* **Verbatim statements in `arXiv:2610.41622v1`**:
  - **§4.4**: *"The smallest open case of a general statement is $K_4$ minus a diagonal ($d = 1$,
    $a = 0$, $v_1 = v_2 = h_1 = h_2 = 1$): we argue that the known flattening inequalities and the
    functional with $\theta = 1/2$ on the two ends of the diagonal allow a family that saves one
    bit per block under each merge, and whether such a family exists is open. ... The conjectured
    general form (we call it the rectangle-content bound) would say that only $\min(d, a)$ bits of
    a four-cell configuration can be traded between the two merges, one for one, and that $v$-,
    $h$- and excess diagonal edges always pay in full; for $d = a = 1$ it is the floor
    $\rho \ge 1/2$ of Proposition 4.8."*
  - **§4.8**: *"The rectangle-content bound of Section 4.4, that only $\min(d, a)$ bits of a
    four-cell configuration can be traded, is open. Its smallest open case is $K_4$ minus a
    diagonal; the $4$-cycle is open when over-full pieces are allowed."*
  - **§5 Problem 3**: *"3. The four-cell lemma. Does a configuration on all four cells of two
    merges trade at most its rectangle content? The smallest open case is $K_4$ minus one
    diagonal."*

### Why the Lean theorems match the conjecture

Decompose $r_1 = (|d - a| + v_1 + v_2) + 2\min(d, a)$ and
$r_2 = (|d - a| + h_1 + h_2) + 2\min(d, a)$, where the $\min(d, a)$ rectangles comprise
$2\min(d, a)$ crossing diagonal edges. At $d = a = 1, v = h = 0$ ($r_1 = r_2 = 2$,
$\min(d, a) = 1$), Proposition 4.8 gives the mixture curve $(2\theta, 2(1 - \theta))$ for
$\theta \in [0, 1]$, attaining $(1, 1) = (r_1 - \min(d, a), r_2 - \min(d, a))$ at $\theta = 1/2$
($\rho \ge 1/2$). The Lean formalization matches every component of the conjecture:

* `CellMultigraph.CellLeg` ([Proof/OrientedMixedFlattening.lean](Proof/OrientedMixedFlattening.lean)) equips
  each cell $z \in \{00, 01, 10, 11\}$ with a finite nonempty internal state space `Loc z` plus all
  incident edge endpoint copies (`leftVal`, `rightVal`), and `CellTensor` places no rank bound on
  pieces $\pi_i$, permitting arbitrary over-fullness across $S_1$ and $S_2$.
* `fourCell_discrete_trade_spectrum` ([Proof/RectangleContent.lean](Proof/RectangleContent.lean)) proves for
  every integer $0 \le k \le 2\min(d, a)$ that a **single piece** $i \in I$ simultaneously satisfies
  $$|A|^{r_1 - k} \le |I| \cdot \operatorname{rank}(M_1(\pi_i)), \qquad |A|^{r_2 - (2\min(d,a) - k)} \le |I| \cdot \operatorname{rank}(M_2(\pi_i)).$$
* `fourCell_midpoint_simultaneous_bound` and `fourCell_midpoint_log_rank_bound` ($k = \min(d, a)$)
  give a **single piece** $i \in I$ simultaneously satisfying
  $$(r_1 - \min(d, a)) \log_2 |A| - \log_2 |I| \le \log_2 \operatorname{rank}(M_1(\pi_i)),$$
  $$(r_2 - \min(d, a)) \log_2 |A| - \log_2 |I| \le \log_2 \operatorname{rank}(M_2(\pi_i)),$$
  extending Lemma 4.11 to all four cells (with additive loss $\log_2 |I|$ instead of
  $2\log_2 |I_C|$) and proving that at most $\min(d, a)$ bits per block string can be saved
  simultaneously under both merges.
* `fourCell_no_trade_of_rectContent_zero`, `k4MinusDiagonal_no_trade`, and
  `fourCycle_no_trade_overfull` settle $\min(d, a) = 0$ and both named open benchmark cases ($K_4$
  minus one diagonal and the $4$-cycle with over-full pieces).
* `fourCell_continuous_mixture_trade_bound` proves the Proposition 4.8 adversary mixture bound for
  every $\theta \in [0, 1]$: $v$-, $h$-, and excess diagonal edges $|d - a|$ pay in full under
  every mixture weight, while the $\min(d, a)$ rectangles trade cost one-for-one along
  $((|d - a| + v_1 + v_2) + 2\theta\min(d, a),\ (|d - a| + h_1 + h_2) + 2(1 - \theta)\min(d, a))$
  up to $-\log_2 |I|$.

## Proof Method: Oriented Sub-Cell Mixed Flattening

Cell-grouped 4-party rank inequalities and quantum functionals $F^\theta$ treat each cell
$z \in \{0, 1\}^2$ as an atomic party and therefore cannot exclude over-full pieces. Instead,
`Proof/OrientedMixedFlattening.lean` splits the edge sub-legs *inside* each cell according to a chosen
active edge subset $S \subseteq E$ and orientation $\mathrm{dir} : E \to \mathrm{Bool}$, sending
each active edge's head copy to the mixed-matrix row and its tail copy to the column. On $f_G$ this
restricts to the $|A|^{|S|} \times |A|^{|S|}$ identity matrix (`mixedMatrix_smul_graphTensor`),
whereas each backward active edge across merge $m$ leaks one bond factor $|A|$ onto rows and one
onto columns (`HasRankLe.cross_index_penalty`), bounding the mixed rank of $\pi_i$ by
$|A|^{|S| - r_m^+ + r_m^-} \operatorname{rank}(\mathrm{mergeMatrix}_m(\pi_i))$ regardless of
over-fullness (`exists_piece_uniform_polarized_rank_bound`).

## Verification

```sh
lake build TruthMines.Combinatorics.FourCellRectangleContent.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Combinatorics/FourCellRectangleContent/Statement.lean \
  TruthMines/Combinatorics/FourCellRectangleContent/Theorem.lean \
  TruthMines/Combinatorics/FourCellRectangleContent/Proof/OrientedMixedFlattening.lean \
  TruthMines/Combinatorics/FourCellRectangleContent/Proof/RectangleContent.lean
python3 tools/check_concepts.py
```

Landmark record: [`landmarks/four-cell-rectangle-content.json`](../../../landmarks/four-cell-rectangle-content.json).
