# `(8, 9)`-Cage Order Upper Bound (`n(8, 9) ≤ 34,453`)

## Problem Statement and Literature Context

For integers $k \ge 3$ and $g \ge 3$, a **`(k, g)`-graph** is a finite $k$-regular simple graph of exact girth $g$, and the **cage problem** (Tutte 1947; Erdős and Sachs 1963; MSC `05C35`) asks for the minimum order $n(k, g)$ of a $(k, g)$-graph (a **`(k, g)`-cage**). For odd girth $g = 2d + 1 = 9$ and degree $k = 8$, the Moore tree lower bound is

$$M(8, 9) = 1 + 8 \sum_{i = 0}^{3} 7^i = 1 + 8 + 56 + 392 + 2{,}744 = 3{,}201,$$

strengthened to $n(8, 9) \ge 3{,}202$ by the Bannai–Ito (1973) and Damerell (1973) non-existence theorem for Moore graphs of diameter $d \ge 3$, and further to $n(8, 9) \ge 3{,}203$ by Bannai and Ito's (1981) non-existence theorem for regular graphs of excess one.

Classical cage surveys and censuses (Exoo and Jajcay, Dynamic Survey `#DS16`; House of Graphs cages meta-directory; Exoo, Goedgebeur, Jooken, Stubbe, and Van den Eede, `arXiv:2511.07247`) leave the $(8, 9)$ entry open below the split Cayley generalized hexagon $H(7)$ of order $n(8, 12) = 2(1 + 7 + 7^2 + 7^3 + 7^4 + 7^5) = 39{,}216$ ($n(8, 9) \le 39{,}213$ via Sauer's strict girth monotonicity $n(k, g) < n(k, g + 1)$). More recent public record tables improve this classical benchmark in two steps: **Leaps in Bounds** (`cage-8-9`) records S. Taghiyev's verified $38{,}871$-vertex $(8, 9)$-graph ($n(8, 9) \le 38{,}871$), and **Quantavane** (November 2026) constructs an $8$-regular graph of exact girth $10$ on $(7^3 - 1)(2 \cdot 7^2 + 2 \cdot 7 + 1) = 38{,}646$ vertices by ideal-subhexagon excision from $H(7)$ ($n(8, 10) \le 38{,}646$), which implies $n(8, 9) \le 38{,}645$ by Sauer's girth monotonicity:

| $(k, g)$ | Known Lower Bound | Prior Best Upper Bounds | New Certified Upper Bound | Margin Over Prior Best |
| :--- | :--- | :--- | :--- | :--- |
| `(8, 9)` | `3,203` (Moore `3,201` + Bannai–Ito 1973, 1981) | `38,645` (Sauer monotonicity from Quantavane `n(8, 10) ≤ 38,646`); `38,871` (Taghiyev `(8, 9)`-graph, Leaps in Bounds); `39,213` (Sauer monotonicity from $H(7)$ `n(8, 12) = 39,216`) | **`34,453`** | **`-4,192` vertices** vs. `38,645` (`-4,418` vs. Taghiyev `38,871`; `-4,760` vs. $H(7)$ excision `39,213`) |

## Main Formalized Results

All definitions are grounded directly on Mathlib's `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.egirth`, and `SimpleGraph.girth`, and checked in the Lean 4 kernel (`decide`, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

1. **`cageOrder_8_9_le_34453` / `cageOrderBound8_9_proved`** (`Witness8_9.lean`, `Questions.lean`):
   $$n(8, 9) \le 34{,}453$$
   established by an explicit connected `8`-regular simple Cayley graph `witnessGraph` on the `34,453`-element Frobenius group $C_{263} \rtimes C_{131}$ with exact extended girth `witnessGraph.egirth = 9` and exact girth `witnessGraph.girth = 9`.
2. **Half-Girth Non-Backtracking Cayley Bridge (`le_egirth_of_nbWords_nodup`)** (`GirthBridge.lean`):
   Proves for arbitrary finite groups $G$ and symmetric identity-free generating lists $S$ that if all non-backtracking words of length at most $d$ over $S$ map to pairwise distinct group elements, then `(2 * d + 1 : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth` (via left-translation automorphism to $1 \in G$ and midpoint path decomposition into `w.take (L / 2)` and `(w.drop (L / 2)).reverse`).
3. **Exact Girth Cycle Certification (`egirth_eq_and_girth_eq_of_cycleSteps`)** (`GirthBridge.lean`):
   Combines `(g : ℕ∞) ≤ Γ.egirth` with an explicit closed step list of length $g \ge 3$ whose vertex tail support is duplicate-free to establish both `Γ.egirth = g` and `Γ.girth = g`.

## Construction Overview

Let $G = C_{263} \rtimes C_{131}$ be the Frobenius group of order $263 \times 131 = 34{,}453$ with group law

$$(x_1, y_1) \cdot (x_2, y_2) = \bigl((x_1 + 2^{y_1} x_2) \bmod 263,\ (y_1 + y_2) \bmod 131\bigr),$$

using $\operatorname{ord}_{263}(2) = 131$ ($263 = 2 \cdot 131 + 1$, both $131$ and $263$ prime). Encoding $(x, y) \in \mathbb{Z}_{263} \times \mathbb{Z}_{131}$ as $131 x + y \in \{0, \dots, 34{,}452\}$, the four generators

$$g_1 = 22{,}277 = (170, 7), \quad g_2 = 9{,}632 = (73, 69), \quad g_3 = 20{,}777 = (158, 79), \quad g_4 = 6{,}097 = (46, 71)$$

have non-involutory $y$-coordinates ($\not\equiv 0 \pmod{131}$), yielding an $8$-element inverse-closed generating set

$$S = \{22{,}277,\ 1{,}565,\ 9{,}632,\ 27{,}048,\ 20{,}777,\ 4{,}506,\ 6{,}097,\ 29{,}797\}.$$

* **Connectivity**: The commutator $c = g_1 g_2 g_1^{-1} g_2^{-1} = (189, 0)$ generates the normal subgroup $C_{263} \times \{0\}$ (since $231 \cdot 189 \equiv 1 \pmod{263}$), while $g_1 = (170, 7)$ surjects onto $\mathbb{Z}_{131}$ (since $75 \cdot 7 \equiv 1 \pmod{131}$), proving algebraically that every $g \in G$ is reachable from $1$.
* **Girth $\ge 9$**: All $1 + 8 + 56 + 392 + 2{,}744 = 3{,}201$ non-backtracking words of length $\le 4$ over $S$ evaluate to $3{,}201$ pairwise distinct elements of $G$, certified in the Lean kernel via bottom-up bounded-fuel mergesort and strict monotonicity verification (`fastNBProdsUpTo4_sorted_inc`).
* **Exact Girth $= 9$**: The closed $9$-step word `[22277, 22277, 22277, 9632, 29797, 27048, 29797, 4506, 9632]` traverses $9$ pairwise distinct vertices before returning to $1$ (`witnessGraph_egirth_and_girth`).

## Module Map

* `TruthMines/CageUpperBounds/FrobCayley.lean`: Frobenius group `FrobElem` ($C_{263} \rtimes C_{131}$), unrolled 8-bit verified modular exponentiation `fastPow2`, `Group` and `Fintype` (`card = 34,453`) instances, and injective encoding `toNat`.
* `TruthMines/CageUpperBounds/GirthBridge.lean`: `IsRegularGirthGraph`, `CageOrderUpperBound`, `CageOrderLowerBound`, `cayleyGraph`, `cayleyGraph_isRegular`, left-multiplication automorphisms and algebraic connectivity lemmas, bottom-up bounded-fuel `fuelMergeSort`, `le_egirth_of_nbWords_nodup`, and `egirth_eq_and_girth_eq_of_cycleSteps`.
* `TruthMines/CageUpperBounds/Witness8_9.lean`: `ℕ`-encoded mirror arithmetic (`fastMul`, `fastNBStates`), algebraic proof of `witnessGraph_connected`, `3,201`-word distinctness certificate `fastNBProdsUpTo4_sorted_inc`, explicit `9`-cycle proof `witnessGraph_egirth_and_girth`, and `cageOrder_8_9_le_34453`.
* `TruthMines/CageUpperBounds/Questions.lean`: Exported proved bound theorem (`CageOrderBound8_9`, `cageOrderBound8_9_proved`) and `@[open_question]` sharpness proposition (`CageOrderOptimality8_9`) for the remaining interval `3,203 ≤ n(8, 9) ≤ 34,453`.

## References

* W. T. Tutte, *"A family of cubical graphs"*, Proc. Cambridge Philos. Soc. 43 (1947), 459–474.
* P. Erdős and H. Sachs, *"Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl"*, Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe 12 (1963), 251–257.
* N. Sauer, *"Extremaleigenschaften regulärer Graphen gegebener Taillenweite, I & II"*, Sitzungsber. Österreich. Akad. Wiss. Math.-Natur. Kl. S.-B. II 176 (1967), 9–43.
* E. Bannai and T. Ito, *"On finite Moore graphs"*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 20 (1973), 191–208.
* E. Bannai and T. Ito, *"Regular graphs with excess one"*, Discrete Math. 37 (1981), 147–158.
* G. Exoo and R. Jajcay, *"Dynamic cage survey"*, Electronic Journal of Combinatorics, Dynamic Survey `#DS16` (2013). https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS16
* G. Exoo, J. Goedgebeur, J. Jooken, L. Stubbe, and T. Van den Eede, *"New bounds and constructions for cages"*, `arXiv:2511.07247` (2026). https://arxiv.org/abs/2511.07247
* House of Graphs, *"Cages meta-directory"* (accessed 2026-12-13). https://houseofgraphs.org/meta-directory/cages
* Leaps in Bounds, *"Cage `(8, 9)` record table"* (recording S. Taghiyev's `38,871`-vertex `(8, 9)`-graph and the `3,203` Bannai–Ito lower bound, accessed 2026-12-13). https://leapsinbounds.org/constants/cage-8-9/
* Quantavane, *"Verified records: girth-10 ideal-subhexagon excision construction (`n(8, 10) ≤ 38,646`)"* (accessed 2026-12-13). https://quantavane.com/results/
