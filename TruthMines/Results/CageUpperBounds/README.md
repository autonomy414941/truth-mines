# Cage Order Upper Bounds (`n(7, 10) ≤ 15,062` and `n(8, 9) ≤ 34,453`)

## Problem Statement and Literature Context

For integers $k \ge 3$ and $g \ge 3$, a **`(k, g)`-graph** is a finite $k$-regular simple graph of exact girth $g$, and the **cage problem** (Tutte 1947; Erdős and Sachs 1963; MSC `05C35`) asks for the minimum order $n(k, g)$ of a $(k, g)$-graph (a **`(k, g)`-cage**).

Degree $k = 7$ ($q = k - 1 = 6$) is the smallest degree for which no split Cayley generalized hexagon $H(q)$ exists because $6$ is not a prime power. For even girth $g = 10$, the Moore lower bound $M(7, 10) = 2(1 + 6 + 6^2 + 6^3 + 6^4) = 3{,}110$ is strengthened by Feit and Higman (1964) and Biggs and Ito (1980) to $n(7, 10) \ge 3{,}114$. On the upper-bound side, Lazebnik, Ustimenko, and Woldar's algebraically defined bipartite graph bound $n(7, 10) \le 33{,}614$ (1997) stood for nearly three decades before two late-2026 improvements: Quantavane's radius-3 ball excision from $H(7)$ giving $n(7, 10) \le 30{,}940$ (November 2026), and K. Hashimoto's bipartite projective Cayley graph on $\mathrm{PGL}(2, 29)$ giving $n(7, 10) \le 24{,}360$ (December 2026, verified on Leaps in Bounds as `cage-7-10-upper-24360`).

This package proves a general **bipartite even-girth non-backtracking Cayley bridge theorem** (`le_egirth_even_of_bipartite_nbWords_nodup`) certifying girth $\ge 2d + 2$ from duplicate-free non-backtracking words of depth $d$, and constructs an explicit connected bipartite `7`-regular Cayley graph on $C_{443} \rtimes_{218} C_{34}$ of order $443 \times 34 = 15{,}062$ with exact girth $10$, alongside the `34,453`-vertex `(8, 9)`-graph on $C_{263} \rtimes_2 C_{131}$:

| $(k, g)$ | Known Lower Bound | Prior Best Upper Bounds | New Certified Upper Bound | Margin Over Prior Best |
| :--- | :--- | :--- | :--- | :--- |
| `(7, 10)` | `3,114` (Moore `3,110` + Feit–Higman 1964, Biggs–Ito 1980) | `24,360` (Hashimoto Dec 2026, $\mathrm{PGL}(2, 29)$, Leaps in Bounds); `30,940` (Quantavane Nov 2026); `33,614` (Lazebnik–Ustimenko–Woldar 1997) | **`15,062`** | **`-9,298` vertices (`-38.2%`)** vs. `24,360` (`-15,878` vs. `30,940`; `-18,552` vs. `33,614`) |
| `(8, 9)` | `3,203` (Moore `3,201` + Bannai–Ito 1973, 1981) | `38,645` (Sauer monotonicity from Quantavane `n(8, 10) ≤ 38,646`); `38,871` (Taghiyev `(8, 9)`-graph, Leaps in Bounds) | **`34,453`** | **`-4,192` vertices** vs. `38,645` (`-4,418` vs. `38,871`) |

## Main Formalized Results

All definitions are grounded directly on Mathlib's `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.egirth`, and `SimpleGraph.girth`, and checked directly in the Lean 4 kernel (`decide`, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

1. **`cageOrder_7_10_le_15062` / `cageOrderBound7_10_proved`** (`Witness7_10.lean`, `Solution.lean`):
   $$n(7, 10) \le 15{,}062$$
   established by an explicit connected bipartite `7`-regular simple Cayley graph `witnessGraph7_10` on the `15,062`-element semidirect Frobenius group $C_{443} \rtimes_{218} C_{34}$ with exact extended girth `witnessGraph7_10.egirth = 10` and exact girth `witnessGraph7_10.girth = 10`.
2. **Bipartite Even-Girth Non-Backtracking Cayley Bridge (`walk_even_of_bipartite`, `le_egirth_even_of_bipartite_nbWords_nodup`)** (`GirthBridge.lean`):
   Proves for arbitrary finite groups $G$ and symmetric identity-free generating lists $S$ that if right-multiplication by every $s \in S$ flips a boolean vertex parity `par`, every closed walk has even length; combining this with `le_egirth_of_nbWords_nodup` certifies `((2 * d + 2 : ℕ) : ℕ∞) ≤ (cayleyGraph S h_one h_symm).egirth` from duplicate-free non-backtracking words of length at most $d$.
3. **`cageOrder_8_9_le_34453` / `cageOrderBound8_9_proved`** (`Witness8_9.lean`, `Solution.lean`):
   $$n(8, 9) \le 34{,}453$$
   established by an explicit connected `8`-regular simple Cayley graph `witnessGraph` on $C_{263} \rtimes_2 C_{131}$ with exact girth `9`.
4. **Half-Girth Non-Backtracking Cayley Bridge (`le_egirth_of_nbWords_nodup`) & Exact Cycle Certification (`egirth_eq_and_girth_eq_of_cycleSteps`)** (`GirthBridge.lean`):
   Certifies `(2 * d + 1 : ℕ∞) ≤ Γ.egirth` from depth-$d$ non-backtracking distinctness and upgrades `(g : ℕ∞) ≤ Γ.egirth` to exact `Γ.egirth = g ∧ Γ.girth = g` via an explicit closed cycle step list of length $g \ge 3$ with duplicate-free vertex tail support.

## Construction Overview

### `(7, 10)`-Graph on $C_{443} \rtimes_{218} C_{34}$ (`15,062` Vertices)

Let $G = C_{443} \rtimes_{218} C_{34}$ be the semidirect group of order $443 \times 34 = 15{,}062$ with group law

$$(x_1, y_1) \cdot (x_2, y_2) = \bigl((x_1 + 218^{y_1} x_2) \bmod 443,\ (y_1 + y_2) \bmod 34\bigr),$$

where $\operatorname{ord}_{443}(218) = 34$ and $218^{17} \equiv 442 \equiv -1 \pmod{443}$. Encoding $(x, y) \in \mathbb{Z}_{443} \times \mathbb{Z}_{34}$ as $34 x + y \in \{0, \dots, 15{,}061\}$, we combine the odd-parity involution $\tau = 17 = (0, 17)$ with three inverse pairs of odd-parity generators $s_1 = 37 = (1, 3)$, $s_2 = 1{,}433 = (42, 5)$, and $s_3 = 1{,}373 = (40, 13)$:

$$S_{7,10} = \{17,\ 37,\ 8{,}463,\ 1{,}433,\ 11{,}725,\ 1{,}373,\ 769\}.$$

* **Bipartiteness**: Every $s \in S_{7,10}$ has odd $\mathbb{Z}_{34}$-coordinate $y \in \{17, 3, 31, 5, 29, 13, 21\}$, so right-multiplication flips `parity7_10 g = decide (g.y.val % 2 = 1)` (`parity7_10_step`).
* **Connectivity**: The commutator $c = \tau s_1 \tau^{-1} s_1^{-1} = (441, 0) = (-2, 0)$ generates $C_{443} \times \{0\}$ ($221 \cdot 441 \equiv 1 \pmod{443}$), while $s_1 = (1, 3)$ generates $\mathbb{Z}_{34}$ ($23 \cdot 3 \equiv 1 \pmod{34}$), proving algebraically that every $g \in G$ is reachable from $1$ (`witnessGraph7_10_connected`).
* **Girth $\ge 10$**: All $1 + 7 + 42 + 252 + 1{,}512 = 1{,}814$ non-backtracking words of length $\le 4$ over $S_{7,10}$ evaluate to $1{,}814$ pairwise distinct elements of $G$ (`fastNBProds7_10UpTo4_sorted_inc`), certifying `10 ≤ witnessGraph7_10.egirth` via `le_egirth_even_of_bipartite_nbWords_nodup`.
* **Exact Girth $= 10$**: The closed $10$-step word `[37, 17, 37, 17, 11725, 8463, 769, 11725, 37, 17]` traverses $10$ pairwise distinct vertices before returning to $1$ (`witnessGraph7_10_egirth_and_girth`).

### `(8, 9)`-Graph on $C_{263} \rtimes_2 C_{131}$ (`34,453` Vertices)

Uses the Frobenius group $C_{263} \rtimes_2 C_{131}$ ($\operatorname{ord}_{263}(2) = 131$) with $8$-element inverse-closed generating set $\{22{,}277, 1{,}565, 9{,}632, 27{,}048, 20{,}777, 4{,}506, 6{,}097, 29{,}797\}$ ($131 x + y$), certified via $3{,}201$ pairwise distinct depth-$4$ non-backtracking products and an explicit $9$-cycle (`Witness8_9.lean`).

## Module Map

* `TruthMines/Results/CageUpperBounds/GirthBridge.lean`: `IsRegularGirthGraph`, `CageOrderUpperBound`, `CageOrderLowerBound`, `cayleyGraph`, `cayleyGraph_isRegular`, left-multiplication automorphisms and algebraic connectivity lemmas, bottom-up bounded-fuel `fuelMergeSort`, odd-girth bridge `le_egirth_of_nbWords_nodup`, bipartite even-girth bridge `walk_even_of_bipartite` and `le_egirth_even_of_bipartite_nbWords_nodup`, and `egirth_eq_and_girth_eq_of_cycleSteps`.
* `TruthMines/Results/CageUpperBounds/FrobCayley7_10.lean`: Semidirect Frobenius group `Frob7_10Elem` ($C_{443} \rtimes_{218} C_{34}$, `card = 15,062`), unrolled 6-bit verified modular exponentiation `fastPow218`, `Group` and `Fintype` instances, and injective encoding `toNat`.
* `TruthMines/Results/CageUpperBounds/Witness7_10.lean`: Bipartite `(7, 10)`-graph `witnessGraph7_10`, parity flip proof `parity7_10_step`, algebraic connectivity proof `witnessGraph7_10_connected`, `1,814`-word kernel distinctness certificate `fastNBProds7_10UpTo4_sorted_inc`, explicit `10`-cycle proof `witnessGraph7_10_egirth_and_girth`, and `cageOrder_7_10_le_15062`.
* `TruthMines/Results/CageUpperBounds/FrobCayley.lean`: Frobenius group `FrobElem` ($C_{263} \rtimes_2 C_{131}$, `card = 34,453`) and unrolled 8-bit modular exponentiation `fastPow2`.
* `TruthMines/Results/CageUpperBounds/Witness8_9.lean`: `(8, 9)`-graph `witnessGraph`, algebraic connectivity proof, `3,201`-word distinctness certificate, explicit `9`-cycle proof, and `cageOrder_8_9_le_34453`.
* `TruthMines/Results/CageUpperBounds/Statement.lean`: Core definitions (`IsRegularGirthGraph`, `CageOrderUpperBound`) and headline claims (`Claim.cageOrderBound7_10_proved`, `Claim.cageOrderBound8_9_proved`).
* `TruthMines/Results/CageUpperBounds/Solution.lean`: Exported proved bound theorems (`cageOrderBound7_10_proved`, `cageOrderBound8_9_proved`).

## References

* W. T. Tutte, *"A family of cubical graphs"*, Proc. Cambridge Philos. Soc. 43 (1947), 459–474.
* P. Erdős and H. Sachs, *"Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl"*, Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe 12 (1963), 251–257.
* W. Feit and G. Higman, *"The nonexistence of certain generalized polygons"*, J. Algebra 1 (1964), 114–131.
* N. Sauer, *"Extremaleigenschaften regulärer Graphen gegebener Taillenweite, I & II"*, Sitzungsber. Österreich. Akad. Wiss. Math.-Natur. Kl. S.-B. II 176 (1967), 9–43.
* E. Bannai and T. Ito, *"On finite Moore graphs"*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 20 (1973), 191–208.
* N. L. Biggs and T. Ito, *"Graphs with even girth and small excess"*, Math. Proc. Cambridge Philos. Soc. 88 (1980), 1–10.
* E. Bannai and T. Ito, *"Regular graphs with excess one"*, Discrete Math. 37 (1981), 147–158.
* F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *"New upper bounds on the order of cages"*, Electronic Journal of Combinatorics 4(2) (1997), `#R13`.
* G. Exoo and R. Jajcay, *"Dynamic cage survey"*, Electronic Journal of Combinatorics, Dynamic Survey `#DS16` (2013). https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS16
* G. Exoo, J. Goedgebeur, J. Jooken, L. Stubbe, and T. Van den Eede, *"New small regular graphs of given girth: the cage problem and beyond"*, Electronic Journal of Combinatorics 33(3) (2026), `P3.48` (`arXiv:2511.07247`). https://arxiv.org/abs/2511.07247
* House of Graphs, *"Cages meta-directory"* (accessed 2026-12-14). https://houseofgraphs.org/meta-directory/cages
* Quantavane, *"Verified results: `n(7, 10) ≤ 30,940` and ideal-subhexagon excision construction (`n(8, 10) ≤ 38,646`)"* (accessed 2026-12-14). https://quantavane.com/results/
* K. Hashimoto, *"Bilateral Good Substructures in Generalized Hexagons, Metabelian Girth Obstructions, and Improved Upper Bounds for the Cage Problem"*, Zenodo `doi:10.5281/zenodo.24858352` (December 2026); verified on Leaps in Bounds `cage-7-10` (`n(7, 10) ≤ 24,360`). https://leapsinbounds.org/constants/cage-7-10/
* Leaps in Bounds, *"Cage `(8, 9)` record table"* (`n(8, 9) ≤ 38,871`, accessed 2026-12-14). https://leapsinbounds.org/constants/cage-8-9/


## Verification

From the repository root:

```bash
lake build TruthMines.Results.CageUpperBounds.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/CageUpperBounds/*.lean
```
