# Symmetric One-Dependent Proper $q$-Colorings of Cycles for All $q \ge 5$

This package (`TruthMines/CycleColoring`) resolves the $(k, q) = (1, q)$ case of **Open Problem (i)** in §6 of Holroyd, Hutchcroft, and Levy (*Finitely dependent cycle coloring*, *Electron. Commun. Probab.* **23** (2018), Paper No. 18, `arXiv:1707.09374`): for every $q \ge 5$, there exists a family of probability laws on $q$-colorings of all cycles $C_n$ ($n \ge 2$) that is simultaneously rotation-invariant, **invariant under all permutations of the $q$ colors**, $1$-dependent, supported on proper colorings, and endowed with common contiguous-interval marginals across all cycle lengths.

## Headline Theorem

* **`TruthMines.CycleColoring.one_dependent_cycles`** (`Main.lean`, `Statement.lean`):
  For every integer $q \ge 5$, there exist cylinder weight functions $p, c : \mathrm{List}\ (\mathrm{Fin}\ q) \to \mathbb{R}$ satisfying `CycleLaws p c`:
  1. `empty`: $c([]) = 1$;
  2. `nonneg`: $0 \le p(w)$ for every word $w$;
  3. `rotate`: $p(i :: w) = p(w \mathbin{+\!+} [i])$ (dihedral/rotational stationarity on every cycle);
  4. `proper`: $p(i :: i :: w) = 0$ (no two adjacent sites on the cycle receive the same color, including the wrap-around edge via `rotate` and both edges of the $2$-cycle $n = 2$);
  5. `symmetric`: $p(w.\mathrm{map}\ e) = p(w)$ for every color permutation $e \in S_q$ (`Equiv.Perm (Fin q)`);
  6. `independent`: for every list of observed contiguous intervals `blocks : List (List (Fin q))` separated by single unspecified sites with $2 \le \mathrm{blocks.length} + \mathrm{blocks.flatten.length}$,
     $$\mathrm{marginal}\ p\ []\ \mathrm{blocks} \;=\; \prod_{u \in \mathrm{blocks}} c(u).$$
     Taking `blocks = [[], []]` (or $n$ empty intervals) yields $\sum_{|w| = n} p(w) = 1$ on every cycle $C_n$ ($n \ge 2$), while taking disjoint sets of sites at graph distance $> 1$ yields joint $1$-dependence with common interval marginals $c(u)$ independent of $n$.

## Context and Mathematical Innovation

* **Prior Art and Exact Mathematical Delta**:
  - **Holroyd and Liggett** (*Finitely dependent coloring*, *Forum Math. Pi* **4** (2016), e9, `arXiv:1407.4514`) constructed color-symmetric stationary $1$-dependent proper $4$-colorings and $2$-dependent proper $3$-colorings of the bi-infinite path $\mathbb{Z}$.
  - **Holroyd, Hutchcroft, and Levy** (*Finitely dependent cycle coloring*, *Electron. Commun. Probab.* **23** (2018), Paper No. 18, `arXiv:1707.09374`) proved that **no** proper $4$-coloring of any odd cycle $C_{2m+1}$ ($m \ge 1$) is $1$-dependent (even without rotation or color symmetry), constructed rotation-invariant $1$-dependent proper $5$-colorings of all cycles via Mallows permutations that are **not** invariant under all $5!$ color permutations (only reversal of the linear color order), and posed **§6 Open Problem (i)**: *for which $(k, q)$ do there exist rotation-invariant, color-permutation-invariant $k$-dependent proper $q$-colorings of all cycles—in particular $(k, q) = (1, 5)$ and $(2, 4)$?*
  - **Holroyd** (*Symmetrization for finitely dependent colouring*, *Electron. Commun. Probab.* **29** (2024), Paper No. 60) symmetrized finitely dependent colorings on $\mathbb{Z}$ at the expense of increasing the dependence range $k$, and **Timár** (*Finitely dependent random colorings of bounded degree graphs*, *Ann. Inst. Henri Poincaré Probab. Stat.*, 2026) constructed finitely dependent colorings on bounded-degree graphs with large $q$, neither addressing $(1, q)$ on cycles for $q \ge 5$.
  - `one_dependent_cycles` settles $(1, q)$ affirmatively for **every $q \ge 5$** across **all cycle lengths $n \ge 2$**, with common interval marginals $c$ independent of $n$.

* **Key Proof Mechanisms**:
  1. **Tuned Noncommutative Interval Generating Series (`Series.lean`, `Recursion.lean`, `Interval.lean`)**: For $q \ge 5$, choose $t \in (0, 1)$ solving $q t = (1 + t)^2$, with $s = 1 - t$ and $a = t / (1 + t)$ ($q a = 1 + t$). Writing $\mathrm{shift}(C)(x) = t\,C(t x)$ and $D(C) = s^{-1}(C - \mathrm{shift}(C))$, the noncommutative formal series equation
     $$\bigl(\mathrm{scale}_t\,D(C)\bigr)^{-1} \;=\; D(C)^{-1} + s a \sum_{i=1}^q \bigl(1 + x_i\,\mathrm{shift}(C)\bigr)^{-1} x_i$$
     has strictly positive triangular diagonal $(1 - t^n) s^{-1} (1 - t^{n+1}) > 0$ in every degree $n \ge 1$, hence a unique constant-one solution $C$ over any alphabet.
  2. **Fractional-Linear Translation Covariance and One-Hole Factorization (`Translation.lean`, `Substitution.lean`, `Gap.lean`)**: Adjoining a fresh commuting-with-substitution indeterminate $y$ to every color letter sends $C \mapsto (1 - C y)^{-1} C$ (`Tuning.translate`), because the left and right $y$-corrections match precisely when $q a = 1 + t$. Uniqueness forces $\mathrm{expand}(C) = (1 - \mathrm{embed}(C)\,y)^{-1}\,\mathrm{embed}(C)$, yielding $S_q$-symmetry of $C$ and the interval gap identity $\sum_i \mathrm{cf}_C(u \mathbin{+\!+} i :: v) = \mathrm{cf}_C(u)\,\mathrm{cf}_C(v)$.
  3. **Euler Logarithmic Derivative and Cyclic Hole Extraction (`Cyclic.lean`)**: For $\mathrm{elog}(U) = U^{-1}\,\mathrm{euler}(U)$ and cyclic rotation trace $\mathrm{cyc}(f)(w) = \sum_{r=0}^{|w|-1} \mathrm{cf}_f(\mathrm{rot}_r\,w)$, vanishing of commutators (`cyc_mul_comm`) gives $\mathrm{cyc}(\mathrm{elog}(U V)) = \mathrm{cyc}(\mathrm{elog}\,U) + \mathrm{cyc}(\mathrm{elog}\,V)$. Applying `expand` and extracting the single `none` letter from
     $$F \;=\; \mathrm{elog}\bigl(\mathrm{scale}_{t^{-1}}\,D(C)\bigr) - \mathrm{elog}\bigl(\mathrm{scale}_t\,D(C)\bigr) - \sum_{i=1}^q \Bigl(\mathrm{elog}(1 + x_i C) - \mathrm{elog}\bigl(1 + x_i\,\mathrm{shift}(C)\bigr)\Bigr)$$
     proves $\sum_i \mathrm{cyc}_F(i :: u) = \mathrm{mult}(|u| + 1)\,\mathrm{cf}_C(u)$ with $\mathrm{mult}(n) = n (1 - t^n)(t^{-n} + 2 + t^n - q) = n t^{-n}(1 - t^n)(1 - t^{n-1})(1 - t^{n+1}) > 0$ for all $n \ge 2$.
  4. **Off-Diagonal Matrix Conjugation and Proper-Path Positivity (`Positivity.lean`)**: Setting $Y_i = s a\,\mathrm{term}(x_i, \mathrm{shift}(C))\,D(C)$, solving $(1 + Y_i) g_i = \mathrm{scale}_t(g_i)$, and defining the off-diagonal $q \times q$ series matrix $B_{ii} = 0$, $B_{ij} = (\mathrm{scale}_t\,g_i)^{-1} Y_i g_j$ ($i \ne j$) yields the quadratic recurrence
     $$t B_{ij} - \mathrm{scale}_t(B_{ij}) \;=\; \sum_{k=1}^q \mathrm{scale}_t(B_{ik})\,B_{kj} \qquad (i \ne j),$$
     from which strong induction on word length proves $\mathrm{cf}_{B_{ij}}(w) \ge 0$ and proper-path support (`ProperPath i j w`). Conjugating $I + B$ and $I - t^{-1} B$ by $\mathrm{diag}(g_i)$ and left-multiplying by $\mathrm{diag}(1 + Y_i)$ factors both matrices into diagonal and rank-one perturbations, expanding $\mathrm{cyc}_F(w)$ as
     $$\mathrm{cyc}_F(w) \;=\; \sum_{k=0}^{|w|} \bigl(t^{-(k+1)} + (-1)^k\bigr) \sum_{i=1}^q \mathrm{cyc}\bigl((B^k\,\mathrm{eulerMat}\,B)_{ii}\bigr)(w) \;\ge\; 0,$$
     with $t^{-(k+1)} + (-1)^k > 0$ and every diagonal trace term vanishing whenever $w$ has adjacent equal colors.

## Module Structure & Verification

| File | Role |
| --- | --- |
| `Statement.lean` | Public definitions `marginal` and `CycleLaws`. |
| `Series.lean` | Real noncommutative word series `Series α` and `ℝ`-algebra structure. |
| `Recursion.lean` | Homogeneous `scale`, degree truncation `Agree`, `Triangular.solve` / `unique`, and constant-one series inversion. |
| `Interval.lean` | `Tuning q` ($q \ge 5$), `shift`, `back`, `D`, `term`, and existence/uniqueness of solutions to `Solves`. |
| `Translation.lean` | Fractional-linear translation `trans y c = (1 - c y)⁻¹ c` and `Tuning.translate`. |
| `Substitution.lean` | Letter substitutions `subst`, `embed`, `expand`, and `relabel`. |
| `Gap.lean` | Translation identity `expanded`, `gap`, $S_q$-invariance `symmetric`, and `marginal_cycle`. |
| `Cyclic.lean` | `euler`, `elog`, cyclic rotations `rot`, `cyc`, `cyc_mul_comm`, `cyc_elog_mul`, `cyclicSeries`, `mult_pos`, `relabel_cyclicSeries`, and `sum_cyc_cyclicSeries`. |
| `Positivity.lean` | Proper-path predicate `ProperPath`, matrix `InvPair` Euler-log trace calculus, `Bmat` recurrence and nonnegativity, Sherman–Morrison + nilpotent geometric expansion `cyc_cyclicSeries_eq`, `cyc_cyclicSeries_nonneg`, and `cyc_cyclicSeries_proper`. |
| `Main.lean` | Headline theorem `one_dependent_cycles`. |

```bash
lake build TruthMines.CycleColoring
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/CycleColoring.lean \
  TruthMines/CycleColoring/Statement.lean \
  TruthMines/CycleColoring/Series.lean \
  TruthMines/CycleColoring/Recursion.lean \
  TruthMines/CycleColoring/Interval.lean \
  TruthMines/CycleColoring/Translation.lean \
  TruthMines/CycleColoring/Substitution.lean \
  TruthMines/CycleColoring/Gap.lean \
  TruthMines/CycleColoring/Cyclic.lean \
  TruthMines/CycleColoring/Positivity.lean \
  TruthMines/CycleColoring/Main.lean
```
