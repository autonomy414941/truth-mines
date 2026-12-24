# Dihedral- and Color-Symmetric One-Dependent Proper $q$-Colorings of Cycles for All $q \ge 5$

This package (`TruthMines/CycleColoring`) resolves the $k = 1$, $q \ge 5$ family—and its Mallows-analogue question—of **Open Problem (i)** in §6 of Holroyd, Hutchcroft, and Levy (*Finitely dependent cycle coloring*, *Electron. Commun. Probab.* **23** (2018), Paper No. 64, `arXiv:1707.09374`): for every $q \ge 5$, there exists a family of probability laws on $q$-colorings of all cycles $C_n$ ($n \ge 2$, covering all $n \ge 3$ posed in §6(i) as well as the $2$-cycle $n = 2$) that is simultaneously invariant under **rotations and reflections** (the full dihedral automorphism group of $C_n$), **invariant under all permutations of the $q$ colors**, $1$-dependent, supported on proper colorings, and endowed with common contiguous-interval marginals across all cycle lengths.

## Headline Theorem

* **`TruthMines.CycleColoring.one_dependent_cycles`** (`Main.lean`, `Statement.lean`):
  For every integer $q \ge 5$, there exist cylinder weight functions $p, c : \mathrm{List}\ (\mathrm{Fin}\ q) \to \mathbb{R}$ satisfying `CycleLaws p c`:
  1. `empty`: $c([]) = 1$;
  2. `nonneg`: $0 \le p(w)$ for every word $w$;
  3. `rotate`: $p(i :: w) = p(w \mathbin{+\!+} [i])$ (cyclic rotational invariance);
  4. `reverse`: $p(w.\mathrm{reverse}) = p(w)$ (reflection invariance; together with `rotate`, full dihedral $\mathrm{Aut}(C_n)$ invariance);
  5. `proper`: $p(i :: i :: w) = 0$ (no two adjacent sites on the cycle receive the same color, including the wrap-around edge via `rotate` and both edges of the $2$-cycle $n = 2$);
  6. `symmetric`: $p(w.\mathrm{map}\ e) = p(w)$ for every color permutation $e \in S_q$ (`Equiv.Perm (Fin q)`);
  7. `independent`: for every list of observed contiguous intervals `blocks : List (List (Fin q))` separated by single unspecified sites with $2 \le \mathrm{blocks.length} + \mathrm{blocks.flatten.length}$,
     $$\mathrm{marginal}\ p\ []\ \mathrm{blocks} \;=\; \prod_{u \in \mathrm{blocks}} c(u).$$
     Taking all-empty intervals yields $\sum_{|w| = n} p(w) = 1$ on every cycle $C_n$ ($n \ge 2$), while taking sets of sites at graph distance $> 1$ yields joint $1$-dependence with common interval marginals $c(u)$ independent of $n$. (Words of length $\le 1$ are unconstrained by `independent`, and the witness sets $p(w) = 0$ for $|w| < 2$.)

## Context and Mathematical Innovation

* **Prior Art and Exact Mathematical Delta**:
  - **Color-symmetric colorings on the infinite path $\mathbb{Z}$**:
    - **Holroyd and Liggett** (*Finitely dependent coloring*, *Forum Math. Pi* **4** (2016), e9, `arXiv:1403.2448`) constructed stationary color-symmetric $1$-dependent proper $4$-colorings and $2$-dependent proper $3$-colorings of $\mathbb{Z}$.
    - **Holroyd and Liggett** (*Symmetric 1-dependent colorings of the integers*, *Electron. Commun. Probab.* **20** (2015), Paper No. 31, 1–8, `arXiv:1407.4514`) constructed stationary, color-permutation-symmetric $1$-dependent proper $q$-colorings of $\mathbb{Z}$ for **every $q \ge 4$**.
    - **Holroyd, Hutchcroft, and Levy** (*Mallows permutations and finite dependence*, *Ann. Probab.* **48** (2020), no. 1, 343–379, `arXiv:1706.09526`, Theorem 1) constructed stationary, **fully color-permutation-symmetric** (and reflection-invariant) $k$-dependent proper $q$-colorings of $\mathbb{Z}$ for $(k, q) \in \{(1, 5), (2, 4), (3, 3)\}$ and all larger $k$ and $q$, governed by the Mallows tuning equation
      $$q\,t\,(1 - t^k) \;=\; (1 + t)(1 - t^{k+1}).$$
  - **Known cycle colorings and Open Problem §6(i)**:
    - **Holroyd, Hutchcroft, and Levy** (*Finitely dependent cycle coloring*, *Electron. Commun. Probab.* **23** (2018), Paper No. 64, `arXiv:1707.09374`, Theorem 1, p. 3) closed up the peakless-permutation construction on cycles: for $(k, q) \in \{(1, 4), (2, 3)\}$ and every $n \ge 1$, they constructed a $k$-dependent proper $q$-coloring of the $(n + 2)$-cycle $C_{n+2}$ (all cycle sizes $\ge 3$, odd cycles included) that is symmetric under rotations, reflections, and all color permutations.
    - In **§6 Open Problem (i)** (p. 13), they asked: *for $(k, q) \in \{(1, 5), (2, 4), (3, 3)\}$ and for all larger $k$ and $q$, is there a color-symmetric $k$-dependent $q$-coloring of the $n$-cycle for all $n \ge 3$, and in particular is there an analogue of the Mallows colorings of `arXiv:1706.09526` on the cycle?*
    - Subsequent works address different symmetry or graph regimes: **Holroyd** (*Symmetrization for finitely dependent colouring*, *Electron. Commun. Probab.* **29** (2024), Paper No. 44, `arXiv:2305.13980`, Theorem 1) achieves **spatial lattice-isometry invariance on $\mathbb{Z}^d$ for $d \ge 2$** (at larger $k$ and $q$), and **Timár** (*Finitely dependent random colorings of bounded degree graphs*, *Ann. Inst. Henri Poincaré Probab. Stat.*, 2026) constructs finitely dependent colorings on bounded-degree graphs for large $q$.
  - **Exact mathematical delta**:
    While color-symmetric $1$-dependent proper $q$-colorings for $q \ge 5$ were known on $\mathbb{Z}$ (`arXiv:1407.4514`, `arXiv:1706.09526`) and on cycles $C_n$ only for $q = 4$ (`arXiv:1707.09374`, Theorem 1—note that a $4$-coloring cannot be $S_q$-invariant for $q \ge 5$ because $q - 4$ colors would receive probability $0$), `one_dependent_cycles` **closes up the $k = 1$ Mallows construction from $\mathbb{Z}$ onto all cycles $C_n$ ($n \ge 2$) for every $q \ge 5$**, with full dihedral (`rotate` + `reverse`) and $S_q$ (`symmetric`) invariance and common interval marginals $c$. (Under the non-strict definition where $k$-dependence implies $(k+1)$-dependence, $(1, q)$ for $q \ge 4$ and $(2, 3)$ already satisfy the literal conditions for larger $k$ at the same $q$, including $(2, 4)$ and $(3, 3)$; constructing strictly $k$-dependent / Mallows-tuned cycle analogues for $k \ge 2$, such as $(2, 4)$ and $(3, 3)$, is not addressed here and remains open.)

* **Key Proof Mechanisms**:
  1. **Mallows $k = 1$ Tuned Noncommutative Interval Series (`Series.lean`, `Recursion.lean`, `Interval.lean`)**: For $q \ge 5$, choose $t \in (0, 1)$ solving $q t = (1 + t)^2$—the $k = 1$ specialization of the Mallows tuning equation $q t (1 - t^k) = (1 + t)(1 - t^{k+1})$—with $s = 1 - t$ and $a = t / (1 + t)$ ($q a = 1 + t$). Writing $\mathrm{shift}(C)(x) = t\,C(t x)$ and $D(C) = s^{-1}(C - \mathrm{shift}(C))$, the noncommutative formal series equation
     $$\bigl(\mathrm{scale}_t\,D(C)\bigr)^{-1} \;=\; D(C)^{-1} + s a \sum_{i=1}^q \bigl(1 + x_i\,\mathrm{shift}(C)\bigr)^{-1} x_i$$
     has strictly positive triangular diagonal $(1 - t^n) s^{-1} (1 - t^{n+1}) > 0$ in every degree $n \ge 1$, hence a unique constant-one solution $C$ over any alphabet. Because $(1 + x_i\,\mathrm{shift}(C))^{-1} x_i = x_i (1 + \mathrm{shift}(C)\,x_i)^{-1}$ (`term_alt`), applying the word-reversal anti-automorphism `rev` preserves the equation and yields $\mathrm{rev}(C) = C$ (`rev_eq`).
  2. **Fractional-Linear Translation Covariance and One-Hole Factorization (`Translation.lean`, `Substitution.lean`, `Gap.lean`)**: Adjoining a fresh noncommuting letter $y$ to every color letter sends $C \mapsto (1 - C y)^{-1} C$ (`Tuning.translate`), because the left and right $y$-corrections match precisely when $q a = 1 + t$. Uniqueness forces $\mathrm{expand}(C) = (1 - \mathrm{embed}(C)\,y)^{-1}\,\mathrm{embed}(C)$, yielding $S_q$-symmetry of $C$ and the interval gap identity $\sum_i \mathrm{cf}_C(u \mathbin{+\!+} i :: v) = \mathrm{cf}_C(u)\,\mathrm{cf}_C(v)$.
  3. **Euler Logarithmic Derivative, Dihedral Invariance, and Cyclic Hole Extraction (`Cyclic.lean`)**: For $\mathrm{elog}(U) = U^{-1}\,\mathrm{euler}(U)$ and cyclic rotation trace $\mathrm{cyc}(f)(w) = \sum_{r=0}^{|w|-1} \mathrm{cf}_f(\mathrm{rot}_r\,w)$, vanishing on commutators (`cyc_mul_comm`) gives $\mathrm{cyc}(\mathrm{elog}(U V)) = \mathrm{cyc}(\mathrm{elog}\,U) + \mathrm{cyc}(\mathrm{elog}\,V)$ and reversal invariance $\mathrm{cyc}_F(w.\mathrm{reverse}) = \mathrm{cyc}_F(w)$ (`cyc_cyclicSeries_reverse`). Applying `expand` and extracting the single `none` letter from
     $$F \;=\; \mathrm{elog}\bigl(\mathrm{scale}_{t^{-1}}\,D(C)\bigr) - \mathrm{elog}\bigl(\mathrm{scale}_t\,D(C)\bigr) - \sum_{i=1}^q \Bigl(\mathrm{elog}(1 + x_i C) - \mathrm{elog}\bigl(1 + x_i\,\mathrm{shift}(C)\bigr)\Bigr)$$
     proves $\sum_i \mathrm{cyc}_F(i :: u) = \mathrm{mult}(|u| + 1)\,\mathrm{cf}_C(u)$ with $\mathrm{mult}(n) = n (1 - t^n)(t^{-n} + 2 + t^n - q) = n t^{-n}(1 - t^n)(1 - t^{n-1})(1 - t^{n+1}) > 0$ for all $n \ge 2$.
  4. **Off-Diagonal Matrix Conjugation and Proper-Path Positivity (`Positivity.lean`)**: Setting $Y_i = s a\,\mathrm{term}(x_i, \mathrm{shift}(C))\,D(C)$, solving $(1 + Y_i) g_i = \mathrm{scale}_t(g_i)$, and defining the off-diagonal $q \times q$ series matrix $B_{ii} = 0$, $B_{ij} = (\mathrm{scale}_t\,g_i)^{-1} Y_i g_j$ ($i \ne j$) yields
     $$t B_{ij} - \mathrm{scale}_t(B_{ij}) \;=\; \sum_{k=1}^q \mathrm{scale}_t(B_{ik})\,B_{kj} \qquad (i \ne j),$$
     from which strong induction on word length proves $\mathrm{cf}_{B_{ij}}(w) \ge 0$ and proper-path support (`ProperPath i j w`). Conjugating $I + B$ and $I - t^{-1} B$ by $\mathrm{diag}(g_i)$ and left-multiplying by $\mathrm{diag}(1 + Y_i)$ expands $\mathrm{cyc}_F(w)$ as
     $$\mathrm{cyc}_F(w) \;=\; \sum_{k=0}^{|w|} \bigl(t^{-(k+1)} + (-1)^k\bigr) \sum_{i=1}^q \mathrm{cyc}\bigl((B^k\,\mathrm{eulerMat}\,B)_{ii}\bigr)(w) \;\ge\; 0,$$
     with $t^{-(k+1)} + (-1)^k > 0$ and every diagonal trace term vanishing whenever $w$ has adjacent equal colors.

## Module Structure & Verification

| File | Role |
| --- | --- |
| `Statement.lean` | Public definitions `marginal` and `CycleLaws` (including `rotate`, `reverse`, `proper`, `symmetric`, and `independent`). |
| `Series.lean` | Real noncommutative word series `Series α` and `ℝ`-algebra structure. |
| `Recursion.lean` | Homogeneous `scale`, degree truncation `Agree`, `Triangular.solve` / `unique`, and constant-one series inversion. |
| `Interval.lean` | `Tuning q` ($q \ge 5$, Mallows $k = 1$ tuning), `shift`, `back`, `D`, `term` (`term_alt`), and existence/uniqueness of solutions to `Solves`. |
| `Translation.lean` | Fractional-linear translation `trans y c = (1 - c y)⁻¹ c` and `Tuning.translate`. |
| `Substitution.lean` | Letter substitutions `subst`, `embed`, `expand`, and `relabel`. |
| `Gap.lean` | Translation identity `expanded`, `gap`, $S_q$-invariance `symmetric`, and `marginal_cycle`. |
| `Cyclic.lean` | `euler`, `elog`, cyclic rotations `rot`, `cyc`, word reversal `rev`, `cyc_mul_comm`, `cyc_elog_mul`, `cyclicSeries`, `mult_pos`, `relabel_cyclicSeries`, `cyc_cyclicSeries_reverse`, and `sum_cyc_cyclicSeries`. |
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
