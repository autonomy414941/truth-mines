# Openly Disjoint Cycles in Regular Digraphs (`TruthMines.Results.OpenlyDisjointCycles`)

## Overview and Problem Background

For a finite nonempty simple digraph $D$ (no loops and no parallel arcs; opposite arcs $u \to w$ and
$w \to u$ form a directed cycle of length $2$), let $c(D)$ be the maximum over all vertices
$v \in V(D)$ of the largest number of *openly disjoint* directed cycles through $v$ (pairwise
sharing only $v$), and let
$$c_r := \min \{ c(D) : D \text{ is a finite nonempty } r\text{-regular simple digraph} \}.$$
Paul Seymour (2005) asked whether $c_r = r$ for every $r \ge 1$. While $c_r = r$ holds for
$r \le 3$, Wolfgang Mader (2008, 2010) disproved $c_r = r$ for $r \ge 8$ with $c_r \le r - \Theta(\sqrt{r})$
and conjectured $\lim_{r \to \infty} c_r = \infty$.

Recent primary milestones:
- **Raphael Steiner** (`arXiv:2604.13700v2`, April 2026): proved $\lceil 3r / 22 \rceil \le c_r \le 7 \lceil r / 8 \rceil$, proved that the asymptotic constant $L := \lim_{r \to \infty} c_r / r$ exists (Corollary 18), and posed **Problem 2**: determine $L$.
- **Bin Chen, Wenshen Wu, and Meishuang Chen** (`arXiv:2610.41372v1`, October 30, 2026): disproved $c_r = r$ for $r \in \{6, 7\}$, proved $\lceil r / 6 \rceil \le c_r \le 5 \lceil r / 6 \rceil$ (establishing the external literature upper bound $L \le 5 / 6 \approx 0.833333$), left $r \in \{4, 5\}$ open, and posed **Problem 1.5**: determine $L$.
- **Earlier `TruthMines` / `experiments/openly-disjoint-cycles` baseline**: defined a capped two-sided regular digraph family $D(b, l)$ satisfying $2 b r = l(l + 1) + b(b - 1)$ whose paper asymptotic bound is $3 - \sqrt{5} \approx 0.7639320225$ (proved in Theorem 5 there to be the strict lower barrier of $D(b, l)$), while Lean 4 previously verified only the two finite bitmask certificates $D(1, 4)$ ($c_{10} \le 8$) and $D(3, 12)$ ($c_{27} \le 21$, giving $L \le 7 / 9 \approx 0.777778$).

## Main Formalized Contributions

This package symbolically formalizes in Lean 4 (`v4.35.0`, zero `sorry`, zero `native_decide`,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only) a strictly stronger infinite
two-parameter family $D^*(b, l)$ of **uncapped transitive-chain two-stage regular digraphs**,
simultaneously advancing both the Lean-verified frontier (from $7/9$ past $3 - \sqrt{5}$ to $C^*$)
and the unconditional mathematical upper bound on $L = \lim_{r \to \infty} c_r / r$ (from
$3 - \sqrt{5} \approx 0.7639320225$ down to $C^* \approx 0.7618195944$):

1. **Symbolic All-Parameter Regularity and Cycle-Separator Theorem (`UncappedTwoSidedDigraph.lean`)**:
   In $D(b, l)$, outgoing arcs of the first $b$ chain vertices were truncated to keep full degree
   into partner heads, wasting $b(b - 1) / 2$ internal chain arcs per side. In $D^*(b, l)$, chain
   rule A1 is the **full transitive tournament** $0 \le i < j < l$:
   - Every chain vertex $j \in \mathrm{Fin}\, l$ receives $j$ internal chain arcs and only $l - j$
     opposite-stage joint arcs, eliminating the $+ b(b - 1)$ penalty:
     $$2 b r = l(l + 1), \qquad k = r - l, \qquad G = 2 b \lceil l / (2b) \rceil.$$
   - For $0 \le i < b$, chain vertex $i$ omits $b - 1 - i$ consecutive partner heads modulo $k$
     (total omitted count $B = b(b - 1) / 2$), while for $b \le i < l$, chain vertex $i$ covers
     $i - b + 1$ consecutive own heads modulo $k$ (total count $A = (l - b)(l - b + 1) / 2$).
     Because $A = B + b k$ (`AdmissibleUncapped.ownArcs_eq_omit_add_mul`), the fractional remainders
     modulo $k$ cancel identically (`card_ruleA2_add_ruleA3_in`), giving every vertex exact
     in-degree and out-degree $r$ (`uncappedDigraph_isRegular`) and separator bound
     $$c(D^*(b, l)) \le t^*(b, l) := \max\!\left(k + b + \left\lceil \frac{(l - b)(l - b + 1)}{2 k} \right\rceil,\; k + 2b,\; G\right)$$
     (`good_uncappedTwoSided`, `seymourNumber_uncapped_le`, `seymourNumber_le_uncapped_mul_ceil`).

2. **Concrete Finite-Degree Improvements and All-$r$ Sub-$(3 - \sqrt{5})$ Linear Bounds
   (`UncappedTwoSidedDigraph.lean`)**:
   - Small-degree improvements over all scaled $D(b, l)$ and literature bounds:
     $c_{34} \le 27$ (`seymourNumber_34_le` via $D^*(4, 16)$),
     $c_{58} \le 45$ (`seymourNumber_58_le` via $D^*(7, 28)$),
     $c_{99} \le 76$ (`seymourNumber_99_le` via $D^*(10, 44)$).
   - First explicit finite-degree breach of $3 - \sqrt{5}$: $D^*(34, 152)$ proves
     $c_{342} \le 261$ (`seymourNumber_342_le`), giving $261 / 342 = 29 / 38 \approx 0.7631579 < 3 - \sqrt{5}$
     (since $(3 \cdot 38 - 29)^2 = 85^2 = 7225 > 7220 = 5 \cdot 38^2$) and the all-$r$ inequality
     `38 * seymourNumber r ≤ 29 * r + 9889` (`seymourNumber_bound_29_div_38`).
   - High-precision ray witness $D^*(162018, 720080)$: proves $c_{1600180} \le 1219049$
     (`seymourNumber_1600180_le`) and the unconditional all-$r$ inequality
     `50000 * seymourNumber r ≤ 38091 * r + 60952450000` (`seymourNumber_bound_38091_div_50000`,
     slope $38091 / 50000 = 0.76182 < 3 - \sqrt{5}$).

3. **Sharp Quartic Asymptotic Constant $C^*$ and Family Optimality (`QuarticAsymptoticBound.lean`)**:
   - Defines the rational envelope $\Phi(w) = \frac{w^4 + 4 w^3 - 2 w^2 + 4 w + 1}{8 w}$ on $(0, 1)$
     and $C^* := \inf_{w \in (0, 1)} \Phi(w)$ (`quarticConstant`).
   - Proves via a derivative-free algebraic factorization (`quarticEnvelope_sub_identity`) that
     $\Phi$ attains its unique strict global minimum on $(0, \infty)$ at the unique positive root
     $w^* \approx 0.5499264735$ of $3 w^4 + 8 w^3 - 2 w^2 - 1 = 0$ (`existsUnique_quarticRoot`),
     with nine-digit rational enclosure (`quarticConstant_enclosure`):
     $$\frac{761819594}{10^9} < C^* < \frac{761819595}{10^9} < \frac{536321}{704000} < \frac{38091}{50000} < 3 - \sqrt{5}.$$
   - Proves along odd-numerator dyadic Bézout rays (`admissible_coprime_ray`,
     `uncappedRatio_coprime_ray_le`) that for every $\varepsilon > 0$, eventually
     $(c_r : \mathbb{R}) / r < C^* + \varepsilon$ (`eventually_seymourNumber_div_lt_quarticConstant`).
   - Proves exact family optimality $C^* < t^*(b, l) / r(b, l)$ for every admissible pair $(b, l)$
     (`quarticConstant_lt_uncappedRatio`), which together with the approximating rays identifies $C^*$ as the infimum
     of the certified separator ratios $t^*(b,l)/r(b,l)$.

## Module Map

| Module | Role |
| :--- | :--- |
| `Statement.lean`, `Defs.lean` | `Digraph`, `IsRegular`, `CycleThrough`, `CycleBound`, `seymourNumber`, `quarticConstant`, `Claim.*` statements, `HasSeparator`, and separator soundness |
| `Scaling.lean` | Vertex blow-up `D.blowUp m` and Hall bipartite matching deletion for degree monotonicity |
| `Certificate.lean`, `Witness10.lean`, `Witness27.lean` | Finite kernel-checked witnesses `D(1, 4)` ($r = 10, t = 8$) and `D(3, 12)` ($r = 27, t = 21$) |
| `Main.lean` | `Good`, `seymourNumber`, `Good.mul_ceil`, non-vacuity `c_r \ge 1` ($r \ge 1$), and $8 \lceil r / 10 \rceil$, $21 \lceil r / 27 \rceil$ |
| `UncappedTwoSidedDigraph.lean` | Symbolic construction, $r$-regularity, separators, and concrete bounds for the infinite uncapped family $D^*(b, l)$ |
| `QuarticAsymptoticBound.lean` | Quartic constant $C^*$, 9-digit enclosure, strict family optimality, and $\limsup_{r \to \infty} c_r / r \le C^* < 3 - \sqrt{5}$ |
| `Solution.lean` | Machine-checked proofs of `Claim.openlyDisjointCyclesSevenNinthsBound` and `Claim.openlyDisjointCyclesQuarticAsymptoticBound` |
