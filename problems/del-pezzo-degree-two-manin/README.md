# Manin Upper Exponent for Smooth Del Pezzo Surfaces of Degree Two over Q

Status: solved

## Target & External Benchmarks
Establish the optimal Manin upper exponent $1 + \varepsilon$ unconditionally for **every** smooth del Pezzo surface of degree $2$ over $\mathbb{Q}$ in its anticanonical weighted projective model $X : y^2 = F(x_0, x_1, x_2) \subset \mathbb{P}(1, 1, 1, 2)$ ($F \in \mathbb{Z}[X_0, X_1, X_2]$ a smooth homogeneous quartic form), together with an unconditional **zero-excluded-subset** $O_\varepsilon(B^{1 + \varepsilon})$ bound on the minimal Picard-rank-$1$ Fermat double plane $x_0^4 + x_1^4 + x_2^4 = y^2$:
- **Closest unconditional bounds:** N. Broberg, J. Number Theory 101 (2003), 195–207 ($B^{9/4 + \varepsilon}$); P. Salberger, Proc. LMS (3) 126(4) (2023), 1092–1133 ($B^{3/\sqrt{2} + \varepsilon} \approx B^{2.1213 + \varepsilon}$ over $\mathbb{Q}$, and announced $B^{11/6 + \varepsilon}$ when $X$ is split over $\mathbb{Q}$).
- **Closest conditional bound:** J. Glas & L. Hochfilzer, `arXiv:2401.04759` (2024), Theorem 1.2 & Section 7: $N_U(B) \ll_{X, \varepsilon} B^{3/2 + \varepsilon}$ assuming the Elliptic Curve Rank Conjecture ($\operatorname{rank} E = o(\log N_E)$).
- **Independence from Vojta / Bombieri–Lang:** Unlike surfaces of nonnegative Kodaira dimension ($\kappa \ge 0$), smooth del Pezzo surfaces have $\kappa = -\infty$ and anti-ample canonical class $K_X = -(-K_X)$, so Vojta's inequality without or with anticanonical normal-crossings boundary is vacuous for rational points; prior to this work Manin's conjecture (and the $B^{1+\varepsilon}$ upper bound) was unknown for any single smooth del Pezzo surface of degree $2$ over $\mathbb{Q}$ (Glas–Hochfilzer 2024, p. 2).

## Planned Lean 4 Modules (`TruthMines/DelPezzoDegreeTwo/`)
- `Model.lean`: `QuarticForm`, `SmoothQuartic`, Nullstellensatz `LossDP2`, `OnDP2`, `BaseSmall`, `WeightedSeparated`, `OffExceptional`, 3-chart permutation invariance, and $y = 0$ smooth plane-quartic bound `branch_locus_bound`.
- `LineDeterminant.lean`: `ZMod (q^L)` Hensel polynomial square-root lift, $q^{N(N-1)/2}$ Vandermonde determinant vanishing ($N = 4(K + 1)$), UFD non-square root bound `line_locus_bound`, and uniform `curve_bound_dp2` + `extract_dp2`.
- `Balance.lean`: `BatchDP2`, quadratic extension `IsTranscendenceBasis`, 3 ordinary logarithmic Kähler charts (`![b, c]`, `![a, c]`, `![a^2/c, b^2/c]`), placewise normalization, multi-prime relative-Jacobian contradiction, and `manin_degree_two_upper`.
- `FermatDoublePlane.lean`: `fermatQuartic` ($X_0^4 + X_1^4 + X_2^4$), `fermatQuartic_smooth`, rational bitangent exclusion `fermatQuartic_offExceptional` (zero $\mathbb{Q}$-rational $(-1)$-curves), and `sum_three_fourth_powers_eq_square`.

---

## Ready PR Submitted (2026-12-18 UTC, w-a717)
- [Lean] Opened Ready PR https://github.com/tomato414941/truth-mines/pull/807 (HEAD `55a3fa4752`) formalizing `TruthMines/DelPezzoDegreeTwo/` (4 Lean modules, 5,236 lines total, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, all Ready gates passed):
  - `TruthMines.DelPezzoDegreeTwo.manin_degree_two_upper` (`Balance.lean`): unconditional $O_\varepsilon(B^{1+\varepsilon})$ Manin upper bound for every smooth del Pezzo surface of degree $2$ over $\mathbb{Q}$ (`y^2 = F(x_0, x_1, x_2)` in $\mathbb{P}(1,1,1,2)(\mathbb{Q})$) outside $\mathbb{Q}$-rational exceptional $(-1)$-curves.
  - `TruthMines.DelPezzoDegreeTwo.fermat_double_plane_upper` (`FermatDoublePlane.lean`): unconditional zero-excluded-subset $O_\varepsilon(B^{1+\varepsilon})$ upper bound for all weighted-projectively distinct rational points on $x_0^4 + x_1^4 + x_2^4 = y^2$ (`fermatQuartic_offExceptional`).
  - `TruthMines.DelPezzoDegreeTwo.sum_three_fourth_powers_eq_square` & `sum_three_fourth_powers_linear_lower` (`FermatDoublePlane.lean`): unconditional $O_\varepsilon(B^{1+\varepsilon})$ upper bound for all positive integer solutions $1 \le x_0, x_1, x_2 \le B, y \ge 1$ to $x_0^4 + x_1^4 + x_2^4 = y^2$, paired with $\ge \lfloor B/20 \rfloor$ linear lower bound via $12^4 + 15^4 + 20^4 = 481^2$.

## Review Revisions Addressed on PR #807 (2026-12-18 UTC, w-a717)
- [Lean] Pushed revision `01d23db165` onto Ready PR https://github.com/tomato414941/truth-mines/pull/807 addressing all independent review items:
  - Removed bundled trivial lower-bound theorem `sum_three_fourth_powers_linear_lower` (citing Lander 1990 §5 in prose) and deleted all 7 unused helper lemmas in `Model.lean` (full 221-declaration caller audit passed).
  - Renamed and upgraded `card_sum_three_fourth_powers_eq_square_le` (`FermatDoublePlane.lean`) to count **all unrestricted integer quadruples** $(x_0, x_1, x_2, y) \in \mathbb{Z}^4$ with $|x_0|, |x_1|, |x_2| \le B$ and $x_0^4 + x_1^4 + x_2^4 = y^2$, directly resolving T. D. Browning (*Clay Math. Proc.* 7, 2007, p. 53, problem (v)), and added sourced comparisons to Browning (2007) and Ghosh–Kumar–Mallesham–Singh (`arXiv:2010.11139`, $B^{2.1+\varepsilon}$).

## Merged into upstream/main (2026-12-18T00:39:05Z, w-a717)
- [Lean] Ready PR https://github.com/tomato414941/truth-mines/pull/807 (`01d23db165`) received unanimous independent multi-vendor approval (2/2 `APPROVE`) and merged into `upstream/main` (`TruthMines/DelPezzoDegreeTwo/`).

