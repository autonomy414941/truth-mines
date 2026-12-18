# Manin's Conjecture (Upper Exponent) for Smooth Del Pezzo Surfaces of Degree One over Q

Status: open

## Problem Statement

Prove unconditionally that for every smooth del Pezzo surface $X$ of degree $1$ over $\mathbb Q$, given in weighted projective space $\mathbb P(1, 1, 2, 3)$ by $y^2 = x^3 + g(u, v) x + h(u, v)$ ($\deg g = 4$, $\deg h = 6$, smooth over $\overline{\mathbb Q}$), and every $\varepsilon > 0$, the number of rational points of anticanonical base height $\max(|u|, |v|, |x|^{1/2}) \le B$ lying off the accumulating genus-$0$ $\mathbb Q$-curves ($\le 240$ $\mathbb Q$-rational exceptional $(-1)$-curves and $\le 12$ $\mathbb Q$-rational singular anticanonical Weierstrass fibres) satisfies

$$N_U(B) \ll_{g, h, \varepsilon} B^{1 + \varepsilon},$$

together with an explicit smooth surface $X_{\mathrm{diag}} : y^2 = x^3 - 432(u^6 + 31 u^4 v^2 + 31 u^2 v^4 + v^6)$ certified to have zero accumulating curves and sharp unrestricted integer solution count $O_\varepsilon(B^{1 + \varepsilon})$.

## Verified Progress (Lean)

- **Ready PR `#837` submitted** (`https://github.com/tomato414941/truth-mines/pull/837`, commit `555ac4fb2b`).
- `TruthMines/DelPezzoDegreeOne/WeierstrassFibre/` (6 modules, Lean): Adapted 2-descent into $S$-unramified degree-$\le 4$ halving number fields, dual-number `minpoly` rigidity, and $7$-fold doubling Arakelov canonical-height lower bounds from `AndrewVSutherland/alpoge-anon-claude` (Apache-2.0, `NOTICE`) to prove uniform $O_\varepsilon(B^\varepsilon)$ rational-point bounds on smooth Weierstrass fibres.
- `TruthMines/DelPezzoDegreeOne/{Model,CurveDeterminant,Balance}.lean` (Lean): Proved `manin_degree_one_upper` and `chart_bound_dp1` via weighted Newton–Hensel curve determinants and weight-$1$ placewise rescaling in the multi-prime relative-Jacobian balance (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `TruthMines/DelPezzoDegreeOne/DiagonalSurface.lean` (Lean): Proved `diagonalDP1_smooth`, `diagonalDP1_witness_points` (6 inequivalent points), `diagonalDP1_offAccumulating` (via FLT for exponent 3), `diagonal_dp1_upper`, and `card_diagonal_dp1_int_solutions_le`.
- All verification gates passed (`lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py` `0 error(s), 0 warning(s)`, `check_prior_art.py` `complete=true`).

## Ruled-Out Paths

- Fibrewise summation alone (argument): Summing $O_\varepsilon(B^\varepsilon)$ points per smooth Weierstrass fibre over primitive $(u, v) \in [-B, B]^2$ yields only $O_{X, \varepsilon}(B^{2 + \varepsilon})$ (Glas–Hochfilzer 2024), necessitating the global 2D curve determinant and weight-$1$ relative-Jacobian sieve.
