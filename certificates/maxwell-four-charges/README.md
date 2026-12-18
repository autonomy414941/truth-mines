# Four point charges with exactly eleven equilibria (archival, not submitted)

Status: **reproduction of published prior art, kept on a research branch only.**
S. Kintali, *Maxwell conjecture is false for four point charges* (preprint, 7 August 2026), proves
M(4) >= M+(4) >= 11 > 9 = (4-1)^2 by the same mechanism used here: a totally degenerate equilibrium
on the axis of a trigonal pyramid (three unit charges on the unit circle, one apex charge), which
unfolds into eight nearby equilibria, plus three further equilibria forced by the index identity.
This branch adds an explicit rational configuration together with an exact global count.

## Claim checked by `check.py`

The potential V(x) = sum_j q_j / |x - a_j| of the four positive charges in `config.json`

- unit charges at (1, 0, 0) and (-1/2, +-s, 0) with s = 4330127/5000000 (an approximation of sqrt(3)/2),
- charge 4192/625 at (0, 0, 3),

has **exactly 11 critical points in R^3, all nondegenerate** (7 of Morse index 2, 4 of index 1).
So this is a Morse configuration violating the Gabrielov-Novikov-Shapiro form of Maxwell's
conjecture at n = 4, with all equilibria accounted for (not only a lower bound).

## Proof structure (unformalized bridge)

1. *Convex hull.* For positive charges, grad V(x) = 0 expresses x as a convex combination of the
   sites with weights q_j/|x - a_j|^3, so every critical point lies in the convex hull of the
   sites, hence in the initial box B0 = [-5/8, 9/8] x [-29/32, 15/16] x [-1/8, 25/8].
2. *Cover.* `tree.txt` is a preorder bisection tree over B0 (split rule: first coordinate of
   maximal width, exact midpoint). The checker recomputes every leaf box in exact rationals.
3. *Leaf tests* (53,092 leaves):
   - `S<d>` (92): n_d.(x - a_j) > 0 for all sites and all x in the leaf (exact rationals), so
     n_d.grad V = -sum_j q_j n_d.(x - a_j)/|x - a_j|^3 < 0.
   - `D<j>` (73): q_j / max r_j^2 > sum_{k != j} q_k / min r_k^2 (exact rationals), so the field
     of charge j dominates and |grad V| > 0.
   - `G<i>` (2,986): the i-th gradient component has constant sign (interval arithmetic).
   - `X` (49,930): the Krawczyk image K(B) = c - M grad V(c) + (I - M H(B))(B - c) is disjoint
     from B, so B contains no zero of grad V.
   - `U` (11): K(B) lies in the interior of B and every row sum of |I - M H(B)| is < 1; then the
     Newton-type map x -> x - M grad V(x) is a contraction of B into itself, so B contains exactly
     one zero, and the Hessian there is invertible (since ||I - M H|| < 1).
4. *Counting.* Leaves cover B0 and overlap only on faces; every unique zero lies in the interior
   of its own U leaf, so the number of critical points equals the number of U leaves.

Interval arithmetic: endpoint intervals with 128-bit `python-flint` arb endpoints, rounded outward
at every operation; square roots enter only through the monotone map r2 -> r2^(-k/2) evaluated at
the endpoints. The certificate was generated independently by `search_tree.py`
(float64 interval arithmetic widened by one ulp per operation).

Run: `python3 -E -B -O check.py config.json dirs.json tree.txt 11` (about 80 s). Tampered inputs
(apex charge 6.7092, a negative charge, a U leaf relabelled X, a truncated tree, a wrong dominant
charge index) are rejected.

## Exploration notes (`exploration/`)

- *Pair insertion is capped at 21.* Arathoon-Ball-Kvalheim insert two small charges at an
  equilibrium with axisymmetric Hessian; the rescaled limit is a harmonic polynomial whose quartic
  part is the axisymmetric H4 = 3r^4 - 24r^2z^2 + 8z^4. Since grad H4 vanishes at the two points
  (1 : +-i : 0) of the isotropic conic at infinity, the gradient system has fewer than the Bezout
  number 27 of finite solutions: a Groebner-basis count gives exactly 21 finite complex solutions
  for random rational lower-order terms, both C3v-invariant and fully generic
  (`pair_insertion_degree*.py`). ABK's 21 local equilibria are therefore all of them, and an
  asymmetric pair (which adds a tunable axial cubic and a linear term) cannot do better; a random
  scan of the C3v family (`pair_insertion_scan.py`) never exceeds 21.
- *Negative apex charge.* The same degenerate-pyramid family continues to negative apex charges
  (axial degenerate point at height z0 > 1/sqrt(2)); numerically the counts stay at most 11
  (8 local + 3 forced).
- *Positive flat points need many charges (Kelvin designs).* Under the Kelvin transform about a
  point, "positive charges whose potential is flat there to order k+1" (all derivatives of orders
  1..k vanish) is the same as "a positive point measure annihilating every harmonic polynomial of
  degree 1..k". Test functions h = l*g (l a linear form, g a harmonic function of the two in-plane
  variables of degree <= k-1) show that at least 2k atoms are needed for configurations in general
  position (proof sketch; degenerate configurations not fully treated). Numerically
  (`kelvin_design_search.py`, weights bounded below):

  | atoms | degree | best residual |
  |---|---|---|
  | 5 | 3 | 0.12 |
  | 6 | 3 | 1e-14 |
  | 8 | 4 | 0.03-0.05, shrinking only as the weight floor goes to 0 |
  | 9 | 4 | 1e-14 |

  Consequences:
  - five positive charges cannot have a third-order flat point;
  - eight positive charges cannot have a fourth-order flat point, so Kintali's nine-charge Kelvin
    design looks minimal, and an eight-charge flat-point attack on M+(8) >= 51 is closed.

  The C2v (two pairs plus an axial charge) and C4v (square plus an axial charge) five-charge cases
  can be excluded by hand, by Turan-type sign arguments.
- *Six-charge third-order flat points.* Positive six-atom designs exist (a 4-parameter family).
  For the sampled designs the remote equilibria number 0, 4 or 6, with local degree 5, 1 or 3.
  So even a fully real 27-point morsification gives at most 33, and beating Kintali's M+(6) >= 31
  would need that perfect case.
- *Signed four-charge flat points.* For about 70 signed four-atom degree-2 designs, of all sign
  patterns, at most 3 remote equilibria were found, so 8 + 3 = 11 again; no route to 13 here.
