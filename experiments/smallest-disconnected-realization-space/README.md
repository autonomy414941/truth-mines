# Smallest point configuration with a disconnected realization space

Ringel asked in 1956 whether the realization space of an oriented matroid is always connected. It is not. The
smallest examples known have rank 3 and 13 points: Tsukamoto's two oriented matroids, which differ in one basis
([arXiv:1201.2560](https://arxiv.org/abs/1201.2560), Discrete & Computational Geometry 2013). Tsukamoto also
writes that every oriented matroid on fewer than 9 points has a contractible realization space. So the smallest
number of points of a configuration with a disconnected realization space lies between 9 and 13. The dynamic
survey of Ziegler and coauthors (Electronic Journal of Combinatorics DS4, 2024, section 3) lists the
construction of the smallest examples as a major open challenge.

This folder searches a large family of rank-3 configurations for disconnected realization spaces. Every
disconnection the search reports comes with a certificate that is checked in exact rational arithmetic.

## Result

There are rank-3 oriented matroids on 12 elements whose realization spaces are disconnected. So the smallest
number of points lies between 9 and 12. The search certifies 940 such matroids on 12 points among 13,669,003
isomorphism classes, and finds no certificate on 11 or fewer points in the family it searches.

### An example on 12 points

Take the frame 1 = (1, 0, 0), 2 = (0, 1, 0), 3 = (0, 0, 1), 4 = (1, 1, 1), and two free points 5 = (1, s, 0) and
6 = (1, t, 0) on the line through 1 and 2. Add six points, each the intersection of two lines through earlier
points:

| Point | Intersection of the lines through | Vector |
| :--- | :--- | :--- |
| 7 | 1, 3 and 2, 4 | (1, 0, 1) |
| 8 | 1, 4 and 3, 5 | (−1, −s, −s) |
| 9 | 2, 3 and 7, 8 | (0, s, s − 1) |
| 10 | 3, 4 and 5, 9 | (s, s, −(s − 1)²) |
| 11 | 4, 5 and 6, 9 | (s² − s + 1, s²t + s² − 2st + t, (s − 1)(s − t)) |
| 12 | 4, 9 and 6, 10 | (−s(s − 1)(s − t), −s(s²t − 2st + 2t − 1), −(s − 1)²(st − t + 1)) |

The lines with three or more points are {1, 2, 5, 6}, {1, 3, 7}, {1, 4, 8}, {2, 3, 9}, {2, 4, 7}, {3, 4, 10},
{3, 5, 8}, {4, 5, 11}, {4, 9, 12}, {5, 9, 10}, {6, 9, 11}, {6, 10, 12} and {7, 8, 9}. No other bracket vanishes
identically. The bracket of points 2, 11 and 12 is

    [2, 11, 12] = (s − 1)² (s² − t + 1) (st − s + 1).

At (s, t) = (−1, 3/2) and (−1, 5/2) the vectors are, up to positive scalars, the columns of the integer
matrices X1 and X2:

| Point | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| X1 | (1,0,0) | (0,1,0) | (0,0,1) | (1,1,1) | (1,−1,0) | (2,3,0) | (1,0,1) | (−1,1,1) | (0,−1,−2) | (−1,−1,−4) | (3,7,5) | (10,13,16) |
| X2 | (1,0,0) | (0,1,0) | (0,0,1) | (1,1,1) | (1,−1,0) | (2,5,0) | (1,0,1) | (−1,1,1) | (0,−1,−2) | (−1,−1,−4) | (3,11,7) | (14,23,32) |

X1 and X2 have the same chirotope χ: all 220 brackets have the same sign, and exactly the 16 brackets of the 13
lines vanish. The factor st − s + 1 is 1/2 at X1 and −1/2 at X2, and it divides the bracket [2, 11, 12], which χ
makes nonzero. The factors s² − t + 1 and st − s + 1 both vanish at (−1, 2), and X1 and X2 lie in opposite sectors
of that crossing. Tsukamoto's 13-point examples are separated in the same way. `verify.py` checks every claim of
this section in exact arithmetic with the Python standard library alone.

### Proof that the realization space of χ is disconnected

As in Tsukamoto's paper, the realization space of χ is R(χ) = {X ∈ R^(3×12) : χ_X = ±χ} / GL(3, R), where χ_X is
the chirotope of the columns x_1, ..., x_12 of X. A linear map of negative determinant turns χ_X into −χ_X, so
R(χ) = {X : χ_X = χ} / GL⁺(3, R). Write P_k(s, t) for the vectors of the table above.

1. χ(1, 2, 3), χ(1, 2, 4) and χ(2, 3, 4) are positive and χ(1, 3, 4) is negative. So x_4 = a x_1 + b x_2 + c x_3
   with a, b, c > 0. The linear map N_X with N_X(a x_1) = e1, N_X(b x_2) = e2, N_X(c x_3) = e3 has positive
   determinant, depends continuously on X, and satisfies N_(AX) = N_X A⁻¹ for A in GL⁺(3, R).
2. Let y_k = N_X x_k. Then y_1, ..., y_4 are positive multiples of P_1, ..., P_4. χ(1, 2, 5) = 0 and
   χ(2, 3, 5) ≠ 0, so y_5 = λ_5 (1, s, 0) for a unique real s and some λ_5 ≠ 0. In the same way y_6 = λ_6 (1, t, 0).
   s and t are ratios of coordinates of y_5 and y_6 with nonzero denominators, and N_(AX) AX = N_X X, so
   σ(X) = (s, t) is a well-defined continuous map from R(χ) to R².
3. For k = 7, ..., 12 in turn, let ab and cd be the lines that define point k. By induction y_a, y_b, y_c, y_d are
   nonzero multiples of P_a, P_b, P_c, P_d at σ(X). In χ the lines ab and cd are distinct and both pass through k.
   So y_k is a nonzero multiple of (y_a × y_b) × (y_c × y_d), and so of (P_a × P_b) × (P_c × P_d) = P_k at σ(X).
4. Hence N_X X = (P_1, ..., P_12)(σ(X)) diag(λ_1, ..., λ_12) with every λ_k ≠ 0. Since χ(2, 11, 12) ≠ 0, the
   bracket [2, 11, 12] = (s − 1)²(s² − t + 1)(st − s + 1) is nonzero at σ(X), so g = st − s + 1 is nonzero there.
5. So g∘σ is a continuous map from R(χ) to R ∖ {0}. N_X1 and N_X2 are the identity, so σ(X1) = (−1, 3/2) and
   σ(X2) = (−1, 5/2), where g is 1/2 and −1/2. The sets {g∘σ > 0} and {g∘σ < 0} are disjoint, open and nonempty,
   and they cover R(χ). So R(χ) is disconnected, and by the intermediate value theorem no path in R(χ) joins X1
   to X2.

No permutation of the 12 elements other than the identity preserves χ, even up to a global sign (`verify.py`). So
the quotient of R(χ) by the relabelings that preserve the oriented matroid is R(χ) itself, and it is disconnected
too.

Reorienting elements does not change a realization space up to homeomorphism. Some reorientations of χ are
acyclic, and 12 points in the affine plane realize them, so they give a point configuration with a disconnected
realization space.

### What the search shows and what it does not

| Points | Children formed | Classes | Classes with 1 / 2 / 3 parameters | Nonzero kernel | Certified disconnected |
| ---: | ---: | ---: | :--- | ---: | ---: |
| 5 | 10 | 3 | 1 / 1 / 0 | 0 | 0 |
| 6 | 50 | 7 | 2 / 3 / 1 | 0 | 0 |
| 7 | 157 | 16 | 3 / 6 / 6 | 0 | 0 |
| 8 | 520 | 37 | 6 / 14 / 16 | 0 | 0 |
| 9 | 1,969 | 203 | 30 / 77 / 93 | 0 | 0 |
| 10 | 18,597 | 3,027 | 435 / 1,174 / 1,393 | 0 | 0 |
| 11 | 466,748 | 135,575 | 20,588 / 55,738 / 58,550 | 0 | 0 |
| 12 | 34,316,427 | 13,669,003 | 2,074,757 / 5,929,052 / 5,618,176 | 1,197 | 940 |

- The 940 certified classes on 12 points have two parameters (811) or three (129). Each certificate is checked by
  `separate.check` and again by `recheck_certificates.py`, which uses only `sympy` and shares no code with the
  search.
- At 12 points, 257 classes have a nonzero kernel and no certificate was found. They are undecided.
- Classes with one parameter are decided by the interval test. A rerun up to 11 points with the corrected
  sampling (see Audit) finds no certificate, so all 21,065 such classes on at most 11 points have connected
  realization spaces. The run up to 12 points used the earlier sampling, which could skip an interval, so its
  one-parameter classes on 12 points are not decided.
- For two or three parameters the search only looks for certificates of kind (a). A class with no certificate may
  still have a disconnected realization space. So the search does not show that any matroid on 9, 10 or 11
  points has a connected realization space.
- Matroids on 9 to 11 points that this family of constructions does not reach are not tested.

## Audit

Two models from other vendors reviewed the claim, the proof and the code on 2026-12-04 without changing files.

- GPT (Codex CLI, model gpt-6.2-sol, reasoning effort high) recomputed with its own code all 220 brackets of X1 and
  X2, their zero set, the six intersections and the factorization of [2, 11, 12]. It checked the frame
  normalization on transformed copies of X1 and X2, compared the definition of the realization space with
  Tsukamoto's Definition 1.2, section 8.1 of Björner, Las Vergnas, Sturmfels, White and Ziegler, and
  Richter-Gebert's, and found no earlier example on 12 or fewer elements. Verdict: the claim holds.
- Gemini (Antigravity CLI, Gemini 4 Neon, medium) read the proof step by step and recomputed the intersections
  and the factorization by hand. It found no gap in the proof. It could not run code in its read-only mode.

They also found defects in the tools. All of them were fixed before this record:

- The sympy recheck accepted floating-point coefficients, an imaginary unit and malformed steps, and it divided
  vectors by their integer content where the search does not. It now rejects such input, follows the search's
  convention, and exits with status 1 when a certificate fails. All 940 certificates pass the corrected recheck.
- `interval_pairs` skipped an interval of U when the isolating intervals of two roots touched. The one-parameter
  results for at most 11 points come from a rerun with the corrected sampling.
- The general argument gave the factor (0, ∞)^n and left out the assumptions on U. The section below now states
  them.

## Constructions and their realization spaces

A construction starts from the frame e1, e2, e3, e1 + e2 + e3 and adds points one at a time. Each new point is
one of these:

- the intersection of two lines that the earlier points span (no parameter);
- a free point a + T·b on the line through earlier points a and b (one parameter T);
- a free point (T, U, 1) in the plane (two parameters).

Each vector is a polynomial in the parameters p0, p1, p2 with integer coefficients. When the gcd of its three
coordinates has positive degree, the vector is divided by that gcd, taken with its integer content and with a
positive leading coefficient in lex order with p0 > p1 > p2; otherwise the vector is kept as it is. The matroid of
the construction is the set of brackets that vanish identically. It therefore includes incidences that a theorem
forces, such as Pappus's.

Let U be the set of parameter values at which no bracket vanishes other than those that vanish identically. Fix a
chirotope χ that the construction takes at a point of U, and let P(χ) be the set of points of U at which the
construction has chirotope χ up to reorientation. Every realization X of χ is, after a linear map of positive
determinant, the construction at exactly one point of P(χ), with every column multiplied by a nonzero scalar:

- the frame brackets of χ have the signs of e1, e2, e3, e1 + e2 + e3, so a unique linear map N_X of positive
  determinant sends the first four columns to positive multiples of e1, e2, e3 and to e1 + e2 + e3 itself;
- a free point on the line ab is not a multiple of b, because χ makes some bracket of it with b nonzero, so it is a
  multiple of a + T·b for exactly one T;
- a free point in the plane has a nonzero bracket with e1 and e2, so its third coordinate is not zero and it is a
  multiple of (T, U, 1) for exactly one (T, U);
- a point on two lines that χ makes distinct is a multiple of their intersection, and the polynomial vector of the
  intersection is nonzero on U, as is the gcd that divides it.

The parameter values and the scalars depend continuously on X, and the signs of the scalars are constant on each
component of P(χ). So the realization space of χ, as defined in the proof above, is homeomorphic to
P(χ) × (0, ∞)^(n−1): one positive scalar per column except the fourth, which N_X fixes. In particular its
components correspond to those of P(χ). P(χ) is a union of connected components of U. Every irreducible factor of
a bracket is nonzero on U, so its sign is constant on each component of U. To compare chirotopes up to
reorientation, the code multiplies the sign of each point i ≥ 4 by the sign of a fixed bracket of i with two frame
points. Call the result the normalized chirotope.

## Certificates

A certificate is a pair of rational parameter values p1 and p2 with the same normalized chirotope and exactly the
identically vanishing brackets zero. It must also satisfy one of the following:

- (a) some irreducible factor of a bracket has opposite signs at p1 and p2; or
- (b) the construction has one parameter and some factor has a real root between p1 and p2.

In either case p1 and p2 lie in different components of U, so the realization space of that chirotope is
disconnected. `separate.check` verifies a certificate with `fractions.Fraction`. In case (b) it counts the roots
with `sympy`.

Kind (a) needs a change of factor signs that leaves the normalized chirotope unchanged. Such changes form a vector
space over GF(2), the kernel computed by `separate.kernel`. Where the kernel is nonzero, `separate.crossing_pairs`
looks for a real point at which exactly the factors of a small kernel vector vanish, transversally, and returns
the two rational points beside it at which all those factors are positive and all are negative.
`separate.sampled_pairs` groups random rational points by normalized chirotope instead.

For one parameter, `separate.interval_samples` isolates every real root of every factor exactly, refines the
isolating intervals until no two of them touch, and takes one rational point in each interval of U.
`separate.interval_pairs` compares the normalized chirotopes at those points. Two intervals with the same
normalized chirotope give a certificate of kind (b). If no two intervals share a chirotope, every realization
space of the construction is connected. So for one parameter the test is a decision procedure.

For two or three parameters, the search finds only kind (a). A realization space could still be disconnected
there if two components of U have the same factor signs. The search does not detect that case.

Tsukamoto's construction is the test case. In his notation, with parameters s, t and u, the bracket of points 9,
12 and 13 is u(1 − 2s)(1 − 2t + tu − su). The kernel has dimension 1 and consists of the factors 1 − 2s and
1 − 2t + tu − su. `crossing_pairs` returns a certificate at s = t ≈ 1/2, u ≈ −1.0135 in under a second.

## Enumeration

`enumerate_constructible.py` builds the constructions level by level up to isomorphism of the matroid, with at
most a given number of parameters. Each class is represented by one construction. Its key is a canonical form,
computed with nauty, of the incidence graph of points and lines with at least three points. Every child of every
class is formed, so level n contains every matroid on n points that such a construction produces. A construction
of the same matroid parametrizes the same realization space, so testing one representative per class is enough.

Tsukamoto's 9-, 10- and 11-point prefixes each occur exactly once in the corresponding levels.

## Files

| File | Content |
| :--- | :--- |
| `verify.py` | Exact check of the 12-point example and the facts its proof uses, with the Python standard library alone |
| `constructions.py` | Constructions as polynomial vectors, and their brackets |
| `separate.py` | Factor analysis, the GF(2) kernel, the certificate finders and the exact check |
| `enumerate_constructible.py` | Enumeration of the classes and the test of each one |
| `recheck_certificates.py` | Independent recheck of certificate files with `sympy` alone |
| `test_separate.py` | Tests: Tsukamoto's certificate, the exact check, the interval samples, the vector convention, and the class counts up to 9 points |
| `test_recheck_certificates.py` | Tests: the recheck accepts the example above and Tsukamoto's certificate, and rejects broken or malformed ones |
| `prior-work.md` | Search of ten venues for earlier work, and a reading of the hits |
| `results/enumeration-12-points.log` | Counts per level of the run up to 12 points with at most 3 parameters |
| `results/certificates-12-points.jsonl` | The 940 certificates on 12 points |
| `results/kernel-12-points.jsonl` | The 1,197 classes on 12 points with a nonzero kernel, certified or not |
| `results/recheck-12-points.log` | Output of `recheck_certificates.py` on the 940 certificates |
| `results/enumeration-11-points-corrected-intervals.log` | Counts per level of the rerun up to 11 points with the corrected interval sampling |

## Reproduce

`verify.py` needs only Python 3. The other scripts need Python 3.12 with `python-flint` 0.9, `numpy`, `sympy` and
`pynauty`; `recheck_certificates.py` needs only `sympy`.

```sh
python3 verify.py
python3 -m unittest test_separate test_recheck_certificates -v
python3 enumerate_constructible.py 11 3 out-11 14      # minutes on 14 cores
python3 enumerate_constructible.py 12 3 out-12 14      # about 6.5 hours on 14 cores, at most 5 GB of memory
python3 recheck_certificates.py out-12/certificates.jsonl
```

The last argument of `enumerate_constructible.py` is the number of worker processes. The run up to 12 points writes
the certificates in the order in which the classes finish, so the lines of `certificates.jsonl` can come out in a
different order.
