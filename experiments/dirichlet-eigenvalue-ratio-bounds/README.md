# Upper bounds for the third Dirichlet eigenvalue of planar domains

Let `0 < lambda1 < lambda2 <= lambda3 <= ...` be the eigenvalues of the Dirichlet Laplacian on a
bounded domain of the plane. This directory contains a computer-assisted proof of two universal
inequalities.

**Claim.** For every bounded domain of the plane,

    lambda3 / lambda1              <=  3775663/1024000  <  3.6872,
    (lambda2 + lambda3) / lambda1  <=  5400747/1024000  <  5.2742.

The best published bounds that the search in [literature-notes.md](literature-notes.md) found are 3.83103
(Ashbaugh and Benguria, 1996) and 5.3507 (Chen and Zheng, 2011). The values conjectured or
suspected to be optimal are much lower: 5.077 for the sum (the disk, conjecture of Payne, Pólya
and Weinberger) and at least 35/11 = 3.1818 for the third ratio (a rectangle).

The claim has not been peer reviewed. The proof uses two published theorems, stated in
[the last step](#9-the-two-global-bounds); everything else is proved below and checked by
`verify_cover.py` in exact rational arithmetic.

**With a third theorem.** In 2026 Li, Tang and Zhang announced a proof of the reciprocal-gap
inequality of Ashbaugh and Benguria ([arXiv:2607.01135](https://arxiv.org/abs/2607.01135)).
For `lambda2/lambda1 >= 2.248` it bounds `lambda3/lambda1` better than the certificates of
this directory do. If it is used there in their place, the second bound becomes

    (lambda2 + lambda3) / lambda1  <=  1345251/256000  <  5.2549,

and the first bound does not change. `verify_cover.py` prints these values too. The preprint
was not checked here; the claim above does not depend on it.

More precisely, write `x = lambda2/lambda1`. Each row of this table is an interval of `x`. For
`x` in that interval, both ends included, the proof gives `lambda3/lambda1 < t(x)`, where `t`
is the affine function with the two values in the row. At 1.6, 1.8 and 2.2 two rows meet with
different values; both bounds hold there.

| x from | x to  | t at the left end | t at the right end | cells |
| :----- | :---- | :---------------- | :----------------- | ----: |
| 1.512  | 1.53  | 3.68717           | 3.67075            |    22 |
| 1.53   | 1.56  | 3.67075           | 3.64325            |    25 |
| 1.56   | 1.6   | 3.64325           | 3.60635            |    33 |
| 1.6    | 1.7   | 3.61111           | 3.51775            |    41 |
| 1.7    | 1.8   | 3.51775           | 3.42476            |    40 |
| 1.8    | 1.9   | 3.42549           | 3.33140            |    27 |
| 1.9    | 2     | 3.33140           | 3.23767            |    33 |
| 2      | 2.1   | 3.23767           | 3.14431            |    29 |
| 2.1    | 2.2   | 3.14431           | 3.05168            |    23 |
| 2.2    | 2.3   | 3.05205           | 2.95796            |    19 |
| 2.3    | 2.4   | 2.95796           | 2.86423            |    24 |
| 2.4    | 2.5   | 2.86423           | 2.77124            |    22 |
| 2.5    | 2.539 | 2.77124           | 2.73517            |    22 |

The exact values of `t` are fractions in `certificates.json.gz`; the table rounds them to five
decimals. The first one is exactly 3775663/1024000 = 3.6871709...

## Check the proof

`verify_cover.py` needs only the Python standard library.

    python verify_cover.py

It prints one line for each interval, then

    all 360 certificate pairs accepted
    lambda3/lambda1 <= 3775663/1024000 = 3.687171
    (lambda2 + lambda3)/lambda1 <= 5400747/1024000 = 5.274167
    with the reciprocal-gap inequality for x >= 281/125 as a third cited theorem:
    lambda3/lambda1 <= 3775663/1024000 = 3.687171
    (lambda2 + lambda3)/lambda1 <= 1345251/256000 = 5.254887

The check takes a few seconds, and it also runs under `python -O`: no check is an `assert`
statement.

`independent_verify.py` is a second verifier, also for the standard library alone:

    python independent_verify.py

It imports none of the other files. A different model (GPT, `gpt-6.2-sol`) wrote it while
reviewing the proof: it derived the relations of step 3 again from the definitions, built the
system in its own code, and checks the same certificate file. It ends with the same two
fractions. It does not compute the two values with the third theorem.

`python -m pytest` runs the tests; those in `test_moment_model.py` and
`test_cell_certificate.py` need `numpy` and `scipy`, and the latter also `clarabel`.

## Produce the certificates again

    pip install numpy scipy clarabel
    python prove_plan.py 13

This writes `certificates.json.gz` (13 intervals, 360 cells). The solver works in floating
point, so another version of it can return other multipliers and other cells. That does not
matter for the proof: `verify_cover.py` decides, and it trusts nothing that the solver returns.

## The proof

### 1. Setting

Let `Omega` be a bounded domain of the plane, that is a bounded connected open set. Scaling
`Omega` scales every eigenvalue by the same factor, so assume `lambda1 = 1`. Write `x = lambda2`
and suppose that `lambda3 >= t` for a number `t > x`. The goal is a contradiction.

Let `u1, u2` be orthonormal eigenfunctions for `lambda1, lambda2` in `H^1_0(Omega)`, with `u1 >=
0`. Such a `u1` exists because `lambda1` is simple on a connected set, and `u1`, like every
Dirichlet eigenfunction of a bounded open set, is bounded. Fix a rational `beta > 1` and set

    f0 = u1,      f1 = u1^beta / |u1^beta|,      U = u2,

where `|.|` is the norm of `L^2(Omega)`. Because `u1` is bounded, nonnegative and in `H^1_0`,
every power `u1^s` with `s >= 1` is in `H^1_0`, with gradient `s u1^(s-1) grad u1`. Products of
these functions with the coordinates are in `H^1_0` too, because `Omega` is bounded.

These are standard facts, and no regularity of the boundary is needed for them. The heat kernel
of the Dirichlet Laplacian of `Omega` is at most the heat kernel of the plane, so the heat
semigroup maps `L^2` to bounded functions; an eigenfunction is its own image up to a factor,
so it is bounded. On the range `[0, max u1]` the function `r -> r^s` is continuously
differentiable with a bounded derivative, and it vanishes at 0; the chain rule for Sobolev
functions then gives `u1^s` in `H^1_0` with the gradient above. A product of two bounded
functions of `H^1_0` is in `W^{1,1}_0`.

Two facts are used all the time. For `F` in `W^{1,1}_0(Omega)` and coordinates `a, b`,

    int d_a F = 0,        int a d_b F = -delta_ab int F.                               (1)

For every `phi` in `H^1_0(Omega)`,

    int grad u1 . grad phi = int u1 phi,      int grad u2 . grad phi = x int u2 phi.   (2)

### 2. Eleven vectors and 29 unknowns

Let `X, Y` be orthonormal coordinates of the plane; step 4 fixes them. Consider the vectors

    F_i = f_i,    P_i^a = a f_i,    Q_i^a = d_a f_i     (i = 0, 1;  a = X, Y),    U

of `L^2(Omega)`. Put `b_0 = 1`, `b_1 = beta`. The unknowns are these 29 integrals:

| name                     | meaning                                               |
| :----------------------- | :---------------------------------------------------- |
| `m`                      | `<f0, f1>`                                            |
| `x1_ij_a`                | `int a f_i f_j` for `ij = 00, 01, 11`                 |
| `x2_ij_ab`               | `int a b f_i f_j`                                     |
| `g_ij_xx`, `g_ij_xy`     | `int d_a f_i d_b f_j` for `ab = XX, XY`               |
| `c`                      | `<f1, U>`                                             |
| `r_i_a`                  | `<a f_i, U>`                                          |
| `h_a`                    | `<f1, d_a U>`                                         |

### 3. Relations

Every inner product of two of the eleven vectors is an affine function of the unknowns.
`moment_model.Model.inner` lists them. The ones that need an argument are these.

- `<F_i, Q_j^a> = 0`. The integrand is a constant times `d_a (u1^(b_i + b_j))`; use (1).
- `<P_i^a, Q_j^b> = -(b_j / (b_i + b_j)) delta_ab <f_i, f_j>`. The integrand is
  `a` times a constant times `d_b (u1^(b_i + b_j))`; use (1).
- `int d_a f_i d_b f_j` is symmetric in `(a, b)`, because it is a constant times
  `int u1^(b_i + b_j - 2) d_a u1 d_b u1`. Its trace is
  `int grad f_i . grad f_j = (b_i b_j / (b_i + b_j - 1)) <f_i, f_j>`: with `s = b_i + b_j`,
  take `phi = u1^(s-1)` in (2) to get `(s - 1) int u1^(s-2) |grad u1|^2 = int u1^s`.
  So `g_ij_yy` is known from `g_ij_xx` and `m`.
- `<Q_0^a, U> = -<u1, d_a u2> = -((x - 1)/2) <a u1, u2>`. Take `phi = a u1` in the second
  equation of (2) and `phi = a u2` in the first, and subtract. The terms with
  `a grad u1 . grad u2` cancel, and `int (u1 d_a u2 - u2 d_a u1) = (x - 1) int a u1 u2`
  remains. By (1) the left side is `2 int u1 d_a u2`.
- `<Q_1^a, U> = -h_a`, by (1) applied to `F = f1 u2`.

Two more matrices are positive semidefinite besides the Gram matrix of the eleven vectors:

- the Gram matrix of `g, X g, Y g` with `g = sqrt(f0 f1)`, whose entries are `m`, `x1_01_a`,
  `x2_01_ab`;
- the matrix `int d_a f0 d_b f1`, because it is `int w d_a u1 d_b u1` with the weight
  `w = beta u1^(beta - 1) / |u1^beta| >= 0`.

The energy of the functions `a f_i` is also affine in the unknowns: with `s = b_i + b_j`,

    int grad(a f_i) . grad(b f_j) = (b_i b_j / (s - 1)) ( x2_ij_ab + (2 delta_ab / s) <f_i, f_j> ).   (3)

Proof. Expand the product. The three terms without `a b` are `delta_ab <f_i, f_j>` and two
cross terms, which by the second relation above add up to `-delta_ab <f_i, f_j>`. What remains
is `b_i b_j int a b u1^(s-2) |grad u1|^2` up to the normalising constants. Take
`phi = a b u1^(s-1)` in (2): `(s - 1) int a b u1^(s-2) |grad u1|^2 = int a b u1^s -
(1/s) int grad(a b) . grad(u1^s)`, and by (1) the last integral is `-2 delta_ab int u1^s`.

`test_moment_model.py` compares every relation of this step with Gauss quadrature on two
rectangles, a right isosceles triangle and a circular sector of 60 degrees.

### 4. The frame

Fix rational numbers `al = (al0, al1)` and `bb = (b0, b1)` with `al0, b0 > 0` and
`al1, b1 >= 0`. Put `f = al0 f0 + al1 f1` and `g = b0 f0 + b1 f1`. Both have a positive inner
product with `u1`, because `m = <f0, f1> >= 0`.

For a unit vector `n` and a number `y0` let `Y = n . z - y0`. The function `Y f` is orthogonal
to `u1` when `y0 = n . <z f, u1> / <f, u1>`. It is then orthogonal to `u2` when `n` is orthogonal
to the vector `<z f, u2> - <f, u2> <z f, u1> / <f, u1>` of the plane. Such an `n` exists. Let
`X = e . z - x0` with `e` a unit vector orthogonal to `n`, and choose `x0` so that `X g` is
orthogonal to `u1`.

So the trial functions

    phi_Y = Y (al0 f0 + al1 f1),      phi_X = X (b0 f0 + b1 f1),      f1

satisfy three linear equations in the unknowns:

    <phi_Y, u1> = 0,      <phi_Y, u2> = 0,      <phi_X, u1> = 0.

Replace `u2` by `-u2` if needed so that `c = <f1, u2> >= 0`. Then replace `X` by `-X`, that is
`e` by `-e` and `x0` by `-x0`, if needed so that `p = <phi_X, u2> >= 0`. Neither change affects
the three equations. The relations of step 3 hold in any orthonormal coordinates, so they hold
for `X, Y`.

The three parameters `p, m, c` therefore satisfy

    p >= 0,      0 <= m <= 1,      0 <= c <= 1,

the last two because `f0, f1, u2` are unit vectors and `f0, f1 >= 0`.

### 5. Three inequalities from the third eigenvalue

Let `phi` be in `H^1_0(Omega)` and expand it in an orthonormal basis of eigenfunctions that starts
with `u1, u2`. If `lambda3 >= t`, then

    int |grad phi|^2 - t |phi|^2 + (t - 1) <phi, u1>^2 + (t - x) <phi, u2>^2 >= 0.

For the three trial functions this gives, with (3) and step 4,

    (Y)   E(phi_Y) - t |phi_Y|^2 >= 0,
    (X)   E(phi_X) - t |phi_X|^2 + (t - x) p^2 >= 0,
    (W)   (t - 1) m^2 + (t - x) c^2 >= t - beta^2 / (2 beta - 1).

`E` is the energy `int |grad . |^2`; `E(phi_Y)`, `|phi_Y|^2`, `E(phi_X)`, `|phi_X|^2` are affine
in the unknowns and `E(f1) = beta^2 / (2 beta - 1)`. Inequality (Y) is linear. The other two
contain the squares `p^2`, `m^2`, `c^2` with positive coefficients, which is the only place
where the problem is not convex.

### 6. Cells

Cover the set of parameters by cells

    p_lo <= p <= p_hi,      m_lo <= m <= m_hi,      c_lo <= c <= c_hi.

On a cell, `z^2 <= (z_lo + z_hi) z - z_lo z_hi` for each of the three parameters. Replacing the
squares in (X) and (W) by these affine upper bounds gives a system of linear equations, linear
inequalities and positive semidefinite matrices in the 29 unknowns. This relaxed system holds
for the true values of the unknowns whenever `(p, m, c)` lies in the cell.

For the unbounded cells `p >= p_lo`, inequality (X) is replaced by `E(phi_X) - x |phi_X|^2 >= 0`.
It follows from (X) because `p^2 <= |phi_X|^2` and `t >= x`.

`moment_model.Model.system` builds the relaxed system.

### 7. Certificates

A certificate for a cell at a point `(x, t)` consists of a symmetric matrix `Z_k` for each
positive semidefinite matrix `G_k(v)` of the system, a number `nu_j >= 0` for each inequality
`a_j(v) >= 0` and a number `mu_l` for each equation `e_l(v) = 0`, such that

    sum_k <Z_k, G_k(v)> + sum_j nu_j a_j(v) + sum_l mu_l e_l(v) = -kappa

holds identically in the unknowns `v`, with every `Z_k` positive definite and `kappa > 0`. At a
solution of the relaxed system the left side is nonnegative. So the relaxed system has no
solution, and no domain with `lambda2/lambda1 = x` and `lambda3/lambda1 >= t` has its
parameters in the cell.

`exact_check.check_point` checks a certificate with fractions: the identity coefficient by
coefficient, and positive definiteness by elimination with positive pivots.

### 8. Intervals of x

Let `t` be affine in `x` on an interval `[x_lo, x_hi]`, with `t > x` on it. Every coefficient of
the relaxed system is then affine in `x`: `x` and `t` enter only through the factors `t`,
`t - 1`, `t - x` and `(x - 1)/2`.

Take a certificate at each end of the interval, and require that the two give the same
multiplier to every constraint whose coefficients change with `x`. For a point
`x = (1 - s) x_lo + s x_hi` interpolate the multipliers linearly. The interpolated matrices are
positive definite and the interpolated numbers are nonnegative. Each term of the left side of
the identity is a multiplier times a constraint in which at most one of the two factors
depends on `s`, so the left side is affine in `s`. It equals `-kappa_lo` at `s = 0` and `-kappa_hi`
at `s = 1`, so it is negative for every `s`. The pair therefore excludes the cell for every
`x` of the interval, with the bound `t(x)`.

`exact_check.check_pair` checks both certificates and the sharing condition.

### 9. The two global bounds

`verify_cover.py` checks for each interval of the table that the cells cover
`p >= 0, 0 <= m <= 1, 0 <= c <= 1` and that each cell has an accepted pair. By steps 4 to 8, no
bounded domain of the plane has `1.512 <= x <= 2.539` and `lambda3/lambda1 >= t(x)`.

Two published theorems cover the other values of `x`.

- Ashbaugh and Benguria: `lambda2/lambda1 <= (j_{1,1}/j_{0,1})^2` for every bounded domain,
  where `j_{0,1}` and `j_{1,1}` are the first positive zeros of the Bessel functions `J_0` and
  `J_1`. `verify_cover.bessel_ratio_upper` checks from the power series of `J_0` and `J_1`
  that `j_{0,1} > 2.4048` and `j_{1,1} < 3.8318`, so the constant is below 2.539 and
  `x <= 2.539`.
- Yang's first inequality with `n = 2` and `m = 2`:
  `(lambda3 - lambda1)(lambda3 - 3 lambda1) + (lambda3 - lambda2)(lambda3 - 3 lambda2) <= 0`,
  that is `lambda3/lambda1 <= 1 + x + sqrt(2x - (1 + x^2)/2)`. The right side and its sum with
  `x` increase on `[1, 2]`. For `x <= 1.512` this gives `lambda3/lambda1 < 3.687130` and
  `(lambda2 + lambda3)/lambda1 < 5.199130`.

The bound for `lambda3/lambda1` is the largest of Yang's value at 1.512 and the values of `t` at
the ends of the intervals. The bound for the sum is the largest of the corresponding values of
`x + t`. Both maxima are computed by `verify_cover.bounds`.

The third theorem, used only for the last two printed values, is the reciprocal-gap inequality
in the plane: with `K = (j_{1,1}/j_{0,1})^2` and `y = lambda3/lambda1`,

    1/(x - 1) + 1/(y - 1) >= 2/(K - 1).

For `2(x - 1) > K - 1` it gives `y <= R(x) = 1 + (K - 1)(x - 1) / (2(x - 1) - (K - 1))`. Both
`R(x)` and `x + R(x)` decrease in `x` as long as `x <= K`, which the theorem of Ashbaugh and
Benguria guarantees, and `R` increases with `K`. `verify_cover.bounds_with_reciprocal_gap`
therefore uses the certificates for `x <= 2.248` and the value of `R` at 2.248, computed with
the upper bound for `K` from the Bessel series, for larger `x`.

## Comparison with the published curves

Ashbaugh and Benguria gave upper bounds for `lambda3/lambda1` as a function of `x`. Levitin and
Yagudin quote them as five curves, the best one changing with `x` (see
[literature-notes.md](literature-notes.md)). For large `x` the reciprocal-gap inequality of 2026 is below
all of them. The table compares the lowest of these earlier bounds with `t(x)`. The earlier
values in it are floating point evaluations of the quoted formulas, made for this comparison
only; they are not part of the proof.

| x     | t(x) here | lowest earlier bound | its value |
| :---- | :-------- | :------------------- | :-------- |
| 1.512 | 3.6872    | Yang                 | 3.6871    |
| 1.6   | 3.6063    | Yang                 | 3.7916    |
| 1.7   | 3.5177    | `H(x) - x`           | 3.7992    |
| 1.8   | 3.4248    | `H(x) - x`           | 3.6707    |
| 2     | 3.2377    | `H(x) - x`           | 3.4227    |
| 2.2   | 3.0517    | reciprocal gap       | 3.1439    |
| 2.3   | 2.9580    | reciprocal gap       | 2.8849    |
| 2.4   | 2.8642    | reciprocal gap       | 2.7080    |
| 2.5   | 2.7712    | reciprocal gap       | 2.5795    |

So `t(x)` is the lower bound for `1.5121 <= x <= 2.247`. Yang's bound is lower from 1.512 to
about 1.51202, and the reciprocal-gap bound is lower from about 2.2475 on. The result of this
directory is therefore the part of the curve between these two points. It lowers the bound for
`lambda3/lambda1`, whose largest value moves from `x = 1.657` to `x = 1.512`. It also lowers
the bound for the sum: the lower of the two curves has its largest sum where they meet, near
`x = 2.2475`. The verifier switches at 2.248, and its bound 5.254887 is the value of
`x + t(x)` there.

## How the certificates are found

`cell_certificate.Finder` asks the solver Clarabel for multipliers of a pair, with every matrix
at least `10^-6` times the identity. It rounds the result to fractions with denominator
`2^44`. Rounding breaks the identity by tiny amounts. Each unknown is the only unknown in one
entry of the Gram matrix, so the finder repairs the identity exactly by changing the
corresponding entries of the Gram multiplier. `cover_interval.cover` halves a cell when no pair
is found for it. `node_values.py` finds by bisection the smallest `t` that works at a single
value of `x`; `prove_plan.py` uses these values plus a margin of 1/1024 at the ends of each
interval.

The exponent `beta` and the weights `al1`, `b1` were chosen by trying a grid of values at five
values of `x`. They are `(3/2, 3/4, 1/16)` up to `x = 1.6`, then `(7/5, 1, 1/4)` up to 1.8,
`(7/5, 1, 1/2)` up to 2.2 and `(7/5, 1, 1)` after that.

## Limits

- The bounds are what this relaxation gives with three trial functions and one power of `u1`.
  They are not sharp. At a single value of `x` the method stops close to the table: the
  bisection values are `t = 3.6833` at `x = 1.515` and `t = 2.7342` at `x = 2.539`.
- The left end 1.512 is close to where Yang's bound and the bound of this method cross: at
  1.512 they are 3.68713 and 3.68717. A better bound near `x = 1.5` needs a relaxation that is
  stronger than both there.
- The relaxation is weak at the right end: `x = 2.5387...` holds only for the disk, where
  `lambda3/lambda1` is 2.5387, and the certificates give 2.7352 at 2.539. The reciprocal-gap
  inequality is sharp there. This is why the certificates for `x > 2.248` add nothing once
  that inequality is used.
- The proof is for the plane. The relations of step 3 use two coordinates.
- The claim rests on the two cited theorems and on the correctness of the checking code:
  `moment_model.py`, `exact_check.py` and `verify_cover.py`, about 500 lines together, or
  `independent_verify.py`, about 400 lines. Two language models reviewed the proof. They found
  defects in the wording and in the checker, which are fixed, and no error in the argument. No
  person has checked it.

## Files

| file                       | content                                                              |
| :------------------------- | :------------------------------------------------------------------- |
| `moment_model.py`          | the relations of steps 2 to 6 as exact affine forms                  |
| `exact_check.py`           | exact check of a certificate and of a pair (steps 7 and 8)           |
| `verify_cover.py`          | check of the whole file and the two global bounds (step 9)           |
| `independent_verify.py`    | second verifier of the whole file, sharing no code with the others   |
| `certificates.json.gz`     | the intervals, cells and certificate pairs                           |
| `cell_certificate.py`      | search for certificate pairs with a floating point solver            |
| `cover_interval.py`        | cover of the parameter box of one interval                           |
| `node_values.py`           | smallest `t` at a single `x`                                         |
| `prove_plan.py`            | the plan of intervals; writes `certificates.json.gz`                 |
| `known_domains.py`         | unknowns of known domains by quadrature, for the tests               |
| `test_*.py`                | tests                                                                |
| `literature-notes.md`      | what was read about earlier bounds, and what was not                 |
| `prior-work.md`            | automated prior-art search report (`tools/check_prior_art.py`)       |
