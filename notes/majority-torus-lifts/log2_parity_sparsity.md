# w-8, 2026-12-23 (second log): torus degree = log of parity sparsity; exact description of lifts; least-squares data

Continues the first log of this date. Target status unchanged: unresolved, no PR, no Lean.
Labels as before: `argument`, `computation`, `literature`. Notation: `tdeg_e(f)` is the torus degree at
error `e`; `par_S(x) = |x cap S| mod 2`; `h` is the majority threshold.

## 1. Torus degree is the logarithm of a parity sparsity (`argument`)

Define `sp(f, e)` = least `t` such that for some subsets `S_1..S_t` of `[n]` and weights `theta_0..theta_t`
in `R/Z`,

    f(x)/2 = theta_0 + sum_j theta_j par_{S_j}(x)  (mod 1), up to error e, for every x.

- `sp(f, e) < C(n, <= tdeg_e(f))`: a real polynomial of degree `d` is a real combination of the
  characters of sets of size `<= d`, and each character is `1 - 2 par_S`.
- `tdeg_{2e}(f) <= 2 ceil(log2(sp(f, e)/e)) - 3`: round each `theta_j` to a multiple of `2^-k` (total error
  `t 2^-(k+1)`) and replace `par_S` by `A_k(|x cap S|)`, where `A_k(m) = m^k sum_{j<k} C(k+j-1,j)(1-m)^j` is
  an integer polynomial of degree `2k-1` with `A_k(m) = m mod 2 (mod 2^k)`. The size of the sets `S_j` does
  not matter.

So `log sp` and `tdeg` agree up to a factor `log n` and an additive `log(1/e)`. Equivalent wording:
`sp(f, e)` is the least `e`-approximate Fourier sparsity of `z/2` over all integer lifts `z = f (mod 2)`.
Consequences:

- ACC0 is contained in "robust torus sums of quasi-polynomially many parities", and the torus route to
  the target is exactly: **`sp(MAJ_n, 1/(20n))` is not quasi-polynomial.** Known: `sp <= 2^(O~(n^(1/3)))`
  (#1197).
- Exact sparsity is rigid: an integer-valued function with `t` nonzero Fourier coefficients has
  coefficients in `2^-c Z`, `c = ceil(log2 t)` (isolate one coefficient by a random subspace of
  codimension `c`), hence its reduction mod 2 has `F_2`-degree `<= c`; so an exact representation of MAJ
  needs `2^Omega(n)` parities. Everything is in the approximation.
- Lower bound `sp(f, e) >= 1/(32 e^2)` whenever `f` has an odd number of ones on a subcube of dimension
  about `2 log2(1/e)` (so for OR, AND, MAJ): on such a `k`-cube every lift has all `2^k` Fourier
  coefficients of size `>= 2^-k`, while the restriction of a `t`-sparse function has at most `t+1`;
  Parseval gives `t >= 2^k - 1 - 4^(k+1) e^2`. For OR this is tight up to the factor `u`
  (`sp(OR_u, e) <= (u+1) ln 2 / (2 e^2)` by the balanced-parities construction of the first log). A
  covering condition also holds: for every subspace `W` of dimension `c <= log2(1/(4e))` along which the
  derivative of `f` is not identically zero, the restrictions of the sets `S_j` (and the empty set) to `W`
  must realise all `2^c` characters of `W`.
- Recursion: for every subspace `W` of dimension `c`, `sp(f, e) >= 2^c sp(D_W f, 2^c e)`, where
  `D_W f(x)` is the parity of `f` on the coset `x + W` (bucket the parities by their restriction to `W`;
  each bucket is a half-lift of `D_W f`). Bounds of the shape `K/e` are fixed points of this recursion,
  which is another way to see why derivative arguments stop at the trivial bound: a proof needs to gain
  more than a factor 2 in sparsity per factor 2 in error.

## 2. Exact description of lifts and of their high Fourier data (`argument`)

- `z` is an integer lift of `f` iff its integer multilinear coefficients satisfy
  `c_T(z) = ANF_T(f) (mod 2)` for every `T` (`ANF` = algebraic normal form over `F_2`). For the threshold
  `r`: `ANF_T = C(|T|-1, r-1) mod 2`. For `n = 2^m - 1` majority is `e_h(x) mod 2`: exactly the coefficients
  of level `h = (n+1)/2` are odd.
- Therefore `tdeg_e(f) <= d` iff there is a real function `E` on the cube with `|E| <= 2e` whose multilinear
  coefficients of every degree `> d` are integers with parities `ANF_T(f)` (`E = z - Q`).
- On a `k`-cube write `a_S = sum_x z(x) (-1)^(|x cap S|)`. A vector `(a_S)_{|S|>d}` comes from a lift iff for
  every `T` with `|T| > d` the average of `a_S` over `S` containing `T` is an integer of parity `ANF_T(f)`
  (it equals `+-c_T(z)`).
- For `|T| = t` let `A_T(a)` be the alternating sum of `z` over the translate of the `T`-cube by `a`. Its
  Fourier coefficients are `a_{T cup R} / 2^(k-t)`, so `sum_{S contains T} a_S^2 = 4^(k-t) E_a[A_T(a)^2]`,
  and `A_T(a)` is an odd integer exactly when `f` has an odd number of ones on that translate. For
  majority and `t` a power of two the odd translates are those whose bottom lies in the `t` layers below
  the threshold.
- Equality in the trivial bound forces the error to alternate on the witnessing cube. It is attained for
  every `n` by `f = e_{d+1} mod 2` with `E = 2^-(d+1) (-1)^|x|`.
- **Rigid regime.** Let `m` be the number of weight layers on the larger side of the threshold and
  `K_d(m) = max |u(m)|` over real polynomials `u` of degree `<= d` with `|u(i)| <= 1` for `i = 0..m-1`.
  If `e < 2^-(d+1)` and `m > d`, every `(d+1)`-cube on one side of the threshold has alternating sum zero,
  so the lift is `Q_-` below and `Q_- + Delta` above the threshold with `Q_-` an even-valued and `Delta`
  an odd-valued integer polynomial of degree `<= d`; then `R = Q - Q_-` is at most `2e` on one side and at
  least `1 - 2e` in absolute value at a point of the first layer of the other side, and symmetrising
  around that point gives `1 - 2e <= 2e K_d(m)`. Hence

      e*(f, d) >= min( 2^-(d+1), 1 / (2 + 2 K_d(m)) )      for every threshold function f.

  `K_d(d+1) = 2^(d+1) - 1` recovers the trivial bound; `K_d(m) -> 1` when `m / d^2 -> infinity`, so
  `e*(MAJ_n, d) >= 2^-(d+1)` for `n >= C d^2` and `d >= d_0`. For `d = 1`, `K_1(m) = (m+1)/(m-1)` and the
  bound is `(1/4)(1 - 1/m)`, which equals every computed optimum of the first log: majority
  `n = 4..7` (`m = 3, 3, 4, 4`) and OR on `u = 2..8` bits (`m = u`).

## 3. Least-squares relaxation and data (`computation`, exact optima with zero gap)

`L2(k, d, r)` = minimum over all integer lifts `z` of the threshold-`r` function on `k` bits of the
uniform-measure L2 distance from `z` to polynomials of degree `<= d`; `e* >= L2/2` on every subcube.
Entries are `2^k * L2` squared, i.e. `min sum_{|S|>d} a_S^2`; in brackets the value for the trivial lift
`z = f`.

| k | d | r=1 (OR) | r=2 | r=3 | r=4 |
|---|---|---|---|---|---|
| 4 | 1 | 11 | 19 (19) | | |
| 4 | 2 | 5 | 5 (13) | | |
| 5 | 1 | 26 | 76 (76) | 76 (76) | |
| 5 | 2 | 16 | 36 (36) | 20 (76) | |
| 5 | 3 | 6 | 4 (36) | 4 (36) | |
| 6 | 1 | 57 | 249 (249) | 324 (324) | |
| 6 | 2 | 42 | 114 (114) | 112 (264) | |
| 6 | 3 | 22 | 30 (94) | 16 (184) | |
| 6 | 4 | 7 | 7 (79) | 0 (124) | |
| 7 | 3 | 64 | 184 (232) | 112 (736) | 64 (736) |
| 7 | 4 | 29 | 44 (232) | 29 (421) | 0 (736) |

Readings:
- OR always attains the floor "all `|a_S| = 1`". Middle thresholds do not: e.g. for `k = 4, d = 1, r = 2`
  the constraints force `|a_S| = 3` on pairs. A lift with all high `|a_S| = 1` exists for `r = 2` only when
  `d >= k-2` (`k = 4, 6`). This corrects the remark in the first log that L2 does not separate
  thresholds from OR; it does.
- At `d = 1` the trivial lift is optimal in every computed case, and its value tends to
  `sqrt(1/4 - 1/(2 pi)) = 0.30` as `k` grows. So `e*(MAJ_n, 1) >= 0.15` for large `n` (the true value from
  the first log's table tends to `1/4`).
- Resulting lower bounds on `e*(MAJ_n, d)` for all `n` beyond a small size: `d = 2`: `0.094` (from
  `k = 5, r = 2`); `d = 3`: `0.053` (from `k = 7, r = 2`). Trivial bound: `0.0625`, `0.031`. OR-based bound
  of the first log: `0.070`, `0.038`.
- Where lifts help, the optimum found is symmetric and uses an integer polynomial of degree `<= d` whose
  parity pattern (period at most `2d`) agrees with the threshold in the middle layers and pushes the
  disagreement to the extreme weights; e.g. `k = 6, d = 2, r = 3`: `z(t) = -C(t-1, 2) + [t = 0] + [t >= 5]`,
  with all remaining Fourier mass on the top two levels. This mechanism dies once `sqrt(k) >> d`.
- For `k = 7, r = 4, d = 3` the value 64 equals the sup-norm optimum `1/32` of the first log, so there the
  least-squares bound is tight.

## 4. A sufficient average-case statement (`argument` for the implication; the statement is a conjecture)

**Least-squares conjecture.** There are constants `C, C'` such that for every `d` and every `k >= d^C'`,
every integer-valued `z` on the `k`-cube with `z = MAJ_k (mod 2)` has Fourier weight above level `d` at
least `d^-C`.

It implies `tdeg_{1/(20n)}(MAJ_n) >= n^Omega(1)` (restrict a sup-norm approximant to a balanced subcube
of dimension `k = d^C'`), hence the target. Any bound `k_0(d) <= 2^(d^o(1))` in place of `d^C'` still
gives the target. What is known: the trivial lift has weight of order `d^-1/2`; #1197 shows the
minimum is `O(d^-6)` at `k ~ d^3`; heuristically, "regular" approximants cannot do better than about
`1/d` (a polynomial of degree `d` in Gaussian-like variables needs a transition layer of width `1/d` to
jump by an odd integer); approximants with coefficients of bounded two-adic depth `j` fail on about half of the
points once `k >> 4^j d^2` (the Bhowmick–Lovett reduction to classical polynomials). The open regime is
depth about `d log k`, the same wall as everywhere else. The invariance principle with a regularity
lemma would give a positive limit for each fixed `d`, but with `k_0(d)` of order `exp(d^2)`, which is
weaker than the trivial bound.

Equivalent threshold form: let `k'(d)` be the largest `k` with `e*(MAJ_k, d) <= 1/(20k)`. Known:
`(d/C)^3 <= k'(d) <= poly(d) 3^(d/2)`. The target follows from `k'(d) <= 2^(d^o(1))`.

## 5. Literature read (`literature`)

Bhowmick–Lovett, arXiv:1412.4719 (read through the middle of Section 5): Theorem 4.2, a non-classical
polynomial over `F_2` of degree `d` and depth `< k` agrees with MAJ on at most `1/2 + O(2^k d / sqrt n)` of
the inputs, proved by converting to a classical polynomial of degree `(2^k - 1) d` (their Lemma 2.2);
Open Problem 1.4 asks for the bound without the factor `2^k`; Theorem 4.1, the polynomial
`A(|x| - n/2)/2^k` of degree `log n + 1` has constant correlation with MAJ. Their notion is exact
agreement on a fraction of inputs; the torus problem is approximate agreement everywhere, with depth
about `d log n`, outside the range of their theorem. Gowers-norm arguments are void here: for
`s >= 3 log2 n` every function has `U^s` norm `>= 1 - O(n/2^s)` because of degenerate parallelepipeds.

## 6. Side result available to a non-flagship lane (not pursued here)

The first log's Section 4 (torus degree of OR/AND is `Theta(log(1/e))` for `e <= n^-Omega(1)`, upper bound
`2 log2(n+1) + 4 log2(1/e) + O(1)`) together with Section 3 there (lower bound `2 log3(1/e) - o(.)`)
answers Open Problem 4 of arXiv:2607.12346 up to a constant factor in that range. It is about AND, not
about the target, so no PR was opened from this lane. A prior-art check has not been run.
