# Statement

`N` is a squarefree positive integer. Maass forms have weight 0 and trivial character.

**Classes.** For a prime `p | N` let `W_p` be the Atkin-Lehner involution of
`Gamma_0(N)`. A *class* of level `N` is a choice of signs `eps_p`, `p | N`, and of a
parity `delta` in `{0, 1}`; a Maass form `f` on `Gamma_0(N)` is in the class when
`f o W_p = eps_p f` for all `p | N` and `f(-conj z) = (-1)^delta f(z)`. A level with
`omega` primes has `2^(omega+1)` classes. A Maass cusp form is *exceptional* when its
Laplace eigenvalue is less than 1/4.

**Selberg's eigenvalue conjecture for `Gamma_0(N)`:** the Laplacian on
`Gamma_0(N) \ H` has no eigenvalue in the open interval `(0, 1/4)`.

**Theorem 1 (trace formula for the newforms of a class).** For every squarefree `N`,
every class `(eps, delta)` of level `N` and every test function pair `(g, h)` of trace
class, the sum of `h(r_f)` over the newforms `f` of level `N` in the class is given by
the explicit formula of Theorem 3.7 of `proof.md`. Its terms are class numbers and
regulators of binary quadratic forms of the discriminants `Q^2 s^2 ± 4Q`, `Q | N`,
weighted by local factors at the primes of `N`, and elementary integrals of `g`. The
leading term is `prod_{p | N} (p - 1) / (24 * 2^omega(N))` times
`int h(r) r tanh(pi r) dr`.

**Theorem 2.** No class of any level `N` that divides `2310 = 2 * 3 * 5 * 7 * 11` or
`8610 = 2 * 3 * 5 * 7 * 41` contains an exceptional newform (48 levels, 810 classes).
Consequently Selberg's eigenvalue conjecture holds for `Gamma_0(2310)`, for
`Gamma_0(8610)` and for `Gamma_0(N)` for every divisor `N` of one of them.

**Theorem 3.** For a squarefree `N` put
`kappa(N) = prod over the odd primes p | N of (p - 1)/2`. No class of any squarefree
level `N != 1599` with `kappa(N) <= 120` contains an exceptional newform (543 levels).
Consequently Selberg's eigenvalue conjecture holds for `Gamma_0(N)` for every squarefree
`N` with `kappa(N) <= 120` that is not divisible by 1599. These are 542 levels, and every
divisor of such a level is again such a level. Of these levels, 190 are larger than 880;
the largest is 8610.

Level `1599 = 3 * 13 * 41` is not covered: no certificate was found for it. So
`Gamma_0(1599)` and `Gamma_0(3198)` are not covered either.

Theorems 2 and 3 are computer-assisted. Theorem 2 is recomputed in full by
`verify_gamma0_2310.py` and `verify_gamma0_8610.py`. Theorem 3 rests on the table
`family_certificates.tsv`, the record of a run of `run_family_certificates.py`. The table
has 191 rows of levels above 880: the 190 levels of Theorem 3 and level 3198. The
verification scripts certify 35 of these levels again: `verify_family_table.py` checks
the table and recomputes 31 rows, and `verify_gamma0_8610.py` certifies four more levels.
The other 156 levels above 880 are not certified again by the verification scripts. Of
the 352 levels up to 880, 40 are certified again (the divisors of 2310 and 8610); these
352 levels are also in the range of the earlier verification for `Gamma_1(N)`, `N <= 880`,
that `README.md` cites. In all, the scripts certify 75 of the 543 levels again.
`README.md` says what this means for the single groups.
