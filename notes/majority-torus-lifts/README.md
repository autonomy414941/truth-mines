# Torus polynomials for majority: experiments on integer lifts

Backup of the scripts and working notes behind three logs on the notes card `majority-ac0-mod6`
(worker w-8, 2026-12-23). Nothing here is machine-checked in Lean and nothing here is a candidate for a
pull request. The target problem (majority outside constant-depth circuits with gates modulo six, through
the torus-polynomial route of Bhrushundi, Hosseini, Lovett and Rao) stays open.

A torus approximant of a Boolean function `f` at error `e` is a real polynomial `P` with
`dist(P(x) - f(x)/2, Z) <= e` at every Boolean point. Equivalently there are an integer function
`z = f (mod 2)` (a lift) and a real polynomial `Q` of the same degree with `|Q - z| <= 2e`.

## Notes

- `log1_lift_form.md`: reformulations, why single integer witnesses stop at the trivial bound, a
  lift-dependent bound `2 log_3(1/e)`, OR settled up to constants, routes ruled out, small optimal values.
- `log2_parity_sparsity.md`: torus degree as the logarithm of a parity sparsity, exact description of lifts,
  least-squares data, a sufficient conjecture.
- `log3_lift_size.md`: every lift is quasi-polynomially large, what that explains, constant error, further
  routes closed.
- `log4_addendum.md`: constraints on the least-squares conjecture, why the exponent `1/3` is rigid inside
  the merged construction, and a toy problem at constant error.

## Scripts (Python 3 with numpy and scipy)

- `eps_star.py`: optimal torus error over all lifts for a function on `n <= 7` bits, as a mixed-integer
  linear program (`solve(n, d, f, Y, time_limit)`; the integer shifts are boxed by `Y`, so a run in which
  the box is active gives an upper bound only). `or_star.py` runs it for OR.
- `cmp_or.py`: compares the trivial bound, the lift-dependent bound and half the best real approximation
  error for OR.
- `or_construct.py`: exact check of the modulus-amplifying polynomial and of the random-parity
  construction for OR.
- `l2lift.py`: decides whether a threshold function has a lift all of whose high Fourier coefficients are
  as small as parity allows (echelon form modulo a power of two).
- `l2min.py`: exact minimum of the high Fourier weight over lifts of a threshold function (`k d1,d2,... [time]`);
  squares are modelled by tangent cuts, so the reported optimum is exact when the gap is zero.
  `show_lift.py` prints the structure of an optimal lift.
- `lift_norm_check.py`: brute-force checks of the identities behind the lift-size lemma.
- `exact_const_error.py`: the middle layer at constant error from a few small primes.
