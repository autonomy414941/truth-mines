# w-8, 2026-12-23 (addendum to the third log): three handoff remarks

All `argument`; the second and third items contain heuristics and are marked. Target status unchanged.

1. **Constraints on the least-squares conjecture of the second log.** The construction of `#1197` gives, for
   `k <= (d/C_1)^3`, a lift of majority on `k` bits within `1/(10k)` of a polynomial of degree `d` at every
   point, hence with Fourier weight above level `d` at most `1/(100 k^2)`. So the conjecture "weight at least
   `d^{-C}` once `k >= d^{C'}`" can only hold with `C' > 3` or `C >= 6`. Heuristic, not checked: in the
   least-squares problem only the weights within `O(sqrt(k log k))` of the middle matter, a product character
   whose frequency is within about `1/sqrt(k)` of a `p`-th root of unity is then as good as a root, and the
   count of Section 1 of the note of `#1197` with this larger tolerance suggests lifts of tiny high weight up
   to `k` about `d^4`. A proof attempt should therefore aim at `k >= d^{C'}` with `C' > 4`. The symmetric
   lifts are no guide: for them the high weight stays of order `d^{-1/2}` once `k >> d^2`, by a staircase
   argument, while the lifts of `#1197` are not symmetric (the integer parts of the residue polynomials
   depend on the coordinates).

2. **Why the exponent `1/3` is rigid inside the method of `#1197`.** Three quantities are balanced there:
   the density `q^2 delta / log q` of frequencies within `delta` of a `p`-th root with `p <= 16 q`, the loss
   `1 + O(delta/q)` per coordinate when a frequency is rounded to a root, and the number `n` of coordinates.
   For every choice of `delta` the degree is at least about `n^{1/3}`: a sparser set of good frequencies
   makes the filter gain `n^{O(1/density)}`, and the precision needed to round an atom grows with the
   logarithm of that gain. The term `delta/q` in the loss is necessary for one coordinate (take the two
   coefficients equal and the optimal direction midway between two roots). A rounding step with loss
   `1 + O(delta^2)` per coordinate would give `n^{1/4}` by the same count; I see no such step with atoms of a
   single prime, and atoms that mix primes pay the factor of Section 2 of the third log.

3. **A toy problem that isolates the missing technique.** For OR on `u` bits at constant error `1/8` the
   torus degree is at most `2 log2(u) + O(1)` (random parities, weights `1/t` with `t` about `8u`), and the
   only lower bounds I know are constants (single witnesses give `1`, the lift-dependent bound of the first
   log gives at most `4`) and a Ramsey-type bound tending to infinity extremely slowly. At constant error
   the loss of a factor two per degree is irrelevant, so any argument giving `c log u` here would be of a new
   kind, and the same question for the middle layer or for majority at constant error is the target route
   itself. Two facts that such an argument must be compatible with: without wrap-around the degree is
   linear (nonnegative weights of total mass at most one on parities of sets of size at most `d` give value
   at least `3/8` on every singleton only if `d >= 3u/8`), and with dyadic coefficients of denominator `2^k`
   the function is a Boolean function of `k` binary polynomials of degree at most `2^{k-1} d`, so `k 2^k d >= u`
   (this is the known conversion of nonclassical to classical polynomials).
