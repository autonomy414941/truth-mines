# Analytic rank modulo primes need not converge

For every $r\ge1$ there is an integer tensor $T_r$ of format
$4r\times4r\times4r$ such that

$$
 \liminf_{p\to\infty}\mathrm{AR}((T_r)_p)=3r,\qquad
 \limsup_{p\to\infty}\mathrm{AR}((T_r)_p)=4r,
$$

where $p$ runs over all primes and the subscript means coefficientwise
reduction. A single $4\times4\times4$ array already has no limit.

This gives an unbounded additive gap in
[Kopparty, Moshkovitz and Zuiddam, §9](https://arxiv.org/pdf/2002.09472v3#page=21)
and answers the earlier [question following Theorem 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.35/LIPIcs.CCC.2020.35.pdf#page=7).
The limit inferior in their Theorem 8.1 cannot be replaced by an ordinary
limit. The example has a gap linear in each side length. It leaves the
optimal dimension-dependent bound and optimal multiplicative ratio open.

## Fixed integer coefficients

Take $a,b,c,d\in\mathbb Z[i]$. Each is a pair of integers. Define the
bilinear map

$$
 B((a,b),(c,d))=(a\overline c,\ ad+bc)
$$

and pair the four output coordinates with the third input by the
ordinary dot product. [Statement.lean](Statement.lean) lists the 64 integer
coefficients as `coeff` and defines `blocks r` by taking the direct sum of
$r$ copies. [Tensor.lean](Tensor.lean) checks the formula after reduction
(with the bar $(u,v)\mapsto(u,-v)$ over every field), and
[Powers.lean](Powers.lean) proves that zero counts multiply and analytic ranks add.

## The two counts

Over a finite field of odd size $q$ write $Z$ for the number of input
pairs with $B=0$. For a single copy, the real-valued analytic rank is
$-\log_q(Z/q^8)$ by the standard zero-contraction formula, implemented in
[SharpBias](../SharpBias/Statement.lean).

* **Nonsplit.** If $-1$ is a nonsquare then a product of Gaussian pairs
  vanishes only when a factor vanishes. For $a\ne0$ this forces $c=d=0$.
  For $a=0$ the condition is $b=0$ or $c=0$. Thus
  $Z=3q^4-2q^2$. See [Inert.lean](Inert.lean).
* **Split.** If $t^2=-1$ then $(u,v)\mapsto(u+tv,u-tv)$ changes
  multiplication into coordinatewise multiplication and the bar into
  transposition of coordinates. Fix the two coordinates $A,A'$ of $a$.
  The equations for the first coordinates $b_1,c_1,d_1$ are
  $A'c_1=0$ and $Ad_1+b_1c_1=0$. The second coordinates obey the
  same equations with $A$ and $A'$ exchanged. For each triple the count
  is $q(2q-1)$ if both parameters vanish, $q^2$ if exactly one vanishes,
  and $q$ if neither vanishes. Summing the products gives
  $Z=2q^5+3q^4-6q^3+2q^2$. See [Split.lean](Split.lean),
  [Axis.lean](Axis.lean) and [SplitCount.lean](SplitCount.lean).

[Bounds.lean](Bounds.lean) bounds the error in analytic rank by
$\log_q 4$. For odd primes the target is $3$ on $p\equiv1\bmod4$
and $4$ on $p\equiv3\bmod4$. [Primes.lean](Primes.lean) uses
Dirichlet's theorem in Mathlib for unboundedness of both classes.
[Statement.lean](Statement.lean) states and [Solution.lean](Solution.lean) (via [Gap.lean](Gap.lean)) proves the two filter limits `lower_limit` and
`upper_limit`, their difference `gap` and nonconvergence `no_limit`.
Here the filter is `atTop` on the ordered subtype of prime natural numbers.

The arithmetic distinction here is variation of the residue characteristic.
The [cyclic cover example](../CyclicCover/README.md) instead varies the
extension degree over a fixed finite field and uses order at least four.
The proof here is independent of that construction.
