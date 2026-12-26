# Zero-free disks for a positive proportion of degree-three twists

[Statement](Statement.lean) · [Proof](Solution.lean) ·
[Logarithmic bound](Witness.lean) ·
[Manuscript](../../../papers/twist-disks/main.tex)

For all primitive Dirichlet twists of a fixed degree-three Euler product,
write $s_t=1/2+it$ and $E(Q)=1+\sum_{n\le Q}|b(n)|^2/n$ with $b$
the Dirichlet inverse of its coefficients. Under the hypotheses below,
`TruthMines.Results.TwistDisks.manyClearDisks` gives positive
$\tau,c,\eta,b_0$ such that, for every sufficiently large $Q$ and
every $|t|\le Q^\tau$, at least $\eta Q^2$ distinct twists of conductor
$q_\chi\le Q$ satisfy

$$
\Lambda_\chi(s)\ne 0,\qquad |L_\chi(s)|\ge \frac{b_0}{\sqrt{E(Q)}}
\quad\text{for all } |s-s_t|\le \frac{c}{\log Q}.
$$

`Witness.logarithmic_floor` replaces $E(Q)$ by $\log Q$ with a
different constant when the partial sums of $\sum |b(n)|^2/n^{1+u}$
are $O(1/u)$ uniformly for $0<u\le1$. The selection can depend on $t$.
Both parities enter the count together. There is no conclusion for
each separate modulus or about the location of every zero.

## Scope

Use `Family.Admissible` and `PrimeBound` from
[HybridDensity](../HybridDensity/Statement.lean) in degree three, with
all twists and with completion parameters (conductor and shifts)
constant at fixed conductor and parity. Two additional estimates enter.

* `ShiftedDivisor` bounds
  $\left|\sum_{n\le X}a(n)\sum_{d\le D,\ \ell d\mid mn-1\ne0}1\right|$
  by $O(m^{1/2-\delta} X^{1-\delta})$ uniformly in positive integers
  $m,\ell,X,D$ for some $0<\delta<1/4$.
* `RootCancellation` bounds the sum of
  $\omega_\chi\chi(m)\overline{\chi(n)}$ over primitive characters
  at a fixed $q$ of a fixed parity by $O_\nu(q^{1/2+\nu})$
  for each $\nu>0$, uniformly in $m,n$.

These are finite arithmetic sums. No moment of central values, zero
density or hypothesis on the location of zeros is assumed. The
manuscript verifies the hypotheses **on paper** for a fixed full-level
Hecke–Maass cusp form on $\mathrm{SL}_3(\mathbb Z)$, including forms
without self-duality. It uses Rankin–Selberg theory, the shifted
convolution theorem of Blomer and Li, and Deligne's estimate over prime
fields. Lean checks the implication and the logarithmic specialization.
Those external inputs and the construction of the automorphic family
remain outside the formalization.

## Argument

* [Orthogonality](Orthogonality.lean) and [Discrepancy](Discrepancy.lean)
  open the sharp sum over primitive characters. [Remove](Remove.lean)
  eliminates the coprimality condition using the local inverse.
* [Continuation](Continuation.lean) moves the right boundary past one.
  [Reflect](Reflect.lean) and [Dual](Dual.lean) handle the other
  boundary in blocks of fixed conductor and parity.
  [First](First.lean) obtains a power saving for short multipliers.
* [Mollify](Mollify.lean) gives a first moment of order $Q^2$.
  [Circle](Circle.lean) uses the two-sided mean bound from
  [TwistClusters](../TwistClusters/Control.lean) with the very same
  short inverse. [Disk](Disk.lean) bounds the aggregate contribution
  of small values at different points for different twists.
* [InverseSize](InverseSize.lean) controls the inverse on a whole
  disk by the primitive large sieve and the vector Cauchy formula.
  [Selection](Selection.lean) then removes the inverse.

## Prior work

[Blomer–Li, Theorems 2 and 3](https://arxiv.org/abs/2511.03294v1)
prove the uniform shifted convolution estimate and a smooth first
moment of central values. [Li–Li–Lin, introduction](https://arxiv.org/abs/2610.10661)
discuss the remaining positive proportion question and study a different
simultaneous nonvanishing problem. Here a mollified first moment and a
matching upper bound for the second moment give a positive proportion
for the fixed form, even on a disk around a moving center.
[Conrey–Kwan–Lin–Turnage-Butterbaugh, Corollary 1.13](https://arxiv.org/abs/2607.00282)
count zeros on the critical line in a height average.
[Wang–Wang, Theorem 1.1](https://arxiv.org/abs/2611.17891) vary the
degree-three form at prime level.
