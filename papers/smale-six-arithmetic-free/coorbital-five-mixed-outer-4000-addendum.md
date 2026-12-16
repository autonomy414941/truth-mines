# A stronger outer cutoff for the mixed-phase quotient

The [cubic quotient](coorbital-five-mixed-cubic-quotient-addendum.md)
left the effective upper cutoff `|d|<10^5`. The argument below
improves it to **`|d|<4000`** uniformly over the complex plane for
the remaining distinct-site mixed-phase candidates. Together with
the [small square](coorbital-five-mixed-small-square-addendum.md),
this leaves a compact intermediate region; it does not remove the
one-primary obstruction or prove six-body finiteness.

Set `e=1/d` and `l=e k`. For `|e|<=1/4000` three disjoint
Rouché disks of radii .001, .004 and .003 about 0, -2/9 and -1/7
cover the roots of `e^5 F(1/e,l/e)`. The root in the zero disk
comes from the branch `k=e a`: the polynomial
`e^3 F(1/e,e a)` has a root in the radius-.01 disk about 1/2,
and its associated `l=e^2 a` belongs to the zero disk. Its triplet
cubic is `t^3-t^2+a t-e a^2`. On `|t|=.001` the linear term
dominates the other terms. Since the roots sum to one, their
minimum squared modulus divided by their maximum is below
`9(.001)^2 < 10^-5`, already ruled out.

For the two other branches, use the **same** projective
normalization for all three roots, `tau=e t`. The exact
reconstruction is
`G(tau)=tau^3-e tau^2+l tau-l^2`. In a disk about a fixed
numeric seed `tau0`, expand its constant term using the common
error `u=l-l0`:
`G(tau0)=tau0^3+l0 tau0-l0^2+(tau0-2 l0)u-u^2-e tau0^2`.
This correlation matters near the closer pair of roots in the
`l0=-1/7` branch. The two other terms needed for linear-term
domination are `G'(tau0)=3 tau0^2+l0+u-2e tau0` and the
quadratic coefficient `3 tau0-e`. Radius-.022 disks are
pairwise disjoint and each contains one root. Every enclosing
rectangle has `Re(tau^2)>0`; consequently `Re(1/tau^2)>0` for
all three. The common factor `e^2` between the original
reciprocals and these normalized reciprocals has no effect on
the impossibility of a positive-weight zero moment.

The [outward certificate](verify-coorbital-mixed-outer-4000.js)
replays with Node.js. The seeds are used only as disk centres,
not as certified values. This is an author check, not an
independent review or Lean verification. The next target is the
remaining compact intermediate complex domain.
