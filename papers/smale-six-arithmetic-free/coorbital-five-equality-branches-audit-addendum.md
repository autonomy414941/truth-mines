# Equality-branch audit for the five-site pole reduction

The conclusions here use the existing exact algebra certificates;
this is an author audit of their inputs and implication, not an
independent proof of every coefficient in the regular-triplet chart.

First, the division by 1-x^2 in the mixed real-axis test is not
needed at x=1. Both L and A_- then vanish, and so does the bare
second coefficient C. On a mixed pole, D'=0 forces an equal
regular triplet by the unit-circle argument. Outside that case
D' is nonzero. A degenerate stationary order is already impossible
by the fractional-order critical-value argument; for a simple
stationary order the remaining coefficient is -D'^2/(2H), which
cannot vanish. In a common phase, D=0 and D'=0 imply that the
t_i^3 agree, by differentiation along the weighted reciprocal
line and along the homogeneity direction. The three distinct
roots then have equal positive weights by their first moment.
Thus the equal-opposite-pair case requires only the independently
specified equal-triplet result, not a limiting sign test at x=1.

For a two-equal triplet write w=(1,v,-(1+v)/u), u>0.
For an oriented edge i,j the weighted Wronskian is
`B_i B_j (w_i' w_j - w_i w_j')`; the three values in
edge order 12,13,23 are -1,+1,-1. Differentiating the signed
edge i sqrt(w_i w_j)/(w_i-w_j) including its mass product
therefore gives (e_i')^2=-X_i/4 exactly as used by the
critical-value square certificate. For nonreal q=(1+v)^2/v,
v is not real, so the logarithmic denominators have no zero
other than those already excluded by noncollision and nonzero
reciprocals. The signed derivatives sum to zero; squaring the
relation e_i'+e_j'=-e_k' gives the cross term of the squared
energy without assuming any relation between their square-root
signs. Invariance under v->1/v is just weighted relabelling
and common rescaling; the resulting squared energy is single
valued at a stationary q, as also checked symbolically.

In the resultant, the specialization at a fixed u with
a nonreal q and real candidate E has two distinct common
roots q and its conjugate. Evaluating at these roots gives
two independent functionals annihilating the image of the
Sylvester map: their independence follows already on the
constant and linear polynomials. This implies determinant
vanishing to at least second order in E, by expanding the
determinant after fixed row changes making two rows vanish
at that E. It stays valid when leading coefficients drop.
The removed content must not vanish at positive u, and
the coded degree-11 certificate counts all roots with
multiplicity on each candidate parameter interval. A repeated
root cannot lie in a single-root disk. The remaining double
disks are strictly negative, hence exclude a real signed
potential (its square is nonnegative). The u=1 factor needs
the equal-triplet proof; it is not eliminated by these disks.

For the all-equal regular triplet the cubic discriminant
calculation allows either triplet orientation. Changing the
relative long-edge sign maps b,d of the cubic to their
negative conjugates, leaving a,c real, i.e. maps the cubic to
minus its conjugate after reversing the variable. The
discriminants are conjugate, so no sign family is lost by
testing only the positive relative sign. The equal-pair
endpoint x=1 is handled separately from the open-interval
resultant: c=0 and b^3/d is positive while a^2>0, so its
discriminant cannot vanish. The derivation of the regular
cubic from the physical pole, and the conjugation-equivariant
case used to reach the nonreal two-equal chart, remain
separate checks for an independent reviewer.
