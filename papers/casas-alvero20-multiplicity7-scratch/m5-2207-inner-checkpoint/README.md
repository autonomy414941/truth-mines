# Mask 2207: inner chart (author working checkpoint)

Write a,b,c,d,e for H7 through H11, u for H14, r for H18.
At the exterior scale the normalized H1 linear constraint is
10e+5r+4u=0. If all five low witnesses are strict interior, the
remaining two are as well: otherwise they must both be exterior with
ratio 13, whose seventh power is 10 rather than 1, whereas all
nonzero exterior roots of K X^12+15 X^5 have the same seventh power.

At the minimum inner scale sigma, the quintic uses the same weighted
Hasse relations and the complete nine-profile atlas as mask 799 (the
upper witnesses do not enter its leading coefficients). The two
profiles with a=0 and simple zero cannot satisfy the exact difference
quotient at the noncenter H7 witness. Sigma>1 fails by the constant
term of H1. At sigma=1 the linear coefficient can balance that
constant; the separate replay considers all 334 layouts after
factoring the inner quintic over its required residue extensions,
including the repeated-label partitions, and rejects all. For
sigma<1 the relation 10e+5r+4u=0 applies in the inner residue.
For all six simple profiles it forces actual u=r=e (including
the exact center when e=0). The quadratic H1 initial form under
that alias, 2(d-e)^2 up to overall sign, forces sigma=1/2, and six
full-rank first-digit checks exclude it.

The remaining repeated profile has (a,b,c,d,e)=(1,14,0,14,14).
The two possible r residues are 10 and 14, with u=0 and 14 respectively.
Normalize the exact noncenter a to 1. For each alias partition,
the anchor-fixed normalized equation Jacobian has full column rank.
The first forcing variables are S=s, T=s^7/19, U=19/s, of valuations
sigma, 7sigma-1, and 1-sigma. Cokernel projections (independent
of higher digits by the full-rank normal graph) exclude all slopes
except sigma=1/6, including sigma=1/2. Then T=K S and four first-order
plans remain. Modulo S^2 the same full-rank system fixes their first
digits and determines K modulo S. At S^2, augmenting the equations
by the next K coefficient gives an inconsistency 9 in all four
plans. This argument does not assume an unramified coefficient field.

Independently, when a is the only exterior low witness, K=9 and
Q=9 X^12+15 X^5+14. The affine relation makes u,r both the exact
center by a univariate gcd. The resulting single-variable lift is
full rank and excludes at its third digit.

This is not a complete mask-2207 exclusion and has no independent audit.

### Anchor exterior with exactly one additional exterior low witness
The four univariate projections have no common root with K=0 or q0=0.
The residue gcd for u=7e+13r produces 26 atlas layouts (with the
conjugate duplicate reported explicitly), yielding 27 partition
checks. Regular layouts reject at digits 1–3. The rank-deficient
c-only layout is rejected by an independent quadratic column and
inconsistent forcing. The b-only layouts force a half digit; both
square roots in each field, explicitly adjoining a quartic field
where necessary, have local two-column full rank once the half digit
is fixed. All four half-digit continuations reject at digit 6 in
the square-root uniformizer. In the triangular lift the transverse
correction is of order m and the null correction is of order m-1,
so the nonzero quadratic derivative excludes hidden fractional
corrections between successive steps.
