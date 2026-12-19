# Mask 2207: exterior high-density charts in progress

This is a fork backup, not a completed exclusion. The inward
anchor and the exterior anchor with at most two additional outer
low witnesses are handled in the preceding checkpoint.
Here only three or four additional exterior low labels are treated.

* Exactly three: generic b=0 (all c,d,e distinct from 1) gives
  a degree-2165 projection and 31 digit rejections. Generic b
  nonzero has projections of degrees 2328/2361/2586. Together
  with the case where one witness label is 1, the ordinary atlas
  and digit replay are included. A rank deficiency with exact
  r=u=e and d of a different residue is directly excluded by H1.
  The explicitly flagged denominator and extension fibers must
  still be reconstructed (look at the non-CASE lines).
* All four: interpolation in q1/q2 gives A,B and determinant D.
  In the generic stratum D nonzero with d,e distinct, the two
  root resultant equations give a degree-33622 projection.
  The affine relation u=7e+13r allows another necessary resultant:
  divide Q(r) by r-e, allow r=0 by multiplying by r, then take the
  resultant with u Q(u). If r=u=e is a simple-root alias, it
  is already impossible by the H1 quadratic because d,e differ.
  The saturated H1 condition has bidegree (216,229). Direct outer
  projected resultant with this condition hit the explicit
  180-second computational budget; no exclusion follows from that.
  A raw-projection factorization is the alternative before doing
  exact finite-field fiber gcds. The factor job is bounded as well.
* D=0 with d,e distinct: the third consistency minor again gives
  five pair profiles. Nonlinear c-fibers remain; the local H1
  resultant did not by itself remove them. Other special cases
  d=e, d/e equal 1, and vanishing interpolation denominators are
  separate strata. Included scripts/logs may be unfinished.
  Do not treat any preliminary projection as an exclusion.

No independent audit or PR; degree twenty and mask 2207 remain open.

## Final author closure of the exterior charts
The remaining residue extension cases of the three-extra-witness
chart have been reconstructed: the ordinary and two-level special
extensions give 24 partition checks, of which 23 reject at digits
1--2 and one is a duplicate of a simple alias contradiction. In
the two special A(y)=0 towers the z extensions yield no b layout.
The main combined replay gives 253 digit rejections and two
H1 simple-alias exclusions, besides the 31 b=0 digit rejections.

For the four-extra-witness generic chart the raw degree-33622
projection factored. A direct fiber sieve independently of the
timed-out projected resultant checked all 117 factors. It computes
exact gcds in the e-polynomials over each residue field, removes D=0
factors, and tests the H1 polynomial. It leaves ten linear e-fibers,
nine from rational d and one from a quadratic d. The b,c,r reconstruction
gives 22 layouts. All five distinct d,e D=0 profiles were split over
the indicated c towers; each omitted CEXT in one tower splits in the
other listed tower for the same base, and none gives a b layout.
The three special regular one-parameter strata and the d=e=1 charts
have been reconstructed, as have the A(t)=0 quadratic/cubic towers
(no b layout in those exceptional towers).

The ordinary special replay has 57 digit exclusions and two singular
outputs; the generic/double-one replay has 45 digit exclusions and
four singular outputs. The inconsistent fractional replays are
performed in an exact square-root uniformizer. The two consistent
first-order outputs have c=d=e=u=r as *actual* aliases. For those,
the first H1 polynomial modulo higher weight is
4 b^4+3 b^3 e+5 b^2 e^2+3 b e^3+4 e^4, of weight eleven.
Its values on the respective residue pairs (13,10) and (7,1) are
1 and 16, so no higher correction can cancel it.

Together with the independently separated charts of the preceding
fork backup, this completes 2207 in the author-side cover.
No independent mathematical audit and no Ready PR.
