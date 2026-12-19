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
