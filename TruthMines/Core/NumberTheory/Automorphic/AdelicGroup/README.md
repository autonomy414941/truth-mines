# Adelic GL(n) as a restricted product

`RestrictedProduct.lean` proves that, for every number field `K` and every
rank `n`, evaluation at all places gives the canonical topological group
isomorphism `adelicGLRestrictedProductEquiv n K` from the existing `AdelicGL n K`
to the restricted product of `GL_n(K_v)`. At finite places the reference
group is the existing `finitePlaceIntegralSubgroup n v`; at infinite places
it is the full group. The finite projections are exactly `finitePlaceEval`,
and in rank one the coordinate map is the existing `Idele.unitsEquiv.symm`
after identifying scalar matrices with scalars.

This is the construction in [Arthur–Gelbart, *Lectures on automorphic
L-functions*, Part I §1, p. 2](https://www.claymath.org/library/cw/arthur/pdf/automorphic-L.pdf#page=2);
see also [Loeffler, *Computing with algebraic automorphic forms*, pp.
4–5](https://warwick.ac.uk/fac/sci/maths/people/staff/david_loeffler/research/heidelberglectures.pdf#page=5)
for the units topology. The theorem in the
[FLT blueprint §13.6](https://polyproof.github.io/FLT/blueprint/HeckeOperator_project.html)
concerns finite adeles and rank two; no FLT code or extra Lake dependency
is used here.

The units topology controls both a matrix and its inverse. The forward
map takes the common cofinite intersection of their entrywise integral
neighborhoods. The inverse map reassembles the value and inverse
matrices from local entries and verifies their products are identities
after every place evaluation.
