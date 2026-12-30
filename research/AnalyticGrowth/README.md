# Directional growth and short null segments in stationary vacuum

Consider a smooth stationary vacuum metric in five dimensions
on a neighborhood of a compact spatial core, with a stationary
product and temporal time coordinate. Assume local analyticity in
suitable charts near the spatial boundary. Denote the closed set
of points without such analytic charts by $\mathcal F$.
Use spatial covectors, identified with spacetime covectors
annihilating the stationary field. The null Hamiltonian flow below
is that of $g^{-1}(p,p)/2$ on this quotient, with momentum
transported at the affine scale.

**Result.** If $\mathcal F$ is nonempty there is a single compact
set $C$ of covectors, nonzero only over $\mathcal F$ and containing
at least one nonzero member, with the following properties.

1. Its fibers are symmetric convex hulls of null covectors. For
   **every** smooth strongly convex symmetric norm each global
   maximizing point on $C$ is null and a two-sided open segment
   of its Hamilton trajectory is in $C$. Thus the norm has a
   genuine local maximum along the ray. This also holds for
   the maximum of any compact continuous family of such norms,
   with **each** active derivative zero.
2. Along an interval of strongly convex pullbacks the entire
   maximizing set transforms by inverse flow, with the same
   maximum. If every local maximum on the tested rays has a
   one-sided interval of constancy in one fixed time direction,
   a whole trapped ray follows. This gives an analyticity
   criterion that can use higher derivatives or the local behavior
   itself, including at ties.
3. If no full projected zero-energy null ray stays over
   $\mathcal F$, then at a point strictly inside the ergoregion
   there are at least two directions in a fiber with uniform
   angular separation and a fixed positive fraction of the
   largest energy of the profile. The constants can be taken
   from any one smooth homogeneous escape function. At every
   maximizing point for that function on the null part of $C$,
   either the fiber has rank at least three or a quantified
   angular variation condition fails. In particular a profile
   of rank at most one everywhere propagates without a convexity
   time restriction.

The proof consists of [Profile](Profile.md), which extracts $C$
from simultaneously normalized factorial growth of all the
derivative norms, [Contact](Contact.md), which uses the full
quasilinear vacuum system at a unique maximum, [Propagation](Propagation.md),
which gives the two-sided statement, and [Spread](Spread.md)
for the conclusions on multiple directions. [Checks](Checks.md)
includes the exact tests, prior comparisons and a flat vacuum
example in which a long pullback cannot agree with **any**
symmetric norm even just on null directions.

For the rigidity application take the end and generator hypotheses
of [stationary jets](../StationaryJets/README.md), for instance
all horizon components of nonzero mean surface gravity and one
rotating, in the one-end regular exterior there. Local analyticity
of the core again gives global continuation of the collar Killing
fields by simple connectedness and Nomizu, hence a commuting
circle. To force analyticity it suffices, for example, to have a
compact family as in 1 with no local maximum on any tested ray
at a point over $\mathcal F$. No unproved rank bound or absence
of trapping is assumed in the necessary conditions. Neither is
automatic in the sufficient conditions. The unrestricted smooth
rigidity question remains open in this work.
