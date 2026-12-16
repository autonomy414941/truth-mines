# Uniform small-light continuation near an ordinary fold

**Draft candidate.** Let the equilateral restricted problem of a fixed
positive primary mass triple have exactly one ordinary fold and otherwise
regular simple sites. There exist a neighbourhood of that primary triple
and a positive \(M_0\) such that for every primary triple in the
neighbourhood, and any positive three-light mass vector of total
\(M<M_0\), the physical planar six-body fibre is finite modulo
direct similarity. No light mass-ratio assumption is used.
The neighbourhood and threshold are existential. This removes
the remaining unfolding-rate restriction from the uniform
moving-fold window. It does not give uniformity near a
pitchfork or the scalar-Hessian exceptional ratios, or solve the
all-positive six-body problem. As with the other cases, the
analytic continuation argument is still Draft.

The one-sided window already covers every sequence whose
\(g/\sqrt M\) is bounded below, where \(g\) is the reduced
restricted soft force at its moving extremum. It suffices to
consider \(g<0\), \(q=\sqrt{-g}\to0\), \(M/q^4\to0\).
Use the primary coordinates of the moving-fold note, where
\(f_\sigma(s)=g+K_\sigma s^2+O(s^3)\),
\(K_\sigma\to K>0\), \(t=\psi_\sigma(s)\) is the
stiff graph, and the positive stiff derivative tends to \(h\).
All masses and Cartesian positions use the fixed local
normalized heavy rotation slice.

## Separation into the two restricted branches

Consider a cluster of the lights whose positions tend to
the limiting fold, with its own mass sum \(S_{\rm cl}\) and
diameter \(R\) (the singleton case has \(R=0\)).
All pair coefficients \((\mu_i+\mu_j)/r_{ij}^3\) within
this cluster are bounded, by the centred moment bound for
comparable distances and the short-pair subtraction for a
unique nested gap. Attractions from other limiting sites and
the heavy response have derivatives \(O(M)\).
Thus individual stiff defects
\(z_i=t_i-\psi_\sigma(s_i)\) are \(O(M^{1/3})=o(q)\).
Take the cluster weighted mean of the forces projected on
\((\psi'_\sigma(s_i),1)\). The internal projection defect is
bounded by
\(C S_{\rm cl}^{-1}\sum_{i<j}\mu_i\mu_j/r_{ij}=O(M^{2/3})\):
each term comes from subtracting the slopes of the two
tangents, whose difference is \(O(r_{ij})\).
The primary projected force is \(f_\sigma(s_i)+O(z_i^2)\).
Consequently
\[
               \sum_i (\mu_i/S_{\rm cl})s_i^2=O(q^2)
\]
because \(M^{2/3}=o(q^2)\), and
\(X=\max|s_i|\le Cq+R\).

In fact \(R=O(q)\). Otherwise \(M/R^4\to0\), all
outer gaps are asymptotically soft, and, if a shorter pair
is present, use its weighted Cartesian centre as a group.
Apply the weighted stiff group estimate from the moving
window proof: the maximum graph defect of the group centres
is at most
\[
 C\bigl(M+r^2+\lambda(\kappa+X)R+\lambda r^2/R\bigr)
 =o(R^2), \qquad \lambda=M/R^3 ,
\]
with \(r^2\) terms omitted for singleton groups and
\(\kappa=|\psi'_\sigma(0)|\).
Here \(r=o(R)\) and the group mean loses just a second-order
Taylor error. Divide each group soft equation by \(R^2\).
Its mutual interaction tends to zero, its reduced constant
\(g/R^2\to0\), and its centre soft force tends to
\(K(s_{\rm centre}/R)^2\). Some scaled centre stays a
nonzero distance away from zero by the diameter, which is
impossible.

Now extract the limits of \(s_i/q\). Because \(z_i=o(q)\),
labels with equal limiting soft coordinate have distance
\(o(q)\). Group those labels together; distinct such groups
have gaps comparable to \(q\).
For each group average the projected equations as above.
Its intergroup forces are \(O(M/q^2)=o(q^2)\) and the
projected internal defect is \(O(M^{2/3})=o(q^2)\).
After division by \(q^2\) every group limit \(U\) satisfies
\[
                    -1+KU^2=0.
\]
Thus the fold lights lie in at most two branch groups, with
distinct scaled limits \(U_\pm=\pm K^{-1/2}\).
Each group has diameter \(o(q)\), even if it contains
test bodies of vanishing fraction.

## Scales within a branch group

Fix a branch group with total mass \(S\) and diameter
\(R=o(q)\). The singleton is covered by its mean equations
alone. The common external field for this group is the
primary field plus the heavy response and all other lights.
The other fold branch gives derivatives of order
\(O(M/q^{2+j})\) for observation derivative order \(j\);
the other limiting sites are harmless. This field has a
stiff graph differing from the primary graph by \(O(M/q^2)\)
in position and \(O(M/q^3)\) in slope. Both graphs have
bounded second derivative. Along the corrected graph the
soft derivative is \(bq+o(q)\), where \(b=2KU_\pm\ne0\).
Indeed the unperturbed reduced derivative at \(qU_\pm+o(q)\)
is \(2KqU_\pm+o(q)\), and the field changes it by
\(O(M/q^3)=o(q)\). In estimates within this subsection take
flattened defects relative to the corrected graph; the
analytic charts below use the primary graph and include the
stated small shifts explicitly.

Let \(\lambda=S/R^3\), bounded by the moment identity.
A positive limiting \(\lambda\) is the familiar stiff
outer chart with leading field \({\rm diag}(h,0)\).
For comparable distances all leading soft differences vanish
(the weighted Laplacian has only its translation kernel),
and the relative matrices are \(hI+2L_{\rm force}\)
and \(-L_{\rm force}\) on the weighted centred space.
They are invertible also at zero limiting fractions:
a zero-weight row is connected to a positive source, so it
cannot add a kernel. For a nested short pair its centre
and the third light have a stiff outer gap, and the inner
effective eigenvalues are \(3h,-h\). This gives the regular
nested stiff block exactly as in the fixed-fold chart.

It remains to analyze \(\lambda\to0\). There is either
a comparable collection of singleton groups or a short pair
and a singleton. Let \(r=o(R)\) denote the short gap in
the latter case; otherwise omit its terms. The individual
stiff equations give \(z_i=o(R)\), as previously, using
\(\nu r=O(S^{1/3})=o(R)\) for the inner force and the
vanishing slope of the corrected graph. Thus all outer soft
gaps are comparable to \(R\). A group-mean stiff defect is
\(O(r^2+\lambda\kappa_* R+\lambda r^2/R)=o(R)\),
where \(\kappa_*\) bounds the corrected graph slopes.
Replacing each weighted field by its value at the group
centre incurs an \(O(r^2)\) smooth error and
\(O(\lambda r^2/R)\) outer force error. At the group
centres project onto the corrected graph tangents.
The resulting smooth difference between the extreme groups
is \((bq+o(q))\) times their positive soft separation,
up to \(O(Z_c^2+r^2)=o(qR)\), since \(R=o(q)\) and
\(Z_c=o(R)\). The projected mutual difference is positive
and comparable to \(\lambda R\), with the outer averaging
error \(o(\lambda R)\). It follows that \(b>0\) and
\(\lambda\asymp q\). In particular the negative branch
cannot have a soft outer scale.

For a nested pair in this soft outer scale, let its
mass be \(S_p\) and \(\nu=S_p/r^3\).
If \(\nu\) has positive limit it is \(h\) with a stiff gap.
Otherwise the gap is soft. In this case the stiff
difference, in the corrected graph, gives
\[
 |\Delta t|/r=O(\kappa_*+q),\qquad
 |\Delta z|/r=O(q+\nu(\kappa_*+q)).
\]
Indeed \(Z=o(q)\) from \(S^{1/3}=o(q)\), and the
same-branch distant derivative is \(O(q)\); subtract the
stiff rows and absorb the vanishing \(\nu\) coefficient.
The projected corrected field has primary derivative
\(bq+o(q)\) across this gap. For its graph-defect remainder
the divided difference is bounded by
\(C[(1+M/q^5)Z^2+Z|\Delta z|/r]\).
The derivative bound used here is the uniform \(C^2\)
field bound together with a third derivative
\(O(1+M/q^5)\) from other branches at distance comparable
to \(q\); thus the error is \(o(q)+o(\nu)\) since
\(M/q^4\to0\) and \(Z=o(q)\). The same-branch distant
force contributes a positive soft derivative
\(2\mu_{\rm out}/R^3+o(q)\) after subtraction in the
external field; use the almost soft outer axis.
Therefore
\[
             \nu/q=b+2\mu_{\rm out}/(q R^3)+o(1).
\]
This is bounded and bounded below away from zero.
The short-pair fraction tends to zero, since
\(S_p/S=(\nu/\lambda)(r/R)^3\). In particular there
is no secondary zero of the inner soft eigenvalue in
this deep-negative regime.

## Mass scales and analytic isolation

Here are explicit normalizations for the preceding regime
tree. They also ensure that no solution-dependent diameter
is used as a parameter when deducing finite fixed-mass fibres.
Take \(q=\rho^3,\ S=q^4 a^3\) for each branch group, and
\(S_p=S\tau^3\) for a nested pair. The displayed positive cube
roots are analytic parameters before making the physical
substitution, and \(a\to0\). Use
\[
 \delta_h=S^{1/3}=\rho^4a,\qquad
 \delta_s=(S/q)^{1/3}=q a
\]
for the stiff and positive soft outer scales.
A nested pair uses \(\delta_h\tau\) or \(\delta_s\tau\)
according to its stiff/soft type (only stiff is allowed under
a stiff outer scale). All limiting gap lengths in their
own units are nonzero by the difference estimates above.

Use group soft centres \(qU\) and stiff graph-centre
defects \(q^2Z\) relative to the primary graph.
These variables are bounded: weighted Cartesian stiff
averaging cancels internal forces, and replacing the mean
by the centre costs \(O(R^2)\), with \(R=o(q)\);
other-branch forces cost \(O(M/q^2)\).
Divide group means by \(q^2\). All these equations
extend analytically: the shape displacement is divisible
by \(\delta_h\) or \(\delta_s=o(q)\), its first Taylor
moment is zero, and its squared size divided by \(q^2\)
is analytic (\(\rho^2a^2\) or \(a^2\)).
The same holds when a weighted graph mean differs from
the primary graph at the weighted soft coordinate.
For the drifting primary force use the extension
\(-1+[f_\sigma(qY)-g(\sigma)]/q^2\), valid at
\(g=-q^2\). The other-branch distances divided by \(q\)
have nonzero limiting norms, and their \(q^2\)-divided
forces carry the factor \(M/q^4\). The other separated
sites have regular equations as before.
At the central parameters the branch mean equations
are \(hZ=0\), \(-1+KU^2=0\), both regular at either
branch. Couplings to other branch means vanish at the
limit; the equations do not demand equal rates of the
different branch group masses. Any clusters at distinct regular
sites can use the same total-mass parametrization \(S=q^4a^3\)
with their usual scale \(S^{1/3}\) for a colliding pair.

For the stiff outer shapes keep Cartesian gaps and
divide relative equations by \(\delta_h\), and by its
shorter pair scale for nested differences. The distance
ratios and mass divisibility (\(S=\delta_h^3\),
\(S_p=(\delta_h\tau)^3\)) are analytic. If a group
mean was divided by \(q^2\), the replacement error from
a Cartesian inner pair is still divisible by \(q^2\)
because \((\delta_h\tau)^2/q^2=\rho^2a^2\tau^2\).
The limiting stiff and nested matrices are those already
listed.

For the soft outer shapes use soft differences of scale
\(l=\delta_s\) and flattened stiff differences of scale
\(q l\); for a soft short pair use \(l=\delta_s\tau\)
in the same rule. This covers each actual sequence:
group-centre stiff differences have graph defects
\(O(qR)\) by the group stiff subtraction (its averaging
error \(O(r^2)\) is \(o(qR)\)); the soft inner estimate
gives \(O(qr)\) for that pair. Replacing the corrected
graph by the primary graph costs \(O(M/q^3)\) in slope,
which is \(o(q)\). Use the analytic weighted centre
and difference coordinates, solving its linear relation
with a positive limiting fraction; the weight-zero limits
require no division by an individual mass.

Divide soft and stiff differences at a soft scale by
\(ql\). The primary reduced soft differences have the
factor \(ql\) since \(s=qY\) and the first derivative is
\(O(q)\) there; a graph-defect term has either difference
\(ql\) or a coefficient difference with factor \(l\)
times the mean defect \(q^2 Z\). The stiff differences
are analytic with leading derivative \(h\).
Mutual forces at this scale carry the factor \(ql\)
because the relevant mass is \(ql^3\).
For a nested difference the outer force supplies its
gap ratio by Taylor subtraction, and \(M/q^3\)
from an opposite branch supplies a factor \(q\).
These statements use the same external field in all
difference rows, so the subtracted Taylor expressions
extend at zero inner mass. If a stiff short pair is
inside a soft outer geometry, use its Cartesian
scale \(l_h=\delta_h\tau\) and divide its differences
by \(l_h\). Replacing the pair by its centre in the
soft outer rows incurs a primary Taylor error
divisible by \(q\delta_s\) since
\(l_h^2/(q\delta_s)=\rho^2 a\tau^2\), and a distant
Taylor error with factor \((l_h/\delta_s)^2\).
In the leading normalized equations those corrections
are zero.

At the positive-branch soft outer limit, the relative
stiff block is \(hI\). The soft block for comparable
distances is the one-dimensional linear-force problem
with coefficient \(b>0\); its derivative
\(b I+2L_{\rm force}\) is strictly diagonally dominant
even at zero limiting fractions. For two separated
groups its axis gap derivative is \(3b\).
The short stiff pair block is \(3h,-h\).
For the soft short pair its relative limiting soft
coefficient is \(b+2\mu_{\rm out}/(qR^3)>0\),
the force difference has nonzero radial derivative
three times that coefficient, and its relative stiff
derivative is \(h\). The blocks are triangular in
the means, outer differences, and then inner differences:
at collapse the mean equations lose all shape dependence,
and the outer normalized forces use only the inner centre
and total mass. Thus these are regular charts with no
additional scalar or fold exception. Together with
the earlier bounded-unfolding and positive-unfolding
charts this gives the stated uniform conclusion: otherwise
shrink the primary neighbourhood and mass threshold and
choose nonisolated points of infinite fixed-mass fibres.
Compactness gives one of these regular local charts on a
subsequence, which contradicts nonisolation. The physical
fibres in the normalized slice are semialgebraic, so an
infinite fibre indeed has a nonisolated point.

The exact replay verifies the monomial rescalings and the
linear limiting algebra. It does not verify the analytic
scale and implicit-function arguments in a proof kernel.
The massless bifurcation analysis of
[Figueras–Tucker–Zgliczyński](https://doi.org/10.1007/s10884-022-10230-6)
and the limiting and nondegenerate continuation results of
[Moczurad–Zgliczyński](https://arxiv.org/html/2109.09110v1)
are the relevant comparisons; the uniform soft-eigenvalue
limit addressed here is a further case. No priority claim
is made.
