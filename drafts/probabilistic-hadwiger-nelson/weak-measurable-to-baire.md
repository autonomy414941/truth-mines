# Weak measurable colourings give Baire colourings with the same palette

**Status.** Hand proof, awaiting independent review. The reduction
does not decide whether the unit-distance chromatic number of the
Euclidean plane is six or seven. It eliminates the Baire-regularity
gap in using dense open partial colourings for that decision.

Let \(\mu\) be a finite Borel measure on \(\mathbb R^d\) whose support
is a compact symmetric set \(K\subset\mathbb R^d\setminus\{0\}\).
Assume that \(\check\mu*\mu\) is absolutely continuous with respect
to Lebesgue measure, where \(\check\mu(E)=\mu(-E)\).
A weak proper \(k\)-colouring is a finite Lebesgue measurable
partition \(A_1,\ldots,A_k\) up to a null set, with
\[
  1_{A_i}(x)1_{A_i}(x+u)=0
  \quad\text{for }dx\,d\mu(u)\text{-almost every }(x,u)
  \quad(1\le i\le k).
\]
In particular, the weak definition concerns the full displacement
measure, so the same vanishing holds when the displacement measure
is restricted to any Borel subset. No assertion about every individual
direction is needed here.

**Theorem.** Such a weak proper colouring yields disjoint open sets
with dense union, with no difference in \(K\) within any one set.
It also yields a total proper \(k\)-colouring for \(K\) in which
each class has the Baire property.

**Euclidean plane.** Take \(\mu\) to be normalized length measure on
\(S^1\). Its reflected self-convolution is absolutely continuous:
the two-angle difference map is nonsingular except at parallel
directions, a product-measure zero set. By Definition 1.2 and
Theorem 1.3 of
[The Euclidean plane is not five-colorable](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026),
the existence of an unrestricted proper \(k\)-colouring is equivalent
to the existence of a weak measurable \(k\)-colouring with the
zero-defect product-measure condition above, for each positive
integer \(k\). Consequently the unrestricted and Baire chromatic
numbers coincide for the plane's unit-distance graph, and the
dense open formulation has exactly the same minimum palette.
The final extension below is by compactness and is not claimed
to be Borel or Lebesgue measurable on the uncoloured remainder.

## Local simultaneous incidence

For a measured class \(A_i\) let \(F_i\) be its essential closed
support, the complement of the union of open sets meeting it in
zero area. Set \(V_i=\operatorname{int}F_i\). In any nonempty open
subset of \(V_i\), \(A_i\) has positive measure.

Fix an open ball \(B\) with compact closure, distinct labels
\(1,\ldots,m\) (renumbered), and restrictions \(\mu_i\le\mu\) of
positive mass with compact supports such that
\[
              B+\operatorname{supp}\mu_i\subset V_i
              \qquad(1\le i\le m).
\]
Write \(g_i(x)=\int 1_{A_i}(x+u)\,d\mu_i(u)\). Then
\(\int_B\prod_{i=1}^m g_i(x)\,dx>0\).

Proceed by induction on the number of factors, starting with
the empty product. If the previous product has positive
integral on \(B\), choose a nonnegative continuous function
\(b\) with compact support in \(B\) which still picks up
positive integral. Set
\[
  h(y)=\int b(y-u)\prod_{i<j}g_i(y-u)\,d\mu_j(u)
\]
for the next index \(j\). This function is continuous.
Indeed the difference of its values at \(y+a,y\) is bounded
by a term involving the uniform modulus of continuity of
\(b\) and a finite sum of terms, up to fixed bounded constants,
of the form
\[
 \iint |1_{A_i}(y+a-u+v)-1_{A_i}(y-u+v)|
              \,d\mu_i(v)\,d\mu_j(u).
\]
This follows by expanding the difference of the bounded
product one factor at a time. The distribution of \(v-u\)
is dominated by \(\check\mu*\mu\), so has an integrable
compactly supported density. Truncate that density at a
large finite value. For the bounded part, local \(L^1\)
continuity under translations of \(1_{A_i}\) gives convergence
to zero (uniformly for \(y\) in a compact set); for the tail,
bound the indicator difference by one and use the arbitrarily
small integral of the tail. This proves the claim, including
the case of no previous factors, where ordinary continuity
of \(b\) alone is enough.

The integral of \(h\) is positive by Fubini. Its positivity
set is open and is contained in \(B+\operatorname{supp}\mu_j
\subset V_j\). Thus \(A_j\) has positive measure in that
positivity set, and
\[
              0<\int 1_{A_j}(y)h(y)\,dy
                =\int b(x)\prod_{i\le j}g_i(x)\,dx.
\]
This proves the induction. In particular, unlike unlocalized
angular estimates for one proper label, the argument uses
actual essential support at each chosen translated patch.

## Selecting exact open classes

Remove the boundaries of the finitely many closed sets \(F_i\).
The remaining set \(R\) is open dense, and at each of its
points the palette
\[
                  P(x)=\{i:x\in F_i\}=\{i:x\in V_i\}
\]
is nonempty and locally constant. Outside this palette there
is no colour mass in a sufficiently small neighbourhood.

Fix \(x\in R\). If for every \(i\in P(x)\) one had
\((x+K)\cap V_i\ne\varnothing\), choose the corresponding
displacement \(u_i\in K\). By openness and full support of
\(\mu\), choose a positive-mass compactly supported
restriction \(\mu_i\) near \(u_i\) and a common small ball
\(B\ni x\) with palette \(P(x)\) and
\(B+\operatorname{supp}\mu_i\subset V_i\). The incidence
argument gives a positive-area subset of \(B\) on which
all \(g_i,\ i\in P(x)\), are positive. Almost every point
there has an actual label \(i\in P(x)\), whereas the weak
condition and Fubini give \(1_{A_i}g_i=0\) almost everywhere.
This is a contradiction.

Hence at every point of \(R\) at least one member of its own
palette satisfies \((x+K)\cap V_i=\varnothing\).
Define the closed sets and open candidates
\[
          S_i=\mathbb R^d\setminus(V_i-K),\qquad
          U_i=V_i\cap\operatorname{int}S_i.
\]
On each open region of a fixed palette \(P\), the finitely
many \(S_i,\ i\in P\), cover that region. The union of their
interiors is dense there: discard the finitely many
boundaries of the closed sets. Thus \(\bigcup_i U_i\) is
dense in \(R\), hence in the whole space. Within \(U_i\) no
pair has displacement in \(K\), since a point of \(S_i\)
has no such neighbour in \(V_i\). To make the sets disjoint,
put \(O_i=U_i\setminus\bigcup_{j<i}\overline{U_j}\).
Their union is still dense, since away from the finite
union of the boundaries of the \(U_i\) the first available
index is retained.

Finally every finite family of colour and edge constraints
on the original vertices, including the prescribed colours
on finitely many points of the \(O_i\), can be satisfied.
A common arbitrarily small translation puts all these
vertices in the dense open union of the \(O_i\), by the
finite intersection of its translates. Already prescribed
vertices stay in their original open sets if the translation
is sufficiently small, and all displacements are unchanged.
Compactness of the product of finite colour palettes yields
a proper total extension. Each class agrees with \(O_i\)
outside their closed nowhere dense complement, and thus
has the Baire property.

This closes the same-palette regularization step for the
planar problem. In particular, the exceptional-contact
obstruction in [the stress note](local-contact-stress.md)
now constrains a Baire model of any hypothetical six-colouring.
It does not show that the exceptional points of that model
are locally finite or that their unit contacts cannot occur.

## A boundary-contact corollary for the original measured supports

The exclusion argument applies even at a point \(x\notin R\).
Take \(P=\{i:x\in F_i\}\); since there are only finitely many
closed supports, a small ball about \(x\) excludes all labels
outside \(P\) almost everywhere. It need not have constant
palette. If every \(i\in P\) still had a displacement
to \(V_i\), the same localized incidence proof would
produce positive area of centres where all the \(g_i\) with
\(i\in P\) are positive, which is impossible. In particular
the \(k\) closed sets \(F_i\cap S_i\) cover the whole space.

For the unit circle and \(k=6\), apply
[Voronov, Theorem 1.3](https://arxiv.org/abs/2304.10163v3)
to the restriction of this closed cover to any closed disk
of radius three. It gives an original label \(i\) and a
unit-distance pair \(x,y\in F_i\cap S_i\) in that disk.
Neither endpoint can be in \(V_i\), since its unit partner
belongs to \(S_i\). Thus both endpoints lie on the boundary
of the essential support of the same original label, and
neither's unit circle enters its open support interior.
The latter condition does not say either circle avoids its
whole support, and the closed sets are not a proper
colouring. This corollary is separate from the stronger
topological exception requirement in the radius-\(>4\)
stress argument for the dense open representative.

## The dense open model can also be chosen without holes

On the plane the open colour sets in the theorem can be chosen
so that each of their connected components is bounded and simply
connected, with diameter at most one. This uses neither finite
perimeter nor local finiteness. It is the open-set analogue of
saturating holes of indecomposable finite-perimeter components
(compare [Ambrosio et al.](https://ems.press/journals/jems/articles/120)).

Start with any proper dense open model and consider all of its
individual connected open components. Each such component \(G\)
has diameter at most one: for any fixed \(x\in G\), the
continuous distance from \(x\) on the connected \(G\) cannot
take both value zero and a value larger than one without
taking value one. Let \(E_G\) be the unique unbounded component
of its closed complement, and set \(G^*=\mathbb R^2\setminus E_G\).
This is open and contained in the closed convex hull of \(G\),
since points outside that convex hull can escape to infinity
along a ray disjoint from \(G\). Every bounded component of
the complement touches \(\overline G\): if one of its boundary
points were interior to the complement of \(G\), a connected
ball in the complement would show it was interior to that
component. Consequently \(G^*\) is connected (each filled
component meets \(\overline G\)). It is simply connected by
connectedness of its complement in the sphere.

The filled components form a laminar family. For disjoint
original components \(G,H\), if \(H\) is in a bounded component
of the complement of \(G\), then \(H^*\subset G^*\): the
connected unbounded set \(E_G\) is disjoint from \(H\), so is
contained in \(E_H\). The reversed containment holds if the
opposite bounded-hole relation holds. Otherwise \(G\subset E_H\)
and \(H\subset E_G\). Each bounded complementary component
of \(G\) is disjoint from \(H\), is connected, and touches
\(\overline G\subset E_H\); it therefore lies in \(E_H\).
So \(G^*\cap H^*=\varnothing\).

Filling does not introduce a unit edge between filled components
of the same original label. Within a single filled component
this follows from openness and diameter at most one. For
distinct original components \(G,H\) of that label,
connectedness of their product and properness imply that
their cross distances are either all less than one or all
greater than one. In the first case the closed convex hulls
have cross distances at most one, and within the open filled
regions they are strictly less than one. In the second case,
for each \(x\in G\) the open unit ball about \(x\) avoids \(H\).
It cannot fit in a bounded complementary component of \(H\):
that component has diameter at most one, while the ball has
diameter two. The ball therefore lies in \(E_H\), and all
distances from \(x\) to the open \(H^*\) are strictly greater
than one. Applying this same argument with \(y\in H^*\) and
the original \(G\) shows that all distances from \(y\) to
\(G^*\) are strictly greater than one.

For each filled component take the union of the chain of
filled components containing it. These maximal unions are
pairwise disjoint or equal by laminarity and contain all
original open regions. Each is open, has diameter at most
one, and is simply connected: the image of any loop in the
union is compact and hence lies in one member of the chain.
Since there are finitely many labels, at least one original
label is cofinal in each chain; give its union that label.
For any two selected points with the same resulting label,
their memberships can be witnessed by original filled
components of that label, by cofinality. The preceding
unit-distance assertions therefore prove properness of
the resulting open model.

Without a further argument this does not produce a locally
finite Jordan map, the setting of the seven-colour results
of [Sokolov–Voronov](https://arxiv.org/abs/2502.01958).
Even on a disk of diameter less than one, alternating open
vertical strips whose widths shrink to zero can accumulate
at a line; their components are simply connected, while
the local boundary arrangement is not locally finite.
The reduction rules out holes as a necessary source of
irregularity, not accumulation of components or wild
frontiers.

## Saturated open labels and finite length of individual chambers

Call an open unit-independent set \(U\) saturated relative to
an open region \(R\) when it is inclusion-maximal among open
unit-independent subsets of \(R\). Any given open independent
seed in \(R\) extends to a saturated one by the union-of-a-chain
form of Zorn's lemma. It then satisfies the exact fixed-point
identity
\[
       U=R\setminus(\overline U+S^1).
\]
The right side is open. It contains \(U\) because a unit edge
from an interior point to a closure point could be translated
slightly to give an actual unit edge. If it contained another
point, a small open ball there could be added, chosen with
diameter less than one, without creating an edge to \(U\).
This would violate maximality.

In a dense open \(k\)-colour model, one can make the first
label saturated in the plane and the later labels saturated
successively in the open complements of the earlier closures.
Whenever one label is enlarged, remove its closure from the
other remaining open labels. The union remains dense in the
relevant residual open region: away from the enlargement's
boundary there are either new points of that label or unchanged
dense labels. The finitely many enlargement boundaries cannot
destroy denseness. The first saturated label needs no hole
filling: the preceding preservation of independence under
filling its components would otherwise permit a strict open
enlargement.

For the first label \(U\), every individual connected component
\(G\) has boundary of finite length, with an upper bound
independent of \(G\) and of the colouring. Write \(F=\overline U\).
At \(x_0\in G\), split \(F\) into \(N,D\) at respective distances
less and greater than one from \(x_0\); there is no equality by
the fixed-point identity. Here \(N\) is nonempty compact and
\(D\) is closed. The sign with respect to each point of \(F\)
is constant on \(G\). Thus \(G\) is a connected component of
\[
       A\setminus W,\qquad
       A=\{x:\max_{q\in N}|x-q|<1\},\qquad
       W=D+\overline B_1(0).
\]
Indeed this open set is contained in \(U\) by the fixed-point
identity, and contains \(G\). The convex core \(A\) is contained
in one unit ball and has bounded perimeter. A boundary point
of a component of an open set cannot lie inside that open set,
so \(\partial G\subset\partial A\cup\partial W\).

For completeness \(\partial W\) has locally bounded length
uniformly over the closed set \(D\). If it is nonempty, at
every \(p\in\partial W\) choose a nearest \(d_p\in D\), at
distance one, and \(n_p=p-d_p\). For \(q\in\partial W\),
\[
 -|q-p|^2/2\le n_p\cdot(q-p),\qquad
              n_q\cdot(q-p)\le |q-p|^2/2,
\]
because both boundary points lie outside the respective
interior tangent unit disks. In a patch of diameter less than
\(1/2\) with both normals within \(1/4\) of a fixed direction
\(n\), this gives \(|n\cdot(q-p)|\le |q-p|/2\).
Projection to \(n^\perp\) is therefore injective with a
Lipschitz inverse on that patch. Finitely many bounded
spatial patches and normal cones give a finite length bound
on every bounded disk, and on any disk of radius one the
bound is universal by translation. Since \(G\) has diameter
at most one, its closure fits in such a disk. The argument
bounds the length of each component separately, not the
sum over components or the length of the remaining
accumulation set.

There is no universal *inradius* bound for a saturated
open independent set alone. Fix any square lattice \(L\)
of positive mesh and enumerate its points. At the step for
\(x\in L\), place a tiny open ball with centre \(c\in C(x)\)
which avoids all unit conflicts with the finitely many balls
already placed. This can be done with a uniform angular
budget. A previous ball centred at \(c_j\notin L\) of
radius \(r_j<1/2\) forbids a subset of \(C(x)\) where the
distance to \(c_j\) lies in \([1-r_j,1+r_j]\).
With \(d=|x-c_j|\ge\operatorname{dist}(c_j,L)>0\), the cosine
law puts that arc in the preimage of a cosine interval of
length \(2r_j/d\). Its angular measure is at most a fixed
constant times \(\sqrt{r_j/d}\), including at the endpoints
of the cosine range. Choose each \(r_j\) small enough that
these bounds, uniformly over all lattice \(x\), have total
less than a full circle. The finitely many forbidden arcs
at each step are closed. Thus the new centre can avoid
them and the finitely many lattice points on the circle.
Shrink its radius further to keep the strict distance
gaps to all previous balls, and keep diameter less than
one. This constructs a proper open seed with a neighbour
at unit distance from every lattice point. Any saturated
open independent extension of it misses the entire lattice,
and hence has inradius at most the lattice covering radius.
The mesh is arbitrary. This rules out deriving a
macroscopic safe ball from a single label's saturation;
it does not address whether such a seed extends inside
a six-colour model.

## An exceptional unit pair can avoid all individual chamber closures

Even saturation does not make \(\overline U\) a union of closures
of the individual chambers. It can preserve a unit pair both of
whose endpoints are limits of chambers but belong to no individual
chamber closure. The example is single-label, not a global
six-colouring.

Put \(p=(0,0)\), \(q=(1,0)\), and fix a small
\(\epsilon>0\). Take centres \((a,0)\) for all
\(a\in\{\pm\epsilon4^{-n}:n\ge1\}\), and \((1+b,0)\) for all
\(b\in\{\pm2\epsilon4^{-n}:n\ge1\}\).
For each centre take a positive ball radius less than
one quarter of the distance from its offset to the other
offset set, and less than \(\epsilon\). The distance to the
other offset set is positive because the sets are disjoint
and each has only the limit point zero, not an offset.
Inside either cluster all distances are less than one.
For a cross pair of centres the gap of the distance from
one is \(|a-b|\), strictly larger than the sum of their
radii, so their balls have no unit edge. Their union is
therefore a proper open seed for one label.

Both \(p,q\) belong to the support of this seed, are at
unit distance, and admit both signs of a contact: use
opposite signed offsets from the two clusters, tending to
zero, to obtain lengths both above and below one. In
particular this supports the elementary directly cancelling
stress on the geometric pair.

Let \(U\) be any open independent extension of the seed,
for example any saturated extension. If a connected component
\(G\) of \(U\) had \(p\in\overline G\), then for each
centre \((1+b,0)\) the distance to that centre on the whole
connected \(G\) would be strictly on the same side of one
as the limiting distance \(1+b\) at \(p\).
Sending positive and negative \(b\) to zero would force
every point of \(G\) to lie on \(C(q)\), a contradiction
to openness. Likewise if \(q\in\overline G\), use the two
signs of \(a\) and the limiting distance \(1-a\) at \(q\)
to force \(G\subset C(p)\). Thus neither endpoint lies in
the closure of any individual component even after
saturating the colour.

This conclusion is compatible with the preceding finite
component-boundary bound. It also gives genuine component
accumulation in any neighbourhood of either endpoint:
if only finitely many components met such a neighbourhood,
at least one would have the endpoint in its closure.
It shows why bounds per chamber alone cannot eliminate the
exceptional-unit-pair obstruction in a finite-palette model;
one must use how the other labels fill around these points.

The phenomenon can even occur **periodically in a proper Borel
seven-colouring of the whole plane**. Tile by regular closed
hexagons of circumradius \(s=9/20\), with triangular centre
lattice having basis vectors of length \(\sqrt3\,s\) at angle
\(60^\circ\). Give the tile of lattice index \((m,n)\) the
label \(m+3n\bmod7\), resolving tile boundaries by any fixed
Borel priority. The squared lattice norm in units of
\(3s^2\) is \(m^2+mn+n^2\). For any nonzero same-label
difference this is a positive multiple of seven, so same-label
centres are separated by at least \(s\sqrt{21}\). The ordinary
colouring is exact, since a tile has diameter \(2s<1\) and
distinct same-label closed tiles have distance at least
\(s\sqrt{21}-2s>1\).

At each tile centre \(z\) insert a translated copy of the
previous two-ball seed with endpoints \(z-(1/2,0)\) and
\(z+(1/2,0)\), using \(\epsilon=1/100\). All its balls lie inside
\(B_R(z)\), where \(R=21/40\), and are to receive the central
tile's label. The insertion is safe relative to the original
points of that label: cross distances to the central closed
tile are at most \(R+s=39/40<1\), and those to any other
same-label tile are at least \(s\sqrt{21}-R-s>1\).
Cross distances between new seeds around distinct
same-label centres exceed one because
\(s\sqrt{21}-2R>1\) (equivalently \(9\sqrt{21}>41\)).

The seed balls of different tiles do not overlap either.
For their cluster endpoints, a difference before the
small offsets is a lattice vector or a lattice vector plus
or minus \((1,0)\). The nonzero lattice vectors have length
\(\sqrt3 s\) or at least \(\sqrt6 s\). In the latter two
cases of endpoint displacement, the reverse triangle
inequality bounds the separation from below by
\(\min(1-\sqrt3 s,\sqrt6 s-1)>1/10\), with the zero lattice
vector giving distance one. Same-sign endpoints are
separated by at least \(\sqrt3 s\). The seed radius plus
offset is less than \(3\epsilon/2\), well below half the
separation bound. Reassign just the seed open balls and
leave every other point with its original label. This is a
proper Borel seven-colouring, and its labels have a dense
open interior model (away from the locally finite original
tile boundaries and the boundaries of the countably
assembled seed union). The two inserted endpoints in each
tile give the same exceptional unit pair with no individual
chamber closure at either endpoint, by the argument above.
Thus a syndetic system of these contacts occurs in a
full finite-palette model at the known upper bound; a
six-colour contradiction must exploit the smaller palette,
not only the geography of such contacts.

## A total proper colouring can be both measurable and Baire

For the planar unit circle, every weak measurable colouring has an
almost-everywhere equal total proper colouring whose classes are both
Lebesgue measurable and have the Baire property. Its only potentially
non-Borel assignments lie in a Borel set which is both null and nowhere
dense. The extension
argument still uses compactness, and no claim of a total
Borel colouring is made.

Use the original weak measurable colouring \(A_i\) and the
essential supports and \(V_i\) from above. By the density-point
properness lemma in
[the transfer proof](https://raw.githubusercontent.com/openai/math/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex),
the density-one sets of the \(A_i\) are disjoint, cover
almost everywhere, and are strictly unit-independent.
Write \(D_i\) for the Borel set of density-one points of \(A_i\). Write \(R=\mathbb R^2\setminus\bigcup_i
\partial F_i\) as above.

We need the following finite list statement. Given any
finite set of vertices \(x_1,\ldots,x_n\) in the plane, their
unit graph can be properly \(k\)-coloured in such a way that
a vertex \(x_j\) assigned label \(i\) has its unit circle
disjoint from \(V_i\cup D_i\). It can also be required that
\(i\in P(x_j)=\{\ell:x_j\in F_\ell\}\).

For the proof, partition the translation parameters \(t\)
by the finite colour tuple \(\tau=(c(x_j+t))_{j=1}^n\)
in the original weak measurable colouring, and write
\(E_\tau\) for a tuple class. Retain the finite, nonempty
list of tuple classes whose essential support contains \(0\).
Because the original density-one representatives form a
conull proper domain, these tuples are proper on the finite
unit graph: for almost every translation all the vertices
lie in that domain. Also a label outside \(P(x_j)\) is
absent almost everywhere in a neighbourhood of \(x_j\),
so cannot occur at coordinate \(j\) in any retained tuple.
In a sufficiently small ball about \(t=0\), almost every
translation has one of the retained tuples.

Suppose that each retained tuple violates the required
circle condition. For each tuple \(\tau\) fix one such
coordinate \(j\), its label \(i=\tau_j\), and a witness
\(y=x_j+u\in V_i\cup D_i,\ u\in S^1\). Use a small arc
\(I_\tau\) about \(u\) and define
\[
      g_\tau(t)=\int_{I_\tau}1_{A_i}(x_j+t+v)\,d\sigma(v).
\]
Weak properness at the actual coordinate gives
\(1_{E_\tau}g_\tau=0\) almost everywhere, for every
retained tuple. The displaced labels \(A_i-x_j\) in these
averages need not be distinct.

First take all the witnesses chosen in \(D_i\), classifying
a witness in both sets as a density-one witness. For \(t\in
B_r(0)\), choose its arc within chord distance \(r\) of \(u\).
Then the measure of centres in \(B_r(0)\) for which its
average vanishes is at most
\(|B_{2r}(y)\setminus A_i|=o(r^2)\): divide the integral of
the missing-label indicator over \(B_r(0)\times I_\tau\)
by \(\sigma(I_\tau)>0\). For all these finitely many
witnesses the product of the averages is thus positive
on a positive-area subset of the common ball, for small
enough \(r\). If there are no density-one witnesses use the
empty product. For each remaining witness, choose a
positive-length arc and the common ball small enough that
\[
                  x_j+B_r(0)+I_\tau\subset V_i.
\]
All the ball choices may be made before the density-one
estimate; its ratios tend to zero at the fixed finitely
many centres.

Starting with the product for the density-one witnesses,
apply the localized incidence induction above once for
each remaining tuple. Its continuity proof works with
\(A_i-x_j\) in place of the labels and with any previous
product that is positive on a set of positive area.
It produces positive integral of the product of all
\(g_\tau\) on \(B_r(0)\). But almost every translation in
that ball has a retained tuple, and the corresponding
average vanishes. This contradiction proves the finite
list statement.

On \(R\), the coanalytic candidate sets
\[
       (R\cap V_i\cap S_i)\setminus(D_i-S^1)
\]
cover, by the single-vertex instance. The Minkowski sums
are analytic as projections of Borel sets. The finite
coanalytic cover has a Borel disjoint refinement: separate
the disjoint analytic sets complementary to its first
member and to the union of the others, then repeat on the
remaining Borel domain (Lusin separation). This gives
a selected label on all of \(R\). Its points of label \(i\)
are in \(V_i\), so the colour is proper within \(R\).
Preserve the original label on every \(D_i\setminus R\).
These assignments are proper across the two parts by
the avoidance rule. They give an exact Borel partial
colouring on
\[
                            X=R\cup\bigcup_i D_i,
\]
which is both conull and comeager.

For any finite subset of the remaining vertices,
the finite list statement colours its internal unit
edges while avoiding all possible conflicts with \(X\)
at once: all its already coloured neighbours of label
\(i\) belong either to \(V_i\) or to \(D_i\).
Thus every finite family of the residual constraints
is satisfiable, and compactness extends the prescribed
Borel partial colouring on \(X\) to all vertices.
Call the extension \(c^*\). The omitted domain is Borel
null and contained in the closed nowhere dense complement
of \(R\), so \(c^*\) is both measurable and Baire. Moreover
every point assigned \(i\) by \(c^*\) avoids unit distance
to the entire original density class \(D_i\): on \(R\)
this was part of the selection, on residual vertices it
was included in the lists, and a point of \(D_i\) assigned
its original label has it by density-point properness.

Finally choose a dense \(G_\delta\) null set \(M\) (intersect
dense open sets of arbitrarily small area). Use the original
labels at density-one points outside \(M\), and \(c^*\) at
every other point. This colouring is proper: both parts
are proper within themselves, and their cross pairs are
covered by the avoidance just proved. It agrees with the
original measured labels almost everywhere, and on the
comeager set \(M\) agrees with the Baire colouring \(c^*\).
It therefore retains both regularities. All possibly
non-Borel assignments are still confined to the same
null nowhere dense residual set. In the plane this again
applies to the existence of an unrestricted proper
\(k\)-colouring through the transfer theorem, but gives
no obstruction specific to \(k=6\).

## Six colours bound support multiplicity and separate triple palettes

Retain the measured support interiors \(V_i\) and the proper
dense open representative \(O_i\subset V_i\cap S_i\) from the
regularization theorem. For a palette \(P\) put
\(G_P=\bigcap_{i\in P}V_i\). On the open sweep \(G_P+S^1\) no
label in \(P\) occurs in the \(O_i\): any such point would have
a unit neighbour in its own \(V_i\). More generally, on an
intersection of finitely many such open sweeps the union of
the corresponding palettes is absent. This statement also
excludes any finite unit graph there requiring more than the
remaining number of labels, since one common sufficiently
small translation sends all its points into the dense open
domain while retaining the open sweep conditions.

A full open annular neighbourhood of a unit circle requires
at least three colours. The circles of radii
\[
      r_m=\frac{1}{2\sin(\pi m/(6m+1))}\ \longrightarrow\ 1
\]
contain a unit cycle on \(6m+1\) vertices (take successive
\(m\)-step edges on a regular \((6m+1)\)-gon). Thus if
\(G_P\) contains a ball, its sweep needs three labels.
In particular, for a weak six-colouring
\[
      \#\{i:x\in V_i\}\ \le\ 3
      \qquad\text{at every point }x.
\]
For a palette of size \(k\) the same argument gives the
bound \(k-3\). This is a statement about *interiors* of
essential supports, not all supports at exceptional points.
Three colours on a sufficiently thin annulus are possible:
use nine equal angular sectors labelled \(1,2,3\) cyclically.
Same-label angular distances are then at most \(40^\circ\)
within one sector or at least \(80^\circ\) between distinct
sectors of that label, away from the unit angle near
\(60^\circ\).

A shorter sector suffices for the two-colour obstruction:
**every open annular sector around radius one whose angular
aperture is greater than \(2\pi/3\)** contains an odd unit
closed walk, however small its radial thickness.
For close radii \(r,s\) write
\[
       \alpha(r,s)=\arccos\frac{r^2+s^2-1}{2rs}.
\]
It is the angular step for a unit edge and is smooth near
\((1,1)\), where \(\alpha(1,1)=\pi/3\) and
\(\partial_r\partial_s\alpha=8/(3\sqrt3)>0\).
Use radii \(1,1,1-h,1-h,1\) and successive angular step
signs \(+,-,+,-\). The net advance of the four unit edges
is the mixed difference
\[
       \Delta(h)=\alpha(1,1)-2\alpha(1,1-h)
                                 +\alpha(1-h,1-h)>0
\]
for small positive \(h\), by integrating the positive mixed
derivative on the square. Given any sufficiently small
upper bound on \(h\), take an integer \(N\) so large that
\(\pi/(3N)\) is below the mixed difference at that bound.
Continuity gives \(h\) in the desired range with
\(N\Delta(h)=\pi/3\). Repeat the four-edge walk \(N\) times
and close with the unit edge between the two radius-one
endpoints. The length of the walk is \(4N+1\); repeated
vertices, if any, do not affect the odd-walk obstruction.
The intermediate angular positions within a block differ
from \(0,\pi/3,0,\pi/3,0\) by \(O(h)\), so the entire walk
lies in an angular interval of length \(2\pi/3+O(h)\).
This proves the stated sector obstruction. In the opposite
direction any fixed aperture smaller than \(2\pi/3\) is
two-colourable for sufficiently small radial thickness, by
cutting the angle interval into two equal halves: within
each half the angular difference is bounded strictly below
every possible angular unit step.

This gives a local interaction between different support
palettes. For example suppose \(B(y,s)\subset G_Q\) for a
triple \(Q\) and \(x\in V_j\) with \(j\notin Q\), in a weak
six-colouring. It is impossible that
\(0<d=|x-y|\le\min(1/50,10s/9)\).
On the unit circle about \(x\), use the directions with
\(|\cos\theta|\le7/8\), measured against \(y-x\); either of
the two corresponding arcs has aperture greater than
\(2\pi/3\). The distance of a point on either arc from
\(y\) differs from one by at most
\[
                  (7/8)d+d^2/(2(1-d)) < (9/10)d \le s
\]
in this range. The bound follows by rationalizing the
difference between
\(\sqrt{1+d^2-2d\cos\theta}\) and \(1-d\cos\theta\).
Thus the compact arc has a thin open annular sector inside
\(B(y,s)+S^1\), and also inside \(V_j+S^1\) because
\(x\in V_j\). The four labels of \(Q\cup\{j\}\) are absent,
contrary to the odd walk. This halo excludes even one
outside support label, not just a different triple.

There is also an aperture condition at a boundary point.
Suppose a connected component \(G\) of \(G_Q\), for a
triple \(Q\), approaches a point \(p\) along two limiting
unit directions separated by an angle greater than \(2\pi/3\).
On \(C(p)\) there is an open arc of aperture greater than
\(2\pi/3\) on which the two directions have scalar products
of strictly opposite signs with the radial vector. For
each point of that arc, arbitrarily nearby points of \(G\)
to \(p\) then give distances respectively less and greater
than one. Connectedness of \(G\) gives an exact unit
neighbour in \(G\). Hence \(G+S^1\), which is open, contains
that arc. If a point of \(V_j\), \(j\notin Q\), approaches
\(p\), a compact subarc still of aperture greater than
\(2\pi/3\) on its translated unit circle remains inside
\(G+S^1\). There is then a thin sector in the intersection
with \(V_j+S^1\), again a contradiction. It follows that
a whole neighbourhood of \(p\) in the dense open model
uses only the triple \(Q\). In particular the condition
holds at inner ball tangencies of \(G\).

The sector method is distinct from the two-circle bicycle
for *interval* forbidden distances in
[Voronov, Theorem 1.2](https://arxiv.org/abs/2304.10163v3).
It constrains exteriors of actual support triples in a
hypothetical six-colouring, with exact unit edges and no
assumptions on boundary shape. It does not force triple
patches to exist, nor rule out their separation by regions
of smaller support palette.

The union \(T=\bigcup_{|P|=3}G_P\) of all triple support
regions is regular open: \(\operatorname{int}\overline T=T\).
Each \(G_P\) is itself regular open because each \(V_i\)
is the interior of a closed set and finite intersections
preserve regular openness. Suppose \(T\) were dense in an
open ball \(B\) but the ball were not entirely contained
in one \(G_P\). Some \(G_P\) meets \(B\) and has a
boundary point there by connectedness of the ball.
Arbitrarily close to that point inside \(B\) one can find
a tangency to an inner ball of \(G_P\): take a nearby
interior point and a nearest point of the closed
complement. At this tangency \(p\) the connected component
containing the inner ball approaches \(p\) in directions
of width nearly \(\pi\). The preceding aperture argument
therefore excludes all outside support interiors in a
neighbourhood of \(p\). Since \(G_P\) is regular open and
\(p\notin G_P\), within every such neighbourhood there is
an open subball outside \(\overline{G_P}\). That subball
has no triple support at all: the only possible triple
was \(P\). This contradicts denseness of \(T\) in \(B\).
Thus any ball on which \(T\) is dense lies in a single
triple region, proving regular openness.

Also each \(G_P\) is unit-independent. If \(x,y\in G_P\)
had unit distance, then the open set \(G_P\cap(G_P+S^1)\)
would contain \(x\). In it every label of \(P\) is forbidden
by the sweep, and every label outside \(P\) is absent
by the multiplicity bound. This contradicts the dense
open representative. Consequently the components of
\(T\), each in one triple region, have diameter at most
one. In particular \(T\) cannot be dense throughout the
plane, and there is a nonempty open region of multiplicity
at most two. The complement of \(\overline T\) may still
have arbitrarily small components; this argument supplies
no lower scale or connectedness of that complement.

In fact a point \(p\) where one component of \(G_P\) has the
wide approach of the aperture argument is at positive
distance from \(\overline{G_P}+S^1\).
In its neighbourhood no outside support interior occurs,
so only labels in \(P\) can be used by the dense open
representative. The open sweep \(G_P+S^1\) forbids all labels
in \(P\), hence misses that entire neighbourhood. Its closure
is \(\overline{G_P}+S^1\), since \(S^1\) is compact.
Thus no point of \(\overline{G_P}\) is at unit distance
from \(p\). In particular a unit contact internal to the
closed support of a single triple region can use neither
of its widely approachable endpoints; it would have to use
narrow-fronted points or accumulation of distinct components.
