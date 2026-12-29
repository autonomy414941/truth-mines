# Null sheets and their intersections

Assume the hypotheses of [the theorem](README.md). This argument concerns the set $F$ where the Killing germ dimension is not locally constant. We use [one-sided realization](Realization.md). In particular all relatively open smooth hypersurface parts of $F$ are null.

## 1. The regular parts are dense

First, no nonempty relatively open subset of $F$ is contained in $Z$. Otherwise take a coordinate ball meeting $F$ with $F$ therein covered by the indicated countably many smooth images of dimension $\le d-3$. The complement of $F$ in the ball is connected and simply connected. For paths and filling disks one can use smooth approximation and transversality off a boundary collar disjoint from $F$. More explicitly, add small constant coordinate translations times a smooth cutoff positive on the interior region. For each covering map, the bad translation vectors on that region are in the image of the difference between that map and the disk, divided by the cutoff. The domain has dimension at most $(d-3)+2<d$, hence this costs a measure zero set. Countably many such sets suffice. Boundary collars remain disjoint from $F$ by closedness and compactness. Thus the germ bundle on the complement has a basis of parallel sections. Extend the values by transport on straight segments from a fixed point off $F$. This smooth extension agrees on the complement, since each segment with endpoints off $F$ can be approximated in $C^1$ by curves missing $F$, by the same argument. It is parallel by continuity. A new germ anywhere in the ball is in the resulting bundle by density, which contradicts the definition of $F$.

On a sufficiently small box off $Z$, use the finite family of covering hypersurfaces. At a point of $F$ on only one of them the whole middle hypersurface belongs locally to $F$. Indeed each open half has a flat bundle of attainable Killing jets. Their limits are parallel along the hypersurface, by extending bases smoothly up to it. Equality of the limiting subspaces at one point gives equality everywhere on a connected patch, by parallel transport. If there were any point off $F$ in the middle, this equality, and then smooth transverse transport of the common bundle, would remove the patch. See [Continuation §2](../StationaryLimit/Continuation.md).

No nonempty open part of $F$ in the box can lie only in the pairwise intersections. Otherwise these finitely many smooth codimension-two patches give the removable case of the same parallel subbundle lemma. Hence the relatively open single-sheet parts are dense in $F$.

At any given point of $F$ off $Z$, discard all covering hypersurfaces which are not limits there of single-sheet parts on them. After shrinking, the remaining hypersurfaces still cover $F$ by finiteness and density. Each has null normal at the point by continuity. Any two normals are independent, and any three are linearly independent. Indeed a two-plane spanned by distinct null lines in a Lorentz space has just those two null lines. After shrinking, triple intersections therefore lie in smooth codimension-three patches. We need only analyze points lying on two sheets away from all other sheets. Near such a point, on each of the four connected open half faces, membership in $F$ is both open and closed by the preceding argument.

## 2. Extension at a corner

Let $a,b$ define two transverse hypersurfaces with distinct null normals at $p$. Suppose fields are given on
$$
 O=\{a<0\}\cup\{b<0\}
$$
in a product box. Each Killing field on $O$ extends as a Killing field to a neighborhood of $p$.

Choose a unit non-null geodesic field $L$ with $La,Lb>0$ near $p$, coming from Gaussian normal coordinates. For example the normalization of $\nabla(a+b)$ up to sign at $p$ has this property. Take a smaller tube with initial transverse slice in $O$ and reaching past $p$. Extend by $\pi(L,\cdot)=0$ as in [Realization §2](Realization.md). The extension agrees on $O$ in the tube because both defining functions are increasing on the transport curves. The frame variations $W,Q$ vanish there and satisfy the wave and transport inequalities without the term involving an auxiliary symmetry. A null or spacelike corner does not change the vacuum linearization.

Here are details of the weight. Write $h=g^{-1}(da,db)(p)\ne0$. Put
$$
 f=a+b+C ab,\qquad \phi=-f+\tfrac12 K f^2-\varepsilon |x|^2
$$
in centered smooth coordinates, for fixed $\varepsilon>0$. We verify (1) of Realization with $M=0$. If $h<0$, the normal to $a+b$ is timelike. Take $C=0$, first add $m g$ with $m>0$ sufficiently large on its tangent space, then increase $K$. If $h>0$, vectors $W$ with $d(a+b)(W)=0$ have $da(W)=-db(W)=s$ and
$$
 g(W,W)=-2s^2/h+|W_\perp|^2 ,
$$
where the perpendicular component is in the common kernel of $da,db$. The Hessian contribution of $-C ab$ on this space equals $2C s^2$. First take $m$ sufficiently large for the perpendicular subspace and then $C>0$ sufficiently large for the full tangent space. In both cases $K$ large gives the remaining positivity, including the scalar inequality since $g^{-1}(df,df)=2h\ne0$ at $p$. Also $L\phi(p)\ne0$. In the quadrant $a,b\ge0$ we have $f\ge0$, so the cutoff error in the calculation of [Interface §1](../StationaryLimit/Interface.md) is exponentially small relative to a smaller neighborhood. The variations vanish there. This proves extension. Compare the bifurcate-surface wave and transport estimate of [Alexakis–Ionescu–Klainerman, Lemma 4.4](https://arxiv.org/abs/0902.1173).

## 3. Possible configurations

A single occupied half face with an end on the codimension-two edge is impossible. One proof uses a smaller product box at a point of the edge. The two halves of the box with respect to that face's full hypersurface have full parallel germ bundles. They agree across the open unoccupied half of the hypersurface and thus everywhere by §1.

Suppose there are precisely two occupied adjacent half faces and no opposite pair. Orient the defining functions so the two occupied half faces enclose $a,b>0$. The other three sectors and their intervening open faces form the simply connected $O$ of §2. Take a basis of all Killing fields there. It extends near the edge by §2. Denote its dimension by $k_0$. The germ dimension $k_1$ on the fourth open sector is at least $k_0$. If equal, the extended fields give bases on both sides of each open occupied face, so these faces are removable, a contradiction. Hence $k_1>k_0$.

Every extended field from $O$ is tangent to both occupied half faces. Otherwise at a transverse point of an open face all $k_1$ fields from the fourth sector could be realized into $O$ by [Realization §1](Realization.md), impossible. In particular all the extended fields are tangent to the codimension-two intersection along a small open edge. This intersection is spacelike, since its normal plane is spanned by two distinct null covectors after raising indices. Take timelike normal geodesics to the edge entering $O$. Such directions exist in an open cone since at least one of each pair of opposite timelike normals enters $O$. The geodesics for small positive lengths sweep out a nonempty open subset of $O$ by the normal tubular neighborhood theorem. Every extended field is orthogonal to their velocities, since the inner product with the velocity starts at zero and is conserved. Their entire span is thus spacelike there. But $P$ and $J$ have dense union and points with some timelike Killing germ are dense in that union. This is a contradiction.

All other nonempty configurations at a two-sheet point contain an opposite pair, hence a full local null sheet through the point. A point with no occupied faces cannot belong to $F$ by density.

In conclusion there is a countable union $B$ of smooth images of dimension at most $d-3$ (including $Z$ by a cover) such that **each point of $F$ outside $B$ belongs to an entire local smooth null hypersurface in $F$**. Use second countability to take the countable cover for the triple intersections. The relatively open smooth null parts are dense. No assertion that all the sheets glue to separate global leaves is needed.
