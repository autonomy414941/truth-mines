# Period lattices on the regular base of an SYZ torus fibration

How much of an integral period lattice can one recover from its real flat bundle? For a Haase–Zharkov affine sphere, the first lattice steps at one smooth polytope vertex suffice to generate the **entire integral special linear group**. Consequently the regular affine quintic and its dual each have a unique invariant full lattice up to scale. The minimum degree of a connected cover supporting at least one nonscalar finite-index sublattice is **seven**. We compute the degree for every Smith type and in every rank covered by the theorem.

There is a second rigidity mechanism in rank three. On an arbitrary trivalent base with the standard integral vertex triples, a single edge between opposite types leaves a circle of normalized candidate lattices. A second such edge at the same vertex eliminates the entire ambiguity. We classify the surviving parameters even when this second edge is absent.

## Reusable core & next barrier

* In the incidence graph of the affine sphere, cross two facets through two different lattice points. With the first facet fixed, the difference of the points gives the image vector of a transvection. A smooth corner with its first lattice steps supplies every elementary matrix **in one based lattice**.
* For trivalent discriminants one can work without a toric atlas. At a mixed edge with meridian $I+N$, test just the lattices $(I+tN)\Lambda$, $t\in\mathbb R/\mathbb Z$, after normalizing covolume. The wedge and primitivity tests below give a finite calculation unless the ambiguity is a full circle.
* The results concern the regular local system and its marked peripheral monodromy. Passing from an invariant sublattice to a map of compactified singular fibrations requires extension data at the discriminant. Comparing an actual collapsing metric with a specific affine atlas also requires an identification of their real flat bundles. The general special Lagrangian fibration problem for compact Calabi–Yau threefolds remains open.

## A smooth corner generates full holonomy

Use the affine sphere of Haase–Zharkov I, §2, for a reflexive polytope $P$ of dimension $n+1$, $n\ge2$, and its polar. Take their central coherent triangulations and write $B_0=\Sigma\setminus D$. Let $L$ denote the ambient lattice of $P$. The chart at a polar vertex $v$ has tangent lattice $H_v=\ker(v:L\to\mathbb Z)$. The chart at a triangulation vertex $w$ on $P$ has tangent lattice $L/\mathbb Zw$. The transition on their overlap is the natural projection and the overlap exists exactly when $v(w)=1$. We count embedded lattices in a fixed real local system. A positive scalar multiple gives the same homothety class.

**Smooth-corner theorem.** Suppose $P$ has a simple vertex $z$ whose primitive outgoing edge directions $b_0,\ldots,b_n$ form a basis of $L$. Index its incident facets so that the $j$-th facet omits the $j$-th direction. It suffices that $z+b_i$ for $1\le i\le n$ occur as vertices of the boundary triangulation of $P$. Then the image of the linear holonomy on $B_0$ is $\mathrm{SL}(n,\mathbb Z)$ in an integral basis. The conclusion holds for the dual affine structure as well. In particular, using all boundary lattice points suffices whenever either polar partner has a smooth vertex.

**Proof.** Write $v_0,\ldots,v_n$ for the primitive incident facet normals, with $v_j(z)=1$. Since the directions form a lattice basis, $v_j(b_i)=-\delta_{ji}$. Use the chart of $v_0$ as a common base, with basis $b_1,\ldots,b_n$. For $1\le i\ne j\le n$ take the four successive transitions
$$
 v_0\longrightarrow z\longrightarrow v_j\longrightarrow z+b_i
 \longrightarrow v_0 .
$$
All four incidences have pairing one. The charts and their intersections are path connected, so these transitions give a loop based at any fixed point of the first chart. Lifting the class of $x\in H_{v_0}$ modulo $z$ to $H_{v_j}$ gives $y=x-v_j(x)z$. Lifting its class modulo $z+b_i$ back to $H_{v_0}$ gives $x+v_j(x)b_i$. Thus the image contains $I-E_{ij}$ for every ordered pair. Their inverses supply the elementary integral row additions, which generate $\mathrm{SL}(n,\mathbb Z)$ by Euclidean elimination. Integral transport on the oriented regular base has determinant one. Inverse transpose on the dual lattice preserves the full group. ∎

**Lattice consequence.** Every invariant real full lattice is $r\mathbb Z^n$ in this basis for some $r>0$, even without an initial commensurability hypothesis. Indeed, if $x$ belongs to such a lattice $M$, applying $E_{ij}=(I+E_{ij})-I$ puts $x_j e_i$ in $M$. Applying $E_{ji}$ puts $x_j e_j$ there as well. Hence $M$ is a direct sum of its coordinate-axis subgroups, which coincide as subgroups of $\mathbb R$ by the same elementary operations. Discreteness and full rank give $r\mathbb Z$ on each axis.

**Affine quintic.** Matessi's §2.4 uses the simplex $x_i\ge-1,\ \sum_{i=1}^4x_i\le1$, its facet interiors, and quotient charts at integral points of two-faces. At $z=(-1,-1,-1,-1)$ the four directions are the coordinate vectors. Each of the points required in the proof lies on the relevant common two-face and its quotient chart meets both facet interiors. The six loops therefore work directly in this model and in the dual period system. This is linear holonomy on the three-dimensional regular base.

**A coarse simplex.** Keep the same simplex in ambient dimension $n+1$, using $n+2$ as its edge length, and take the boundary triangulations consisting of the original simplicial faces on both sides (cone to the origin). These central coherent triangulations come from lifting the origin to height $-1$, the original vertices to height zero and all remaining configuration points to height one. They define their own discriminant and regular base. All vertices $w$ of $P$ are congruent to $z$ modulo $n+2$. Modulo $n+2$, passage through any quotient chart therefore uses the same quotient $L/(\mathbb Z z+(n+2)L)$. Projection identifies each facet chart lattice modulo $n+2$ with this fixed module, since $v(w)=1$ for an incident $w$. These identifications trivialize the entire reduced local system. The integral image lies in the principal congruence subgroup of level $n+2$. Thus the refinement hypothesis has arithmetic content even for the same reflexive simplex.

## Minimum base change for a prescribed torus isogeny

Let a connected regular base have period local system $\Lambda$ of rank $n\ge2$ with full integral special linear holonomy. An embedded finite-index lattice $K\subset\Lambda_b$ gives a fiberwise isogeny $V/K\to V/\Lambda_b$ at $b$, where $V=\Lambda_b\otimes\mathbb R$. We ask for the least degree of a connected cover of the regular base on which $K$ extends to a sub-local system. This classifies the linear data, and gives an actual isogeny of the associated torus group bundles. We use ordinary covering theory on the manifolds $B_0$.

**Base-change degree theorem.** Write $s_1\mid\cdots\mid s_n$ for the positive Smith factors of $K$. For a prime $p$, put $a_i=\nu_p(s_i)$, let $m_1,\ldots,m_k$ be the multiplicities of the distinct exponents in increasing order, and let $F_p(m_1,\ldots,m_k)$ count flags in $\mathbb F_p^n$ with consecutive quotient dimensions $m_1,\ldots,m_k$. Then the least degree is
$$
 \prod_{p\mid s_n}
 F_p(m_1,\ldots,m_k)\,
 p^{\sum_{i<j}\max(a_j-a_i-1,0)} . \tag{1}
$$
It divides the degree of every finite connected cover carrying $K$. The minimum over all nonscalar Smith types is $2^n-1$, realized by pulling back a line or hyperplane modulo two.

**Proof.** The covering subgroup must lie in the preimage of the stabilizer of $K$. That preimage itself gives a connected cover, with degree the orbit size. Smith normal form makes all lattices of the given type a single orbit even for the special linear group: a sign change preserving a diagonal lattice corrects determinant $-1$. Thus it is enough to count lattices of that type. They contain $s_n\mathbb Z^n$. The Chinese remainder theorem identifies their set with the product of the corresponding sets over $R=\mathbb Z/p^{a_n}\mathbb Z$. For $a_n>0$, invertible matrices over $R$ act transitively there by elementary divisor reduction (equivalently by Smith reduction of the preimage in $\mathbb Z^n$).

An invertible matrix $g$ preserves the diagonal submodule precisely when $p^{a_i-a_j}\mid g_{ij}$ for $a_i>a_j$. These conditions give inclusion, which is equality by cardinality. Modulo $p$ its stabilizer is block upper triangular and the index is the flag count $F_p$. Every invertible residue matrix has equally many lifts, with its higher entry digits free. Each required lower entry costs a further factor $p^{a_i-a_j-1}$ after its zero first digit. This proves (1), including types with a common scalar factor.

For a nonconstant exponent list the partial flag projects onto the Grassmannian of some dimension $1\le d<n$, whose size is the Gaussian binomial ${n\brack d}_p$. The ratio of consecutive Gaussian binomials is $(p^{n-d}-1)/(p^{d+1}-1)$, so symmetry gives the lower bound ${n\brack1}_p=(p^n-1)/(p-1)\ge2^n-1$. Either subspace of extremal dimension over $\mathbb F_2$ gives a single flag step and exponent gap one. ∎

For the affine quintic the first degree is seven. The two actions are on nonzero two-torsion vectors and on nonzero two-torsion covectors. A primitive edge transvection fixes the three nonzero vectors of its kernel modulo two and exchanges the remaining four in pairs. This recovers the action on the seven nonzero sheets over the regular base in the untwisted real-locus picture and explains its minimality for the lattice problem. [Argüz–Prince, Lemma 3.2 and Example A.1](https://arxiv.org/pdf/1908.06685)

## Trivalent bases without a toric presentation

Let $V$ be a real rank-three local system on a connected graph complement $B_0$ with a reference invariant full lattice $\Lambda$. Assume the graph is finite and trivalent at its interior vertices, every marked edge meets a vertex, and the holonomy group has a finite generating set. Edges may end at the boundary of the base without a marked vertex there. Mark the peripheral triples with compatible paths along each edge, so its meridian at either end is identified up to inversion. Require the following integral forms in $\Lambda$, up to simultaneous basis change and choices of meridians:

* At an **image vertex** the three differences from the identity are $w f_1,w f_2,-w(f_1+f_2)$, with $w$ primitive and $f_1,f_2$ a basis of its integral annihilator.
* At a **covector vertex** use the dual form, with a common primitive covector and image vectors giving a basis of its integral kernel.

Here $w f$ acts by $x\mapsto f(x)w$. These are the two Gross trivalent triples on first homology, interchanged on passage to the dual. A second lattice is *admissible* if it is invariant and has the same full integral forms at the marked vertices. Standardness is simultaneous for the whole triple.

**Mixed-edge classification.** Fix an edge joining opposite types, with oriented meridian $I+N$, $N=u v$ for a primitive vector and covector, $v(u)=0$. Transport both triples to one base point along the edge. Normalize the covolume of a proposed lattice to that of $\Lambda$. Every admissible lattice has the form
$$
 M_t=(I+tN)\Lambda,\qquad t\in\mathbb R/\mathbb Z,
 \tag{2}
$$
with unique parameter. Both endpoint triples are standard for every parameter. Choose paths transporting each other marked vertex to the base point. Write $w$ for each transported common primitive image direction and $\eta$ for each transported common primitive covector. Exactly the following parameters survive:

1. For every holonomy generator $g$, $(I-tN)g(I+tN)$ has integral entries in $\Lambda$.
2. At each image vertex, $t(u\wedge w)\in\bigwedge^2\Lambda$ and $(I-tN)w$ is primitive integral in $\Lambda$.
3. At each covector vertex, $t(v\wedge\eta)\in\bigwedge^2\Lambda^*$ and $(I+tN^*)\eta$ is primitive integral in $\Lambda^*$, where $N^*\eta=\eta(u)v$.

**Proof.** At an image vertex let $\pi$ project along $\mathbb R w$. If the triple is standard in a lattice $M$, the common image line meets it in $\mathbb Z r w$ for some $r>0$. The two covectors induced by the first two differences, when $r w$ is used as generator, are $f_1/r,f_2/r$, and these form a basis of the dual of $\pi(M)$. Thus $\pi(M)=r\pi(\Lambda)$. These intersection and projection equalities also suffice for standardness. Multiplying their relative covolumes gives $r^3$, so covolume normalization forces $r=1$. The covector version follows by duality. In particular, at a normalized covector vertex with common $v$ we have $M\cap\ker v=\Lambda\cap\ker v$ and $v(M)=\mathbb Z$. This follows by dualizing the projection and intersection equalities for $M^*$.

At the chosen edge pick a basis $u,e,h$ of $\Lambda$ with $\ker v$ spanned by $u,e$ and $v(h)=1$. The covector endpoint fixes the first two basis vectors as a basis for $M\cap\ker v$. Projection along $u$ at the image endpoint supplies a lift $h+t u$ in $M$. These three vectors generate $M$, and changing the lift changes $t$ by an integer. Conversely the resulting lattice has the required intersection and projection at both ends. The loop test is precisely invariance, since the determinant has absolute value one.

At another image vertex, $\pi(M_t)\subseteq\pi(\Lambda)$ is equivalent to $\pi(tu)\in\pi(\Lambda)$, because $v(\Lambda)=\mathbb Z$. In a basis starting with $w$, this is the wedge test. The primitive-vector test says $M_t\cap\mathbb Rw=\mathbb Zw$. With equal covolumes, projection inclusion then has index one, proving standardness. Apply the same argument to $M_t^*=(I-tN^*)\Lambda^*$ for the covector test. After the loop test, changing a transport path preserves the decision. ∎

**Finite set or full circle.** Form all the exterior products from the vertex tests together with $u\wedge gu$ and $v\wedge g^{-T}v$ for the loop generators. Let $h$ be the gcd of their coordinates in integral bases, with value zero if all vanish. If $h>0$, all admissible parameters lie in $(1/h)\mathbb Z/\mathbb Z$, with the exact subset given by the three tests. Indeed, $\Lambda+M_t=\Lambda+\mathbb Z t u$. Invariance implies $tgu\in\Lambda+\mathbb R u$, giving the loop wedge condition. Apply this also to the dual. If $h=0$, all vertex directions align with the reference ones and each $g$ sends $N$ by conjugation to $N$ or $-N$. In the first case for all generators the full circle survives. If any sign is negative, the surviving parameters are exactly $0,1/2$, by uniqueness in (2).

If two mixed edges are incident at one image vertex, the covectors at their other ends are two of $f_1,f_2,-f_1-f_2$, up to signs. Any such pair spans the annihilator integrally, so its wedge is primitive. Use the first edge as reference and transport along the second for the other test, even if it revisits the same vertex. Its primitive wedge forces $t=0$ modulo one. The dual argument works at a covector vertex. One such configuration anywhere forces every admissible lattice on the connected regular base to be homothetic to $\Lambda$. For an embedded admissible sublattice in the general mixed-edge case the scale $s$ is a positive integer by intersection with $\mathbb R u$. Its index is $s^3$, and its possibilities at that index are exactly the surviving parameters with $st\in\mathbb Z$.

**Sharpness at the level of local systems.** Take $N=E_{13}$. Use the common image $e_1$ with rows $e_3^*,e_2^*$ at one vertex, and the common row $e_3^*$ with columns $-e_1,e_2$ at the other. Complete each triple by the negative sum of its first two differences. The shared meridians are inverse. These are peripheral data on the complement of a planar unknotted tree in a ball with these two trivalent vertices and four boundary leaves. For instance, a diagram without crossings gives the edge meridians with only the two vertex product relations by van Kampen. All these monodromies commute with $N$, so the full circle occurs. Attach a free loop to the representation by taking the interior connected sum of the base away from the tree with $S^1\times S^2$. Prescribe $g=I+mE_{21}$ on its generator for any $m\ge1$. In the loop test the conjugate is $g+mtE_{23}$, hence exactly the $m$-torsion parameters survive. These examples concern torus local systems with the indicated peripheral triples.

In fact, for each prime $p$ **every subset of the $p$-torsion circle containing zero** occurs in this category. Start with $m=p$. For each unwanted residue $k$, $1\le k<p$, take a disjoint unknotted tripod with common primitive image $w_k=k e_1+p e_3$ and any integral basis of its annihilator as the first two rows. Join its ball to the existing base along a boundary disk disjoint from the trees. Van Kampen gives the free product, so these triples impose independent conditions. For $t=j/p$ the wedge condition holds and $(I-tN)w_k=(k-j)e_1+p e_3$ is primitive exactly when $j\ne k$ modulo $p$. When the vertex condition holds its meridians preserve $M_t$, and they generate the extra tripod holonomy. This removes precisely the chosen residues and shows that the finite answer need not be a subgroup.

Individual primitive meridians carry less information. In the lattice spanned by $e_1,e_2+e_3,3e_3$, the image vertex with rows $e_2^*,e_3^*,-e_2^*-e_3^*$ has three primitive transvections: on the last two generators their unsigned rows are $(1,0),(1,3),(2,3)$. The first two span an index-three sublattice of the annihilator. This is why the full integral vertex assumption enters the reconstruction.

## Evidence

The source comparison, blind derivations, referee verdict and verifier coverage are in [the audit](audit.md). The [opening](opening-prior-work.md) and [final](prior-work.md) prior-art records preserve the live search output.
