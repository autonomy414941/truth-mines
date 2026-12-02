# Upper bound on the density of regular tetrahedron packings

The upper density of every packing of congruent regular tetrahedra in three dimensions is at most $1-10^{-12}$. The result allows arbitrary rotations. The proof combines a bound on the volume left uncovered in a ball centred on a tetrahedron edge with an integral over edge segments.

Gravel, Elser and Kallus proved a bound of $1-2.6\ldots\times10^{-25}$ by counting balls centred on edges. A public draft by SwittensSwittonio gives an unrefereed bound of $1-4.501166\times10^{-15}$ and points out a step in the proof of the original one-wedge estimate where a translation can increase the edge distance. We use the draft's cap volume and wedge surface bounds (Sections 2 and 3), cap replacement (Section 4), and induction by body and edge distances (Section 6). The surface bounds at a vertex and at an edge centre follow the draft's counting arguments (Section 8). [Gravel, Elser and Kallus](https://doi.org/10.1007/s00454-010-9304-x), [SwittensSwittonio's draft at its submitted revision](https://github.com/elder-plinius/V3R1T4S/blob/2a4fa0b2e3f964d7322243a787dbfa57ecc22344/known-knowns/regular-tetrahedra-densest-packing/2026-10-31-swittensswittonio-aea8ecb2/object/REDUCTION_FULL.md).

The volume estimate below combines measurements at several radii. It cancels the offset terms in the wedge volumes to first order for up to three wedges and through fourth order for four or five wedges. The resulting local bound applies to a finite family of any size. The global step uses a continuous edge count and an elementary distance bound for tetrahedron faces. [Continuous edge count in We-Solve #906](https://github.com/We-Solve/research/issues/906).

Run the certificate with Python and [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/).

```sh
uv run --no-project --with python-flint==0.9.0 python -B experiments/tetrahedron-packing-density/verify.py
```

The verifier uses 128-bit Arb ball arithmetic for the finite inequalities below. All input constants are rational. With `--local-gap 1.6e-9` the verifier rejects the stronger local bound. With `--local-gap 1.4e-9` it accepts the local inequalities and rejects the final density target.

## Local configurations

Write $B_s$ for the ball of radius $s$ about the origin. The dihedral angle is $\theta=\arccos(1/3)$. Set
$$
\kappa=1/3,qquad \sigma=\sqrt{1-\kappa^2},qquad \alpha=\theta/(2\pi).
$$
A wedge is the intersection of two half-spaces $n_i\cdot x\le a_i$ with unit normals satisfying $n_1\cdot n_2=-\kappa$. A cap is a single half-space restricted to the ball. A wedge centred on the origin has $a_1=a_2=0$ and occupies fraction $\alpha$ of the volume and surface of every concentric ball. The configurations in this proof are finite and have disjoint interiors in $B_1$. Each contains a centred wedge $W_0$, so the origin is outside the interior of every other object.

The class $\mathcal K(c,w)$ has $c$ slots for caps and $w$ slots for wedges including $W_0$. A cap can occupy a wedge slot, and any slot other than $W_0$ may be empty. A bound $\rho(c,w)$ below means a lower bound on the minimum uncovered volume fraction over this class. The empty slot has infinite distance from the origin. We use two distances for noncentral objects. The body distance $\delta$ is the distance to the object in $B_1$. The edge distance $e$ for a wedge is the distance to the intersection of its two bounding planes. A cap or an empty slot has $e=\infty$.

### Surface area

If an object meets $B_r$, for $0\le r<1$, its surface fraction on $\partial B_1$ is at least
$$
A(r)=\frac{1}{\pi}\left[
 \arctan\sqrt{\frac{1-r^2}{2}}
 -\frac{r}{\sqrt3}\arccos\frac{\sqrt2\,r}{\sqrt{3-r^2}}
 \right].
$$
This includes caps by taking the unused plane arbitrarily far away. To see the bound, choose a point $p$ in the intersection with $B_r$. Shift the two planes inwards to contain $p$ in their intersection. The new wedge is contained in the old object and has edge distance $e\le r$.

Project the sphere onto the disk perpendicular to the edge of the new wedge. The projected surface element is $2(1-|x|^2)^{-1/2}\,dx$. In polar coordinates based at the apex at distance $e$, a ray at angle $\varphi$ to the outward direction contributes
$$
G(e,\cos\varphi)=\sqrt{1-e^2}-e\cos\varphi\,
\arccos\frac{e\cos\varphi}{\sqrt{1-e^2+e^2\cos^2\varphi}}
$$
to the integral before the factor $1/(2\pi)$. This follows by integrating $t/\sqrt{1-e^2-2et\cos\varphi-t^2}$ from $t=0$ to the exit from the disk. For $e>0$, $G(e,z)$ decreases as $z$ increases. With $k=\sqrt{1-e^2}$ and $\psi=\arctan(ez/k)$, its derivative divided by $e$ is $-\pi/2+\psi+\sin\psi\cos\psi<0$. The minimum integral over an interval of length $\theta$ is therefore attained on $[-\theta/2,\theta/2]$, since that interval contains the largest values of $\cos\varphi$. For $e=0$ all directions give the same integral.

For the integral over the minimizing interval, put $\Phi=\theta/2$. Integration by parts on $[0,\Phi]$ gives
$$
\int_0^\Phi G(e,\cos\varphi)\,d\varphi
=\arctan(k\tan\Phi)-e\sin\Phi\arccos\frac{e\cos\Phi}{\sqrt{1-e^2\sin^2\Phi}}.
$$
Indeed the derivative of the arccosine in the integral is $ke\sin\varphi/(1-e^2\sin^2\varphi)$, and the resulting integral of $1/(1-e^2\sin^2\varphi)$ has antiderivative $\arctan(k\tan\varphi)/k$ on this interval. Substituting $\sin\Phi=1/\sqrt3$ yields $A(e)$. Wedges opening directly away are nested as $e$ increases, so $A(e)\ge A(r)$. We use the lower bound zero for $r\ge1$.

The surface fractions of the objects sum to at most one. Any overlap of traces outside the bounding circles gives an overlap of interiors just inside the sphere. The bounding circles have zero area.

### Caps and restrictions to smaller balls

A cap at body distance $r$, for $0\le r<1$, has surface fraction $(1-r)/2$ and volume fraction $(1-r)^2(2+r)/4$. Any noncentral object has volume at most $1/2$, since it is contained in a half-space excluding the origin from its interior.

All caps together have volume fraction at most $F=1-\alpha-\sigma/(2\pi)$ in the presence of $W_0$. To prove this, slice perpendicular to the edge of $W_0$. Its slice occupies an angle $\theta$ at the disk centre. The caps slice to circular segments that exclude the centre of the disk from their interiors, since the centre lies on the edge of the centred wedge. A segment whose circular arc subtends angle $2t$, with $0\le t\le\pi/2$, occupies fraction $(t-\sin t\cos t)/\pi$ of the slice. The arc half-angles sum to at most $\pi-\theta/2$, by disjointness. The segment fraction is increasing and convex in $t$. Transfer budget to the largest half-angle until it reaches its cap or all other half-angles vanish, and then repeat for the remainder. The maximum is attained with half-angles $\pi/2$ and $\pi/2-\theta/2$, giving $F$. This also bounds slices with at most one cap. Integrating gives the volume estimate. The starting bounds are
$$
\rho(0,1)=1-\alpha,\quad
\rho(1,1)=\rho(0,2)=1/2-\alpha,\quad
\rho(c,1)=\sigma/(2\pi)\quad(c\ge2).
$$

Let $0<s\le1$, and restrict a configuration to $B_s$. In the restricted ball we may replace all wedges whose edges miss the open ball by caps, allowing some objects to be discarded. The resulting union covers the original union up to sets of volume zero and has disjoint interiors. Here are the replacement details.

- Ignore objects with empty interiors in $B_s$. If a wedge edge misses the open ball, the two plane sections are disjoint. If at most one plane cuts the open ball, the trace is a cap. If both cut it, they divide the open ball into two end caps and a region between them. This follows by placing each disk on one side of the other plane. The two end caps are disjoint, since a segment joining a point in one to the opposite disk would otherwise cross both planes before reaching that disk. A wedge trace in this partition is empty, an end cap, or the middle region.
- For a middle region, the origin is in the closure of one of the end caps. The opposite end cap is the part beyond a plane with positive offset from the origin. Enlarge the wedge trace by adding that far cap. Any other object whose interior meets the far cap lies entirely in its closure inside the ball. Its convex interior could otherwise cross the plane into the middle region, which would contradict disjointness.
- Two far caps with overlapping interiors are nested. On a ray from the origin to a point in the overlap, the middle regions give disjoint intervals terminating at entry into the respective far caps. The later middle region meets the earlier far cap and is contained within it by the preceding argument. Every ray to a point of the later far cap crosses the later middle region before reaching it. Once such a ray enters the earlier far cap it stays inside. This proves nesting, and the inclusion is strict since the earlier far cap also contains the later middle region.
- Discard each object contained in the closure of another middle region's far cap, and perform the enlargement on the surviving middle regions. Strict nesting gives a surviving enlargement covering any discarded object. Distinct surviving enlargements have no overlapping interiors by the containment rule. The centred wedge survives since the closure of each far cap misses the origin.

It follows that a local lower bound for the smaller configuration, after rescaling, gives a lower bound $s^3\rho(c',w')$ on the uncovered volume fraction in $B_1$. The smaller configuration has at most the number of original objects meeting the open ball. Its wedge slots are needed only for $W_0$ and the original wedges with $e<s$. This conclusion also holds if some planes or edges are tangent, since the argument uses the open ball and the boundary has volume zero.

### Induction by body distances

If the uncovered fraction is less than a proposed bound $T$, the $i$-th noncentral object in increasing order of body distance must satisfy
$$
\min(\delta_i,1)^3\rho(c_i,w_i)<T,
$$
where $c_i,w_i$ count the cap and wedge slots strictly before it, including $W_0$. A ball of radius $\min(\delta_i,1)$ contains only that prefix in its interior. The bound holds for distance zero as well. Ties can be ordered arbitrarily and empty slots placed last.

For each possible order of cap and wedge slots the verifier takes upper bounds $r_i$ on $(T/\rho(c_i,w_i))^{1/3}$. A contradiction follows if the surface lower bounds at $r_i$, together with $W_0$, sum to more than one, or if the cap volume lower bounds sum to more than $F$. If $r_i\ge1$ we use a lower bound of zero. A cap in a wedge slot uses the general wedge surface lower bound.

For a family with no explicit cap slots and arbitrarily many objects, apply the test to its first five noncentral objects by body distance. Each prefix then has at most five objects including $W_0$. If there are fewer than five objects, append empty slots. This proves the bound for every finite wedge family using just the calculation for $\rho(0,6)$.

### Induction by edge distances

For $k=0,\ldots,w-2$, let $e_{k+1}$ be the $(k+1)$-th edge distance among the noncentral wedge slots, in increasing order. Restricting the packing to radius $\min(e_{k+1},1)$ gives
$$
\min(e_{k+1},1)^3\rho(c+w-1-k,1+k)<T
$$
under the assumption of uncovered fraction less than $T$. The smaller ball has at most $k$ noncentral wedges with edges inside. It can accommodate all other objects as caps. A zero edge distance gives the inequality directly.

In every use of this test the verifier obtains an upper bound $E_{k+1}$ on the cube root of the quotient in this inequality, strictly below the smallest test radius. Thus every wedge slot holds a genuine wedge with an edge within all test balls.

For the next two tests let $V(p)$ be the occupied fraction of $B_{1/p}$ for $p\ge1$. Then
$$
1-Tp^3\le V(p)\le1.
$$
It is a sum of the fractions of individual objects with their original offsets multiplied by $p$ and restricted to $B_1$. For each individual object the offset formula also defines its fraction at $p=0$. A wedge has value $\alpha$ at zero. A cap has value $1/2$ there. The packing property is used only for $p\ge1$.

### Two radii

Let $f(p)$ be the fraction of a wedge with edge distance $e$ and plane offsets $pa_i$. Put $b_i=(a_j+\kappa a_i)/\sigma$ for $j\ne i$. The Gram matrix of the two normals gives $a_i^2+b_i^2=e^2$. For $pe<1$, moving a bounding plane while keeping the other fixed gives the area of a circular segment. Thus
$$
f'(p)=\frac{3}{4\pi}\sum_i a_i(1-p^2a_i^2)C(y_i),\qquad
y_i=\frac{p b_i}{\sqrt{1-p^2a_i^2}},\quad
C(y)=\pi/2+\arcsin y+y\sqrt{1-y^2}.
$$
Differentiation and $C'(y)=2\sqrt{1-y^2}$ give
$$
f''(p)=\frac{3}{2\pi}\sum_i\left[-p a_i^3 C(y_i)
 +a_i b_i\frac{\sqrt{1-p^2e^2}}{1-p^2a_i^2}\right].
$$
For $0\le p\le L=21/20$, put $x=Le<1$. The fraction multiplying $a_i b_i$ differs from one by at most $1/\sqrt{1-x^2}-1$. The inequality $\sum_i a_i b_i\ge-\sigma e^2$ follows from
$$
\sigma\sum_i a_i b_i+\sigma^2 e^2=(1+\kappa)(a_1+a_2)^2.
$$
Also $\sum_i |a_i b_i|\le2 e^2$. At most one $a_i$ is positive. Since $|y_i|\le pe$ and $C(y_i)\le\pi/2+2pe$, this bounds the negative cubic term. This gives
$$
f''(p)\ge-M(e),\qquad
M(e)=\frac{3 e^2}{2\pi}\left[\sigma+2\left(\frac1{\sqrt{1-x^2}}-1\right)+x(\pi/2+2x)\right].
$$
All terms in this upper bound on the negative curvature are nondecreasing in $e$. The function $f(p)+M(e)p^2/2$ is convex, so
$$
\frac{L f(1)-f(L)}{L-1}\le f(0)+\frac{L}{2}M(e).
$$
The volume fraction of a cap at distance $\delta$ is convex in $p$. It is $1/2-3p\delta/4+(p\delta)^3/4$ until $p\delta=1$, where the derivative is zero, and fraction zero thereafter. It contributes at most $1/2$ to the same linear combination. Empty cap slots contribute zero. We obtain a contradiction if
$$
1-\frac{L}{L-1}T>w\alpha+c/2+\frac{L}{2}\sum_k M(E_k).
$$

### Five radii

Use $p_j=1,11/10,6/5,13/10,7/5$ and the Lagrange weights
$$
\beta_j=\prod_{i\ne j}\frac{p_i}{p_i-p_j}.
$$
Then $\sum\beta_j=1$ and $\sum\beta_jp_j^k=0$ for $k=1,2,3,4$. We apply the combination only to configurations with wedge slots and no other cap slots. Under the edge distance bounds, all the slots hold wedges.

For $e>0$ normalize the offsets by $e$, writing $A_i=a_i/e$, $B_i=b_i/e$, and take $z=pe$. Then $A_i^2+B_i^2=1$, and the derivative of $f(z/e)$ with respect to $z$ is the formula for $f'$ above with $p,a_i,b_i$ replaced by $z,A_i,B_i$. The $\pi/2$ term in $C$ contributes only degrees one and three to $f(z/e)$. The other terms contribute only even degrees. To bound their coefficients, use
$$
\frac{d}{dz}\arcsin\frac{zB_i}{\sqrt{1-A_i^2z^2}}
=\frac{B_i}{(1-A_i^2z^2)\sqrt{1-z^2}}.
$$
If $l_j=\binom{2j}{j}/4^j$ and $L_{i,j}=\sum_{h=0}^j A_i^{2h}l_{j-h}$, the $z^{2j+1}$ coefficient in the product of $1-A_i^2z^2$ with the arcsine is $B_i[L_{i,j}/(2j+1)-A_i^2L_{i,j-1}/(2j-1)]$ for $j\ge1$. The other term in $C$, multiplied by $1-A_i^2z^2$, is $z B_i\sqrt{1-z^2}$. Adding its coefficient $-B_i l_j/(2j-1)$ leaves $-2 B_i L_{i,j}/[(2j+1)(2j-1)]$.

It follows by integration that for $j\ge2$ the absolute value of the $z^{2j+2}$ coefficient of $f(z/e)$ is at most
$$
\frac{3}{2\pi}\frac{l_j}{(2j+2)(2j-1)}\le\frac{1}{32\pi}.
$$
Here $\sum_i|A_iB_i|\le1$ and $L_{i,j}\le\sum_{h=0}^j l_h=(2j+1)l_j$. All the series converge for $|z|<1$, which includes the test radii by the edge distance bound. The case $e=0$ gives the constant fraction $\alpha$ directly.

Multiplication by the common denominator gives the interpolation identity
$$
\sum_j\frac{\beta_j}{1-p_j z}
 =1+\frac{z^5\prod_j p_j}{\prod_j(1-p_j z)}.
$$
The coefficients beyond the constant on the right are nonnegative. Taking the even part and using the coefficient bound gives
$$
\left|\sum_j\beta_j f(p_j)-\alpha\right|\le
D(e):=\frac{e^5\prod_jp_j}{64\pi}
\left[\frac{1}{\prod_j(1-p_j e)}-\frac{1}{\prod_j(1+p_j e)}\right].
$$
The nonnegative series also shows that $D(e)$ is nondecreasing. Since $1-Tp_j^3\le V(p_j)\le1$, the contradiction test is
$$
1-T\sum_{j:\,\beta_j>0}\beta_jp_j^3>w\alpha+\sum_k D(E_k).
$$

### Verified local bounds

The verifier checks these values in order. For each, it rounds the distance bounds upwards and checks the strict comparison with Arb.

| Cap slots | Wedge slots | Lower bound | Test |
| ---: | ---: | ---: | --- |
| 1 | 2 | 0.00349 | Two radii |
| 0 | 3 | 0.00093 | Two radii |
| 2 | 2 | 0.00073 | Body distances |
| 1 | 3 | 0.00000333 | Body distances |
| 0 | 4 | 0.00000058 | Five radii |
| 3 | 2 | 0.00073 | Body distances |
| 2 | 3 | 0.00000330 | Body distances |
| 1 | 4 | 0.000000088 | Body distances |
| 0 | 5 | 0.00000000935 | Five radii |
| 0 | 6 | 0.00000000145 | Body distances |

The last row gives a lower bound $T_*=1.45\times10^{-9}$ for all finite wedge families with a centred wedge.

## Global density

Scale the tetrahedra to edge length one. Restrict each edge to points at distance at least $d=39/250$ from its endpoints. Use balls of radius $u=27/2500$, and put $v=3u$. An edge point $p$ is good if its distance from every tetrahedron vertex exceeds $v$.

If the open ball about $p$ of radius $u$ meets three face triangles of a tetrahedron, then $p$ lies within $u$ of their planes. The three planes meet at a vertex $q$. Their outward unit normals have Gram matrix $G=(4I-J)/3$, where $J$ is the three by three all-ones matrix. If $h$ is the vector of signed plane distances then
$$
|p-q|^2=h^{\mathsf T}G^{-1}h=\tfrac34\left(\sum_i h_i^2+(\sum_i h_i)^2\right)\le9u^2.
$$
A good point rules this out. A tetrahedron whose trace on the open ball has nonempty interior is cut out there by the half-spaces of the face triangles meeting the ball. Indeed, a segment from a point of the tetrahedron interior to any point satisfying those half-space constraints could only leave the tetrahedron through a face triangle in the ball. This would violate one of the retained constraints. At a good point there are at most two such faces for each tetrahedron. The particular tetrahedron providing the edge gives a centred wedge on the larger ball of radius $R=\sqrt{2/3}\,d$, because both opposite planes are at distance at least $\sqrt{2/3}\,d$ from the centre. Thus $B(p,u)$ contains uncovered volume at least $T_* (4\pi/3)u^3$.

At a vertex $q$ of any tetrahedron, consider the other tetrahedra with a restricted edge point within distance $v$ of $q$. Their traces on $B(q,R-v)$ are wedges, since each such edge point is the centre of a wedge in a ball of radius $R$. They meet $B(q,v)$. The tetrahedron of $q$ contributes surface fraction $\Omega=(3\theta-\pi)/(4\pi)$ on $B(q,R-v)$, by the spherical excess of its vertex triangle. The verified inequality
$$
\Omega+9 A(v/(R-v))>1
$$
bounds the number of other tetrahedra by eight. For each, $B(q,v)$ meets at most one restricted edge, since $d>2v$ and opposite edges are $1/\sqrt 2>2v$ apart. Points at distances $a,b\ge d$ along adjacent edges are at squared distance $a^2+b^2-ab=(a-b)^2+ab\ge d^2$. Each such intersection has length at most $2v$. The tetrahedron of $q$ has no restricted edge point within distance $v$ of $q$. Its incident restricted edges start at distance $d>v$, and each nonincident edge is at distance $\sqrt3/2>v$. Thus after summing over vertices the good edge length per tetrahedron is bounded below on average by $g=6(1-2d)-8\cdot8v>0$, up to boundary effects.

For the overlap count, fix a point $x$ inside balls of radius $u$ from several good points. Choose one such centre $p$. All contributing centres are within $2u$ of $p$. Two distinct edges of one tetrahedron cannot contribute, by the same edge-separation estimate. Every contributing tetrahedron gives a wedge in $B(p,R-2u)$. It contains a point of $B(p,2u)$, and the tetrahedron of $p$ gives a centred wedge. The verified inequality
$$
\alpha+6 A(2u/(R-2u))>1
$$
bounds the number of distinct contributing tetrahedra by six. Each corresponding edge contributes length at most $2u$ inside $B(x,u)$. The total length of centres giving a ball containing $x$ is at most $12u$.

To make the averaging precise, take a cube of side $L$ and use good centres on tetrahedra contained in the concentric cube of side $L-2$. Their balls are inside the larger cube. The number $N$ of these tetrahedra differs by $O(L^2)$ from the number meeting the larger cube, since each excluded tetrahedron lies in a boundary shell of bounded width and has fixed positive volume. The same boundary count covers vertices outside the cube that can exclude centres. Therefore the good length is at least $gN-O(L^2)$. The integral over this length of uncovered ball volume is at least $T_* (4\pi/3)u^3(gN-O(L^2))$. By the overlap bound and Fubini it is at most $12u$ times the uncovered volume in the cube. The packed volume is at most $N/(6\sqrt2)+O(L^2)$, because $1/(6\sqrt2)$ is the volume of one tetrahedron.

The total volume is therefore at least $1+b$ times the packed volume, up to an additive $O(L^2)$, where
$$
b=\frac{T_* (4\pi/3)u^3 g}{12u/(6\sqrt2)}.
$$
The constants in the boundary count are uniform over cube locations. Taking $L\to\infty$ bounds the upper density by $1/(1+b)$. The verifier checks $b/(1+b)>10^{-12}$.
