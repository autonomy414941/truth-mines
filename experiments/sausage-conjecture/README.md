# The sausage conjecture in dimension 33 and higher

Let $C$ be a nonempty finite subset of $\mathbb R^d$ with pairwise distances at least two. Let $B^d$ be the unit ball and $\kappa_d$ its volume. For every $d\ge33$,
$$
 \operatorname{vol}_d(\operatorname{conv}C+B^d)
 \ \ge\ 2(|C|-1)\kappa_{d-1}+\kappa_d.
$$
Equally spaced collinear centers attain the bound. We use the geometric reductions of Betke and Henk, who proved the result for $d\ge42$. We integrate their Rogers-simplex angular bound over the entire transverse ball, include the origin sector of the three-ray cell, and group the shape and radial cutoff by the same angle interval. The check in dimension 33 combines shellwise Rogers bounds with a transverse profile that extends to the unit sphere. [Betke–Henk, *Finite Packings of Spheres*, §§2–5](https://doi.org/10.1007/PL00009341).

The dimension-33 extension is an independent improvement to this certificate. It makes no world-record claim. Kalle Nikula-Gill's unrefereed November 27–30, 2026 manuscript claims the conjecture for all $d\ge5$ and provides Lean checks for some of its ingredients. On December 3 Rory Stolzenberg released a Lean proof for $d=24$, with a certificate generator for $8\le d\le41$, and announced a forthcoming proof for all $d\ge5$. [Nikula-Gill's manuscript](https://github.com/KalleNikula-Gill/math-results/blob/33dd2566f732f93bb9da36356af17d069bc9d266/results/sausage-conjecture/PROOF.md), [Stolzenberg's release](https://github.com/RoryStolzenberg/sausage-conjecture-palomar/tree/a3aa81ac6171e20aee1edb96c2100e3955acd607).

## Voronoi reduction

Partition the parallel body into its intersections with the Voronoi cells of $C$. Translate the current center to $0$ and denote its Voronoi cell by $H$ and its part of the parallel body by $D$. Then $B^d\subset H$ and $B^d\subset D$. The collinear case follows from the length of the segment between the extremes. Assume from now on that $C$ is noncollinear.

Write the other centers as positive multiples of unit vectors $y_i$. Let $\phi=\max_{i,j}\arccos|\langle y_i,y_j\rangle|$. If $\phi\ge\pi/3$ or all the inner products are nonnegative, choose $y_1,y_2$ at which this maximum is achieved. Otherwise choose an obtuse pair of maximum projective angle $\delta$ among obtuse pairs. Then $\phi/2\le\delta\le\phi$. Indeed, flip each ray as needed to make an acute angle with a fixed ray. Each pair of flipped rays makes an angle at most $2\phi<2\pi/3$, and its angle is either at most $\phi$ or at least $\pi-\phi>2\pi/3$. Thus the original obtuse pairs are exactly the pairs with opposite flip status. If a maximizing pair has the same status, pass through a ray of the other class, reverse that ray, and apply the angular triangle inequality.

Write $L=\operatorname{span}(y_1,y_2)$ and let $\alpha$ be the maximum angle of a ray to $L$. When $\alpha>0$, choose $y_3$ attaining it. Since $|\langle y_i,y_1\rangle|\ge\cos\phi$, we have $\alpha\le\phi$. The two-ray and three-ray polytopes are $T_l=\operatorname{conv}(0,2y_1,\ldots,2y_l)$ for $l=2,3$, as applicable. They lie in $\operatorname{conv}C$. For each face $F$ of $T_l$ containing $0$, integrate transverse volumes at points $w$ of $F\cap B^d$ in the normal cone $N(T_l,F)$. Each integral gives volume in $D$. The nearest-point map to $T_l$ puts the interiors of these pieces in disjoint sets. Betke–Henk use $P_l=T_l\cap H$; when $|w|<1$, clipping by $H$ has no effect on the face or its normal cone near $w$.

Call a center an endpoint if $\phi<\pi/3$ and all the inner products there are nonnegative. There are at most two endpoints by the angle sum in a triangle. It suffices to prove $\operatorname{vol}_d(D)\ge2\kappa_{d-1}$ at every other center and $\operatorname{vol}_d(D)\ge\kappa_{d-1}+\kappa_d/2$ at endpoints. The endpoint threshold is at most $2\kappa_{d-1}$ because the unit $d$-ball fits in a cylinder of length two and cross-section a unit $(d-1)$-ball.

## Transverse volume

Let $\dim F=l-m$, $D'=d-l+m$, $r=|w|<1$, and $a^2=1-r^2$. For an integer $k$ with $m\le k\le D'-2$, put
$$
 b^2=\frac{k+1-m}{k+3-m},\qquad
 W(t)=t^{D'-k-2}(1-t)^k,\qquad
 Z(t)=(a^2+b^2t^2)^{D'/2}.
$$
A lower bound on the volume fraction of the transverse unit ball retained in $H$, relative to its intersection with the normal cone, is
$$
 R_k(r)=\frac{\int_0^1 W(t)\min(1,Z(t))/Z(t)\,dt}{\int_0^1 W(t)/Z(t)\,dt}. \tag{1}
$$

Use the Rogers dissection of the transverse section inside the ambient $d$-dimensional cube of side $2\sqrt2$ centered at $0$. The cube contains each transverse sphere about $w$ of radius $s\le1$, since every point on that sphere has squared norm $|w|^2+s^2\le2$. The dissection cones from $w$ over facets that omit $w$, then recursively from the nearest point to $w$ in each facet over its subfaces. Thus each maximal simplex has vertices $w,c_1,\ldots,c_{D'}$, where $c_i$ is the closest point to $w$ in a codimension-$i$ face $G_i$ and the $G_i$ are nested. Degenerate simplices have zero volume.

In the opposite facet, take the two faces with vertices $c_1,\ldots,c_{k+1}$ and $c_{k+2},\ldots,c_{D'}$. Interpolating between a point $x$ in the first and $y$ in the second has density proportional to $W(t)$ by the simplex integration formula. Radial projection contributes the inverse $D'$-th power of the distance to $w$. The line has distance at least $a$ from $w$ since it lies in the supporting hyperplane of a facet of $H$ or of the cube. In either case its points have norm at least one. Distances are nondecreasing along the segment. Indeed, in coordinates relative to $w$ the nearest point property gives $\langle c_i,y\rangle\ge |c_i|^2$ for $i\le k+1$. Taking the convex combination for $x$ gives $\langle x,y\rangle\ge |x|^2$.

The far endpoint $y$ lies in $G_{k+2}$. If it is on the cube boundary then $|y|^2\ge2$. Otherwise the normal cone contributes at most $m$ independent equations to this face, leaving at least $q=k+2-m$ independent Voronoi equations. Their corresponding centers and $0$ are all at distance $|y|$ from $y$. For $q+1$ points with mutual distances at least two, the sum of squared distances to their mean is at least $2q$, by the pairwise distance identity. The mean minimizes that sum over all choices of reference point, so $|y|^2\ge 2q/(q+1)$. Orthogonality then gives squared distance from $w$ at least
$$
 2(k+2-m)/(k+3-m)-r^2=a^2+b^2
$$
as in (3.4) of Betke–Henk.

For $a<s<\min(1,\sqrt{a^2+b^2})$, call a direction retained if it reaches distance $s$ in the section. If the near endpoint is already at distance at least $s$, the whole interpolating segment gives retained directions. Otherwise write the distance on the segment as $\sqrt{h^2+(u+(v-u)t)^2}$ with $h\ge a$ and $0\le u<v$. The following comparison is Lemma 3.2 of Betke–Henk at degree parameter $D'-1$. First change variables to $z=u+(v-u)t$. The density is proportional to $(z-u)^{D'-k-2}(v-z)^k(h^2+z^2)^{-D'/2}$ on $[u,v]$. Decreasing either endpoint while holding the other fixed increases the mass fraction below any fixed threshold. On the common support the old density divided by the new one is increasing, and any extra support of the old density is on the right. We may therefore replace $u$ by zero and then $v$ by $\sqrt{a^2+b^2-h^2}$. Now decrease $h$ to $a$, keeping the far squared distance $a^2+b^2$ fixed. The ratio of the old squared distance to the new one decreases with $t$, so the ratio of the old density to the new one increases. The cutoff for retained directions also increases. This proves that the retained angular fraction is at least
$$
 \frac{\int_{\sqrt{s^2-a^2}/b}^1 W(t)/Z(t)\,dt}{\int_0^1 W(t)/Z(t)\,dt}.
$$
The bound holds over all simplices because the same fraction applies to every interpolating segment. All directions survive at $s\le a$ by $B^d\subset H$. Above $\sqrt{a^2+b^2}$ use zero. Integrate these fractions against $D's^{D'-1}\,ds$ on $[0,1]$ and exchange the integrals. Each $t$ contributes the factor $\min(1,Z(t))$. This proves (1) even when $\sqrt{a^2+b^2}\le1$. The original unit-sphere comparison used $s=1$ and gave no bound from this $k$ when $\sqrt{a^2+b^2}\le1$. [Betke–Henk, Lemmas 3.1–3.3](https://doi.org/10.1007/PL00009341).

For fixed $k$, (1) decreases with $r$. For $r_2>r_1$ the ratio of the unnormalized densities $W/Z$ decreases in $t$. After normalization this decreases the mean of every increasing function. Indeed, the covariance of the decreasing density ratio and the increasing test function is nonpositive, by writing it as half the expectation of the product of their differences on two independent points. The increasing test function $\min(1,Z(t))$ itself decreases pointwise as $r$ increases. The same argument applies to the unit-sphere bound with the test function $1_{t\ge r/b}$.

Write $\Omega_{lm}(c)$ for a lower bound on the integral of the maximum of (1) over $r\in[0,c]$ with radial weight $r^{l-m-1}$. We use $k\in\{m+1,\ldots,m+4\}$ and lower sums. Each interval contributes its exact radial weight times the best of the four right endpoint bounds. The certificate only needs cutoffs $c<1$.

## Near-collinear and two-ray configurations

We use the geometric profiles in §5 of Betke–Henk. Write $N=d-j-1$, where $j=0$ is the edge profile and $j=1$ is the plane profile. Define $p_j(\theta)$ as the integral of $r^j h^N$ for $r\in[0,(1-\sin\theta)/\cos\theta]$, with $h=(1-r\cos\theta)/\sin\theta$. This integral decreases in $\theta$ because the endpoint and the height on the common interval both decrease, with $h\ge1$.

The other profile $g_j(\theta,\zeta)$ uses $0\le\zeta\le\min(2\sin\theta,2\cos\theta)$. Write $R=\sqrt{(2-\zeta)/(2+\zeta)}$. Take the integral of $r^j h^N$ on $[0,R]$, where
$$
 h=\min\left(\frac{2+\zeta r}{\sqrt{4-\zeta^2}},
                   \frac{1+(\sin\theta-1)r/R}{\sin\theta}\right).
$$
The first height is smaller until their intersection $\mu$, and the second after $\mu$. The inequalities on $\zeta$ ensure that the first height starts no higher than the second, while the second ends at one.

### Why these profiles apply

It suffices to use the smaller Voronoi region $H_s=\{q:\langle q,y_i\rangle\le1\text{ for all }i\}$. Let $w\in T_2\cap B^d$ be a radial endpoint of the section under consideration, let $v=w/|w|$, and let $z$ be a unit transverse direction. The edge case uses $w=y_i$ and a direction perpendicular to the edge. In the plane case $z\in L^\perp$. In these cases $\langle z,y_i\rangle\le\sin\theta$ for every ray, using respectively $\theta=\phi$ or $\theta=\alpha$. When $\theta=0$, the whole height-one strip above $[0,w]$ lies in the smaller region. Otherwise put $s=\sin\theta$.

Starting at $z$ and moving along $z+rw$ with $0\le r\le1$, either the whole segment lies in $H_s$, giving the height-one strip, or a first limiting plane $\langle q,u\rangle=2$ is reached, where $u=2y_i$. Write $\tau=\langle u,v\rangle$ and $\zeta=\langle u,z\rangle$. We have $\tau>0$, $0<\zeta\le2s$, $\tau^2+\zeta^2\le4$, and the cutoff in distance along $v$ is $x_s=(2-\zeta)/\tau<|w|$.

If $2/\sqrt{4-\zeta^2}\ge1/s$, the point $z/s$ is in $[0,u]+B^d$. Its orthogonal projection along $u$ lies within the segment, since its projected length is $\zeta/(2s)\le1$. Its distance to the line is at most one by the case inequality. Also $z/s\in H_s$. Put $b_p=(1-s)/\cos\theta$. The points $\pm b_p v+z$ lie in the convex hull of $z/s$ and $B^d$, on the segments from $z/s$ to $\pm\cos\theta\,v+s z$. They also lie in $H_s$, since for any ray with $t=\langle z,y_i\rangle\le s$,
$$
 \langle \pm b_p v+z,y_i\rangle\le b_p\sqrt{1-t^2}+t\le b_p\cos\theta+s=1.
$$
The middle expression is increasing up to $s$, using $b_p\le\cot\theta$. Convexity now gives the height in $p_j$ on both sides. This case implies $s\ge1/\sqrt2$. In the radial parameter $r=x/|w|$, we can integrate over $0\le r\le b_p\le1$ with height at least $h(r|w|)\ge h(r)$, since $h$ decreases.

In the other case $\zeta\le2\cos\theta$, so $\zeta\le\sqrt2$. The point $(0,2/\sqrt{4-\zeta^2})$ in coordinates $(v,z)$ lies in $[0,u]+B^d$. Along the limiting line $\tau x+\zeta h=2$, the squared norm starts at $4/\zeta^2\ge2$ and at $(x_s,1)$ is less than two. Hence there is a point $(x,h)$ on this line with $0\le x<x_s$, $h>1$, $x^2+h^2=2$. It is in $u/2+B^d$. Define $\tau'=x+h$ and $\zeta'=h-x$. They obey the same limiting line at $(x,h)$, with $\tau'^2+\zeta'^2=4$. The maximum first coordinate of a vector in the disk of radius two subject to $\tau x+\zeta h=2$ is $\tau'$, so $\tau'\ge\tau$ and $\zeta'\le\zeta$. In particular $0<\zeta'\le\min(2s,2\cos\theta)$.

Set $R'=(2-\zeta')/\tau'$. The expression for the cutoff with $\zeta'=(2-\tau'x)/h$ shows $R'=x/h+2(1-1/h)/\tau'\le x_s$. The parallel body contains the strip below the roof joining $(0,2/\tau')$, $(x,h)$ and $(R',1)$, since $2/\tau'\le2/\sqrt{4-\zeta^2}$ and $R'v\in[0,w]$. The region $H_s$ contains the strip below the affine roof joining $(0,1/s)$ and $(R',1)$. This second roof is at most $h$ at $x$, because its first height $1/s$ is at most $2/\zeta'$, the intercept of the line through $(x,h)$ and $(R',1)$. At distance $X$ along $v$, the first segment of the parallel-body roof has height $(2+\zeta' X)/\tau'$. Taking the lower roof gives the profile in $g_j$ with $\zeta'$ in place of $\zeta$, since $R'=\sqrt{(2-\zeta')/(2+\zeta')}$. Rescaling to $r=X/|w|$ multiplies the integral by $|w|^{-(j+1)}\ge1$, and the rescaled cutoff lies within $[0,1]$ because $R'\le x_s<|w|$.

Thus a single slice is bounded below by the minimum of $g_j$ over feasible $\zeta$ and $p_j$ for $\theta\ge\pi/4$. Below $\pi/4$ only $g_j$ is needed. In the two-ray case the paired sectors use opposite $w$ of unit length, one in the triangle and one projecting to the origin. In the $p_j$ case the strip on the other side adds the same bound, giving $2p_1$ in place of $p_1$. This derives the geometric part of the profile estimates from Proposition 5.1 and Lemmas 2.4 and 2.6. [Betke–Henk, §5](https://doi.org/10.1007/PL00009341).

### Bounds for the profiles

The verifier proves $g_j(\theta,\zeta)\ge1/(j+1)$ for every feasible $\zeta$. In dimensions 34–41 the angle limit is $1.24$ for $j=0$ and $A$ for $j=1$, with $A=1.0722$ in dimension 34 and $A=1.077$ in dimensions 35–41. It suffices for each $\zeta$ to check the smaller of the chosen angle limit and $\arccos(\zeta/2)$, since increasing $\theta$ decreases the second height. The first segment vanishes when $\theta=\arccos(\zeta/2)$. Away from $\zeta=0$ we enclose the integral using affine heights. For $0\le\zeta\le1/64$, the first height is at least $1+\zeta r/2$ for $0\le r\le\mu$, and the second is at least one. Bernoulli's inequality gives
$$
 (j+1)g_j\ \ge\ R^{j+1}+\frac{N(j+1)\zeta}{2(j+2)}\mu^{j+2}
 \ \ge\ 1+\frac{(j+1)\zeta}{2}\left(\frac{N\mu^{j+2}}{j+2}-1\right).
$$
The second inequality uses $R\ge1-\zeta/2$ and Bernoulli's inequality again. The verifier checks $N\mu^{j+2}>j+2$ on the entire small interval, with $\mu=(\sqrt{4-\zeta^2}-2\sin\theta)/(2+\zeta-2\sin\theta)$.

Put $B_i=\kappa_{d-i}/\kappa_{d-1}$. Define $E(\phi)=\min(1,p_0(\phi))$ and $P(\theta)=\min(1/2,p_1(\theta))$ on the angles where the profiles apply. For $\phi\le\pi/3$ the edge contribution divided by $\kappa_{d-1}$ is at least one, since $p_0(\pi/3)>1$. At endpoints the vertex contributes at least $(1-\phi/\pi)B_0/2$ and the plane contributes at least $\phi P(\pi/3)B_2$ by Lemmas 2.1–2.2 and the plane profile. The excess over the required sum has nonnegative coefficient of $\phi$, checked by the verifier.

For $\phi<\pi/3$ at a nonendpoint, the chosen obtuse rays have projective angle $\delta\in[\phi/2,\phi]$. Let $v(\delta)$ be the area of $T_2\cap B^d$ within $L$. This is
$$
 v(\delta)=(\pi-\delta)/2-\arccos b_0+b_0\sqrt{1-b_0^2},
 \qquad b_0=2\sin(\delta/2).
$$
Its derivative is $-1/2+2\cos(\delta/2)\sqrt{1-b_0^2}$, so it is concave on $[0,\pi/3]$, increases on $[0,\pi/4]$, and has $v(0)=0$, $v(\pi/3)=\pi/3$. The verifier checks $v(\pi/6)<v(\pi/3)$, so $v(\delta)\ge v(\phi/2)$.

For $0<\phi\le\pi/4$, the opposite edge supplies at least $\cos\phi-\sin\phi$ in normalized volume. To see this, put $u_0=(y_1-y_2)/|y_1-y_2|$. Each ray has opposite dot product signs with $y_1,y_2$ by the flip argument above, and $|\langle y_i,u_0\rangle|\ge\cos\phi$. Therefore $|\langle y_i,v'\rangle|\le\sin\phi$ for every $v'\in B^d$ perpendicular to $u_0$. Define $c_e=(1+\sin\phi)/(2+2\cos\phi)\le1/2$. For $c_e\le t\le1-c_e$, every point $2ty_1+2(1-t)y_2+v'$ lies in $H_s$. For a ray making an acute angle with $y_1$, its dot product is at most $2t-2(1-t)\cos\phi+\sin\phi\le1$. For the other rays interchange $t$ and $1-t$. Keep the outward half of the transverse ball. This cylinder projects to the opposite edge of $T_2$, so contributes a disjoint normalized volume of $2\cos(\delta/2)(1-2c_e)\ge\cos\phi-\sin\phi$. [Betke–Henk–Wills, Lemma 4.6](https://doi.org/10.1515/crll.1994.453.165).

The opposite-edge contribution is at least $1-\phi-\phi^2/2$. We have $P(\pi/4)=1/2$ and concavity gives $v(\phi/2)\ge (\phi/(\pi/4))v(\pi/8)$. The verifier checks $B_2v(\pi/8)/(\pi/4)>1+\pi/8$. Adding the edge and plane volumes gives the required two. For $\pi/4\le\phi<\pi/3$, use only the edges at the origin and the plane. We check $2P(\phi)v(\phi/2)B_2>1$ with a grid, using the right endpoint for the first factor and the left endpoint for the second. [Betke–Henk, Lemmas 2.1–2.3](https://doi.org/10.1007/PL00009341).

Suppose $\phi\ge\pi/3$ and $\alpha\le A$. The two opposite sectors of Lemma 2.6 each have angle $\phi$. The sum of their contributions is at least $\phi\min(1/2,2p_1(A))B_2$. The ray angle $\gamma$ is either $\phi$ or $\pi-\phi$. The triangle sector has angle $\gamma$ and the origin normal sector has angle $\pi-\gamma$. In the unit disk of $L$, each sector projects to its designated face. For the triangle this holds because its far edge is at distance $2\cos(\gamma/2)\ge1$. Whichever sector is larger has unused angle $\pi-2\phi$. The part of $B^d$ over that sector contributes $(\pi-2\phi)B_0/(2\pi)$ by rotational symmetry in $L$. The two incident edges contribute at least the larger of $\Omega_{21}(31/32)$ and $E(\phi)$ when $\phi\le1.24$. Above $1.24$ use only the former. The verifier bounds the sum strictly above two. On each grid interval it uses the right endpoint for the profile and extra sector and the left endpoint for the paired sector. Above $1.24$ the bound is affine and both endpoints suffice.

## Three-ray configurations

Suppose $\alpha\ge A$, so that $\phi\ge\pi/3$. Take the origin, the incident edges, the incident faces, and the interior of $T_3$. Use the coordinates of Betke–Henk §4 with base angle $\gamma$ between $y_1,y_2$ and azimuth $\beta$ for $y_3$. Set
$$
 Y(\alpha)=\arccos\left(\frac{\cos^2\alpha}{4}
             +\cos\alpha\sqrt{\frac{\cos^2\alpha}{16}+\frac12}\right).
$$
Then $Y(A)\le\gamma\le\pi-Y(A)$. To see this, orient $y_1,y_2$ to make their angle $\phi$. At least one of the two absolute dot products with a unit vector of the plane is at most $\cos(\phi/2)$. Therefore $\cos\alpha\cos(\phi/2)\ge\cos\phi$, and solving the quadratic for $\cos\phi$ gives the stated interval. All three ordinary pair angles lie in $[\pi/3,2\pi/3]$, since $\alpha\ge A$ forces $|\langle y_3,y_i\rangle|\le\cos A<1/2$ for $i=1,2$.

Let $S$ be the perimeter and $U$ the area of the spherical triangle of the three rays on the unit sphere of their span. The origin normal cone is its polar, of area $2\pi-S$, and the sum of the external edge angles is $1-U/(2\pi)$. Each incident two-face has external angle $1/2$ and contains its unit sector. These identities follow from spherical polarity and spherical excess, as in §4 of Betke–Henk. The vertex contributes the indicated fraction of the full ball, which lies inside $H$. The edges and faces use (1). The interior uses (1) up to $\min(1,h(\alpha,\gamma))$, where
$$
 h(\alpha,\gamma)=\frac{2}{\sqrt{1/\cos^2(\gamma/2)
              +((1+\cos\alpha/\cos(\gamma/2))/\sin\alpha)^2}}.
$$
In coordinates with $y_1=(1,0,0)$ and $y_2=(\cos\gamma,\sin\gamma,0)$, write the far-face plane as $\langle n,q\rangle=2$. The three equations $\langle n,y_i\rangle=1$ give $n_1=1$, $n_2=\tan(\gamma/2)$, and $n_3=(1-\cos\alpha\cos(\beta-\gamma/2)/\cos(\gamma/2))/\sin\alpha$. Thus $|n|$ is largest at $\beta=\pi+\gamma/2$, and $h$ bounds the distance $2/|n|$ from below as in (4.3). It increases in $\alpha$ and decreases in $\gamma$.

For $\gamma\in[\gamma_-,\gamma_+]$, let $c$ be a rational cutoff below $h(A,\gamma_+)$ and at most $31/32$. Write $R_1=\Omega_{32}(31/32)$, $R_2=\Omega_{31}(31/32)$, and $R_3=\Omega_{30}(c)$. Summing the contributions gives the normalized bound
$$
 \frac{B_0}{2}+R_1+
 S\left(\frac{R_2B_2}{2}-\frac{B_0}{4\pi}\right)+
 U\left(R_3B_3-\frac{R_1}{2\pi}\right).                                     \tag{2}
$$
Both angular coefficients are positive in the certificate. Put $c_0=\cos\alpha$. In the perimeter formula
$$
 S=\gamma+\arccos(c_0\cos\beta)+\arccos(c_0\cos(\gamma-\beta)),
$$
the sign of the azimuth derivative, for $0<c_0<1$, is the sign of $\sin\beta-\sin(\gamma-\beta)$. This follows because $s\mapsto c_0s/\sqrt{1-c_0^2+c_0^2s^2}$ is increasing. Hence $\beta=\gamma/2$ gives the minimum, also when $c_0=0$ and the azimuth is immaterial. The solid angle is twice the two-argument arctangent with numerator $\sin\alpha\sin\gamma$ and denominator $1+\cos\gamma+2c_0\cos(\gamma/2)\cos(\beta-\gamma/2)$. Its numerator is positive and its denominator is maximal at the same azimuth. At that azimuth the perimeter is $\gamma+2\arccos(c_0\cos(\gamma/2))$ and the solid angle is
$$
 2\arctan\left(\frac{\sin\alpha\sin(\gamma/2)}{\cos(\gamma/2)+\cos\alpha}\right).
$$
Both expressions increase in $\alpha$ and $\gamma$ in our ranges. In dimensions 35–41 we use their values at $(A,\gamma_-/2,\gamma_-)$ and check (2) on both intervals split at $\gamma=1.22$. [Betke–Henk, §4](https://doi.org/10.1007/PL00009341).

### Dimension 34

For each interval $[\gamma_-,\gamma_+]$ the projective angle $\phi=\min(\gamma,\pi-\gamma)$ is at most $\phi_+=\min(\gamma_+,\pi-\gamma_-,\pi/2)$. If $\phi_+\le1.24$, we can use $\max(R_1,E(\phi_+))$ in place of $R_1$ in (2). The edge profile bound applies to each of the three incident edges in its own normal cone, because every ray has projective angle at most $\phi$ to that edge. The external edge angles still sum to $1-U/(2\pi)$.

Write $\rho=\cos(\beta-\gamma/2)$. Use two azimuth ranges for each of 2048 equal intervals in $\gamma$.

- If $\rho\ge0$, the lower bounds on $S$ and $U$ above still apply. The far-face formula has $|1-\rho\cos\alpha/\cos(\gamma/2)|\le1$, because the verifier checks $\cos A\le2\cos((\pi-Y(A))/2)$. We may therefore use
  $$
  \frac{2}{\sqrt{1/\cos^2(\gamma_+/2)+1/\sin^2 A}}
  $$
  as the lower bound on the far-face distance.
- If $\rho\le0$, the original bound $h(A,\gamma_+)$ still applies. The perimeter and solid angle decrease with $\rho$, by the derivative and denominator arguments above. At $\rho=0$ the two arccosines in the perimeter sum to $\pi$, and the solid angle is $2\arctan(\sin\alpha\tan(\gamma/2))$. Use the values at $\alpha=A$, $\gamma=\gamma_-$.

In each range round the far-face distance down to the radial grid of step $1/8192$, truncating at $31/32$, then use the cumulative lower sum at that cutoff in (2). The verifier checks the signs of both angular coefficients and the bound on every interval in both ranges.

### Dimension 33

For a transverse shell with radii $s_0\le s_1$, integrate the same angular lower bound used in (1) against $D's^{D'-1}\,ds$ on $[s_0,s_1]$. In the numerator of (1) replace $\min(1,Z(t))$ by
$$
 \min(s_1^{D'},Z(t))-\min(s_0^{D'},Z(t)).
$$
For fixed $s$ the angular bound is nonincreasing in $r$, by the density-ratio argument above and the increasing cutoff in $t$. This also gives monotonicity of the integrated bound on each shell. Use the best $k\in\{m,\ldots,m+4\}$ separately on each shell, then sum the bounds. The shell endpoints are $0,3/4,43/50,91/100,47/50,24/25,39/40,989/1000,1$. Radial lower sums still run up to $31/32$ at most. The shell radii measure distance transverse to the face, while the radial lower sums measure distance along it.

In the $p_j$ case both $z/\sin\theta$ and $\pm\cos\theta\,v+\sin\theta\,z$ belong to $D$. Their joining segments extend the affine roof as far as its point of tangency with the unit sphere. The sphere supplies the rest of the roof. For a unit radial segment the resulting height is
$$
 h_*(r,\theta)=
 \begin{cases}
 (1-r\cos\theta)/\sin\theta,&0\le r\le\cos\theta,\\
 \sqrt{1-r^2},&\cos\theta\le r\le1.
 \end{cases}
$$
For fixed $r$, this height is nonincreasing in $\theta$. On the affine part its derivative is $(r-\cos\theta)/\sin^2\theta\le0$. Both parts agree at the switch. Write $p_j^*(c,\theta)=\int_0^c r^j h_*(r,\theta)^N\,dr$. In the $g_j$ case the height is at least one over $[0,R]$. If $R\ge c$ the unit strip gives $c^{j+1}/(j+1)$ on $[0,c]$. If $R<c$ the full $g_j$ integral, already at least $1/(j+1)$, is contained in the prefix. The same bound on the prefix holds for the height-one strip.

Thus, in every transverse direction, the prefix through $c$ contributes at least $\min(p_j^*(c,\theta),c^{j+1}/(j+1))$. We can add the shellwise Rogers lower sum on the disjoint radial range $[c,31/32]$. The verifier takes the maximum of the full Rogers sum, the full profile capped at $1/(j+1)$, and these combined bounds at grid points $c\in[0.55,0.9)$ with $c\ge\cos\theta$. The affine part is integrated by the same formula as $p_j$. For $j=0$ the spherical part has a polynomial integrand since $N=32$. For $j=1$ it has the antiderivative $-(1-r^2)^{(N+2)/2}/(N+2)$.

The edge profiles apply through angle $1.29$, and the plane profiles through $1.11$, with the corresponding $g_j$ inequalities checked first. In the two-ray case use $A=1.07$ and replace $p_1(A)$ by $p_1^*(1,A)$ in the paired sector bound. In the three-ray case use the combined edge bound for $R_1$ in (2). The base face in $L$ has the plane profile with angle $\alpha$, since $\alpha$ bounds the angles of all the rays to $L$. The other two faces use the shellwise $R_2$. If the combined base-face bound is $R_{\rm base}\ge R_2$, add
$$
 \gamma B_2(R_{\rm base}-R_2)/2
$$
to (2). The angle $\gamma$ measures the unit sector in the base face and the factor $1/2$ is its external angle.

Use the same two azimuth ranges as for dimension 34. Divide $[Y(A),\pi-Y(A)]$ into 4096 intervals in $\gamma$ and bisect $[A,\pi/2]$ in $\alpha$ wherever the bound needs refinement. Each box uses the lower endpoint in $\alpha$ for the far-face radius, perimeter and solid angle, and the upper endpoint for $R_{\rm base}$. The angle endpoints in $\gamma$ are used as in dimension 34, with $\gamma_-$ also used for the extra base-face volume. Checking both angular coefficients are positive makes these substitutions valid.

## Reproduction

```sh
uv run --no-project --with python-flint==0.9.0 python experiments/sausage-conjecture/verify.py --baseline
uv run --no-project --with python-flint==0.9.0 python experiments/sausage-conjecture/verify.py
```

The first run checks the original unit-sphere argument in dimension 42, using lower sums and the angle cutoffs of Betke–Henk. The second checks every dimension from 33 to 41. The theorem of Betke–Henk supplies the higher dimensions. Each check uses Arb enclosures and terminates with an error if an inequality is undecided.

In dimension 33 the normalized excess exceeds 0.019148 in the obtuse case with $\pi/4\le\phi<\pi/3$, 0.048804 in the two-ray case, and 0.001002 and 0.328555 in the two three-ray azimuth ranges.

In dimension 34 the certified excess over $2\kappa_{33}$, divided by $\kappa_{33}$ and rounded down, is 0.131542 in the obtuse case with $\pi/4\le\phi<\pi/3$, 0.006211 in the two-ray case, and 0.000726 and 0.356132 in the two three-ray azimuth ranges.

The table gives the same normalized excesses in dimensions 35–41. The columns for the three-ray case use $\gamma\le1.22$ and $\gamma\ge1.22$, respectively.

| Dimension | Obtuse, $\pi/4\le\phi<\pi/3$ | Two rays | Three rays, first interval | Three rays, second interval |
| ---: | ---: | ---: | ---: | ---: |
| 35 | 0.257127 | 0.036600 | 0.007618 | 0.011573 |
| 36 | 0.340043 | 0.162750 | 0.043404 | 0.047183 |
| 37 | 0.358782 | 0.188291 | 0.079193 | 0.082683 |
| 38 | 0.377266 | 0.213315 | 0.114970 | 0.118069 |
| 39 | 0.395506 | 0.237917 | 0.150733 | 0.153341 |
| 40 | 0.413510 | 0.262345 | 0.186483 | 0.188500 |
| 41 | 0.431288 | 0.286606 | 0.222223 | 0.223548 |

The numerator in (1) splits at $\min(1,r/b)$. Below this point the integrand is $W$, a polynomial. Above it the integrand is $W/Z$. Expand $(1-t)^k$ and substitute $u=bt/a$. For $I_n(D,u)=\int_0^u t^n(1+t^2)^{-D/2}\,dt$, integrate the derivative of $t^{n-1}(1+t^2)^{1-D/2}$ to get the recurrence for $n\ge2$. The bases $I_0(1,u)$ and $I_0(2,u)$ are $\operatorname{arsinh}u$ and $\arctan u$. Differentiating $t(1+t^2)^{1-D/2}$ gives the recurrence reducing $I_0(D,u)$ to $I_0(D-2,u)$, and $I_1(D,u)$ follows by substituting $1+t^2$. The affine profiles are integrated as polynomials in the two endpoint heights using the beta integrals of their binomial expansions.

## Prior work

Betke and Henk used Voronoi cells and Rogers' dissection to prove dimension 42 in 1998. In 2022 Chun announced a joint proof with Henk for dimension 36 at the Szeged Workshop. Chun's deposited dissertation proves dimension 40 in Chapter 18, states dimension 36 as Conjecture 19.1, and discusses a four-ray approach there. The public companion code computes estimates for Voronoi cell pieces. [Betke–Henk (1998)](https://doi.org/10.1007/PL00009341), [Szeged abstract (2022)](https://www.math.u-szeged.hu/convexity2022/abstracts/Chun_convexity22_abstract.pdf), [Chun dissertation (2026)](https://doi.org/10.14279/depositonce-25312), [companion code at 5842e59](https://github.com/jihoonchun/Sausage-Conjecture/tree/5842e59a1e8fa8937e80a38f42985dadbef7a6fb).
