# Which algebraic billiard tables share a convex caustic?

Fix a nonsingular compact real algebraic oval $K$ in the Euclidean plane, with strictly positive curvature. We count enclosing tables as geometric curves, with $K$ held in place. A **real caustic** means that reflection at each point of the table interchanges the two real supporting tangents to $K$.

**Finiteness theorem.** Infinitely many distinct algebraic billiard tables have $K$ as a real caustic if and only if $K$ is an ellipse, including a circle. The contact maps of *all* algebraic tables enclosing this one caustic are simultaneously conjugate to circle rotations. The conjugating homeomorphism is obtained by integrating the absolute value of a single real analytic differential on $K$.

For a nonelliptic oval of algebraic degree $d$ there are at most $2d(d-1)-2$ enclosing algebraic tables, irrespective of their degrees. The [degree bound](degree.md) follows by counting the zeros of a meromorphic function of the second contact.

There is no bound independent of the inner degree. For each $n\ge4$ we give a nonelliptic algebraic oval with exactly $\lfloor n/2\rfloor-1$ algebraic tables. In Gutkin's one-mode examples we exhibit that many nested algebraic caustics on one nonelliptic table. Glutsyuk's Problem 1.1 asks for “two nested ovals of planar algebraic curves, distinct from confocal ellipses” with the inner oval a caustic of the outer. The explicit pair below satisfies this requirement. Gutkin constructed the constant-angle invariant curves. To answer the question about whole algebraic ovals we identify the contact envelopes and verify nonsingularity along the complete real components of both complex algebraic curves. [Glutsyuk, Problem 1.1 and Remark 1.5](https://arxiv.org/abs/2509.11257) · [Gutkin, J. Math. Fluid Mech. 14 (2012), 363–382](https://doi.org/10.1007/s00021-011-0071-0)

The converse for a prescribed finite-Fourier caustic and the finiteness theorem for general algebraic caustics use arclength differentials on compact complex curves.

Here a table is a smooth strictly convex closed curve strictly enclosing $K$. For the finiteness bound it suffices that the table lie in the zero set of a nonzero real polynomial, with no restriction on the degree. The examples satisfy the stronger convention that each whole oval is a nonsingular connected component of the real algebraic locus. A billiard foliated by caustics fixes the *outer* table. The finiteness theorem fixes the *inner* curve. The arbitrary interior-annulus version of Birkhoff's conjecture remains outside these conclusions.

## String slack as a parameter

Write $N(\theta)=(\cos\theta,\sin\theta)$, $T=N'$, and let $Q(\theta)$ be the point of $K$ with outward normal $N(\theta)$. Write $Q'=\rho T$, where the radius of curvature $\rho>0$ is periodic and real analytic. At any exterior point $X$ there are exactly two supporting tangents. Index them by the endpoints $a,b=a+v$ of the visible arc of normal directions, $0<v<\pi$. Indeed the two tangent rays bound the cone from $X$ to $K$, of aperture $\pi-v$. Then
$$
 X=Q(a)+s_-T(a)=Q(b)-s_+T(b),\qquad s_-,s_+>0.
$$
Conversely the intersection for every such pair has these signs, by the strict support inequalities at the opposite contacts and $\sin v>0$. The two directed rays in a positive billiard trajectory have velocities $T(a),T(b)$. Reflection therefore makes $T(a)-T(b)$ normal to the table. Its outward bisector normal is $N((a+b)/2)$, since this normal has positive projection of $X-Q(a)$. Differentiation gives
$$
 d(s_-+s_+)=(T(a)-T(b))\cdot dX+\rho(b)\,db-\rho(a)\,da.
$$
Thus the *slack* $s_-+s_+-\int_a^b\rho(\theta)d\theta$ is constant on the table. Projecting $Q(b)-Q(a)=s_-T(a)+s_+T(b)$ onto $T(a+v/2)$ gives its value
$$
 L(a,v)=\int_0^v\rho(a+u)\{\cos u+\tan(v/2)\sin u-1\}\,du. \tag{1}
$$
Its derivative in $v$ is $\tfrac12\sec^2(v/2)\int_0^v\rho(a+u)\sin u\,du>0$, since the integrand in (1) vanishes at the moving endpoint. The range is $(0,\infty)$. Each positive slack $l$ defines a unique contact map $F_l(a)=a+v(a,l)$. Holding the right endpoint fixed and reversing the arc gives the same strict monotonicity in its length. Consequently $F_l'>0$, by implicit differentiation in the two endpoints, and periodicity makes $F_l$ a circle diffeomorphism. Every left contact occurs on an enclosing table by following its forward tangent ray until it exits the table. Thus a given slack determines the whole table. In particular distinct tables give distinct slacks.

Two endpoint expansions will matter. At $v=0$, $L=v^3(\rho(a)/12+O(v))$, with a real analytic factor, by (1). At $v=\pi$, $(\pi-v)L$ extends analytically with value $2\int_0^\pi\rho(a+u)\sin u\,du>0$. The analytic implicit function theorem therefore extends $v$ jointly in $a,l^{1/3}$ at zero and in $a,1/l$ at infinity. These statements also apply after differentiation in $a$.

## A common differential for every algebraic table

We use a period representative on a punctured compact Riemann surface. If $C$ is connected and compact and $\omega$ is meromorphic, there is a unique form
$$
 \eta=\alpha+\overline\beta
$$
with the periods of $\omega$ off its poles, where $\alpha$ is meromorphic with at most simple poles there and $\beta$ is holomorphic on $C$. To see existence, choose a differential of the third kind with the residues of $\omega$, which sum to zero by the residue theorem. For $s>0$ marked points, Riemann–Roch gives dimension $s-1$ for the space of simple-pole forms modulo holomorphic forms, and the residue map injects it into the sum-zero hyperplane of the same dimension. For $s=0$ start with zero. The remaining periods vanish on puncture loops and give a class on $C$. The holomorphic and antiholomorphic differentials represent $H^1(C;\mathbb C)$ uniquely by the Hodge decomposition of a compact Riemann surface. This also proves uniqueness, since the residues are fixed by the small-loop periods. Enlarging the marked set adds no poles to the representative. Pullback by a nonconstant holomorphic map of compact curves preserves this type of representative, including at branch points, by the local model $z\mapsto z^k$. Indeed the difference $\eta-\omega$ has zero periods, hence is $dU$ for the single-valued smooth function obtained by path integration on the punctured surface. Its pullback is $d(U\circ f)$. Uniqueness now identifies the representative of the pullback with the pullback of $\eta$. Taking representatives is linear, and an exact differential has representative zero.

Take the smooth projective normalization of the complex curve containing $K$ (the irreducible component containing its real open arc). On the algebraic double cover on which $dx^2+dy^2$ has a square root as a quadratic differential, choose the lift of the oriented oval on which $\omega=\sqrt{dx^2+dy^2}$ is positive arclength. Concretely one adjoins $\sqrt{1+(dy/dx)^2}$ to the function field, multiplies it by $dx$, and takes the smooth compact model. Choose the component carrying the positive lift if the cover splits. Positive real arclength gives a single-valued choice all around the oriented oval, regular also at vertical tangents by using $y$ as coordinate. The unit tangent $T=(dx/\omega,dy/\omega)$ is meromorphic on this model. On the lifted oval the real analytic form $\mu=\operatorname{Re}(\eta)|_K$ has period equal to the positive perimeter.

For an algebraic enclosing table take a regular open arc on one irreducible complex component. Such an arc exists because the singular points and the intersections between distinct components of a reduced plane curve form a finite set. Both contact lifts are algebraic over its function field. Indeed tangency through $X$ is the algebraic incidence condition $(X-Q)\wedge T=0$, with generically finite fibers on the normalized caustic. An infinite fiber would make the whole nonlinearly embedded curve tangent to the pencil through $X$, forcing its projective direction from $X$ to be constant. At each real contact the root is simple by positive curvature and nonzero tangent length. The two chosen lifts consequently lie on a common compact connected correspondence $Y$, obtained by adjoining both germs to the table function field and normalizing. They give holomorphic maps $f_-,f_+:Y\to C$, both nonconstant. The signed tangent lengths $s_-=(X-Q_-)\cdot T_-$, $s_+=(Q_+-X)\cdot T_+$ are meromorphic on $Y$, using the complex bilinear extension of the dot product. The reflection identity gives on $Y$
$$
 f_+^*\omega-f_-^*\omega=d(s_-+s_+). \tag{2}
$$
It holds first on the real arc, then everywhere as an identity of meromorphic differentials. Its right side has zero periods. Apply the period representative on $Y$, marking all poles of the data. Functoriality gives $f_+^*\eta=f_-^*\eta$ as forms, hence $F_l^*\mu=\mu$ on the real arc and on the whole oval by real analyticity.

Zeros of $\mu$ are isolated since its period is positive. Integration of $|\mu|$, normalized by its total mass, gives a circle homeomorphism. Every algebraic contact map preserves this measure and its orientation. In its cumulative coordinate each is a rotation, since it preserves the length of every arc. In particular, if one trajectory on an algebraic table tangent to this algebraic caustic has least period $q$, then every trajectory in the same oriented family has least period $q$. For an irrational rotation the conjugacy is real analytic. Any zero of the density would belong to a finite invariant set, which an irrational rotation cannot have. Thus the density has constant nonzero sign in that case.

## Infinitely many slacks force an ellipse

Write $\mu=r(a)\,da$. For every fixed $a$ the difference
$$
 r(F_l(a))F_l'(a)-r(a)
$$
is analytic at each interior slack and in the endpoint coordinates established after (1). An infinite set of distinct positive slacks has an accumulation point in the compactified interval. Vanishing on this set forces vanishing at all slacks, including when the only accumulation is zero or infinity. Expanding at zero, $F_l(a)=a+(12/\rho(a))^{1/3}l^{1/3}+O(l^{2/3})$. The first coefficient of the invariance identity gives $(r\rho^{-1/3})'=0$. Its period fixes the sign, so all string maps preserve $R(a)\,da$, where $R=\rho^{1/3}$. In this coordinate their displacements are constant. This is the classical Poritsky property. In normal angle its parameter satisfies $R\,d\theta=\kappa^{2/3}ds$, where $\kappa$ is curvature. The conic conclusion from the Poritsky property is classical. The new step above obtains that property from an infinite subset of algebraic string tables. We include the fifth-order calculation as a direct proof of the classical planar implication. [Poritsky (1950)](https://doi.org/10.2307/1969334) · [Glutsyuk on the Poritsky property](https://arxiv.org/abs/1901.01881)

Use symmetric endpoints $a-h,a+h$ and let $D=\int_{-h}^h R(a+x)\,dx$. Near zero the slack is the same analytic function of $D$ at every center. Indeed the displacement depends only on the slack, and its derivative in $l^{1/3}$ at zero is positive. Formula (1) gives
$$
 \begin{aligned}
 L(a-h,2h)&=\int_{-h}^h\rho(a+x)(\cos x/\cos h-1)\,dx\\
 &=\tfrac23\rho h^3+\tfrac1{15}(4\rho+\rho'')h^5+O(h^7),\\
 D&=2Rh+\tfrac13R''h^3+O(h^5).
 \end{aligned}
$$
The coefficient of $D^5$ in $L-D^3/12$ is
$$
 \frac{2R^2+3(R')^2-RR''}{240R^4}.
$$
It is constant. Both centered expansions are odd in $h$, so no term of even order intervenes. Equivalently $y=R^{-2}=\rho^{-2/3}$ satisfies $y''+4y=\text{constant}$. Thus $y=N^t M N$ for a real positive definite symmetric matrix $M$, since $y>0$ in every direction. The support function $h_M=\sqrt{N^t M N}$ of the centered ellipse with shape matrix $M$ satisfies $h_M+h_M''=\det M/h_M^3$ by differentiation. The support function of $K$ therefore differs from $h_M/\det M$ by a first harmonic, which translates the ellipse. Conversely, an ellipse is a caustic of each larger confocal ellipse by the classical optical property. Concentric circles give the circular case. This proves the finiteness theorem.

## Classification for trigonometric-polynomial support

Let the support $g(\theta)=Q(\theta)\cdot N(\theta)$ be a trigonometric polynomial with $\rho=g+g''>0$. Write $\widehat g_m$ for its Fourier coefficients. The complete list of algebraic tables with this caustic is indexed by
$$
 0<\delta<\pi/2,\qquad
 \cos\delta\sin(m\delta)-m\sin\delta\cos(m\delta)=0
 \quad\text{for every }m\ge2\text{ with }\widehat g_m\ne0. \tag{3}
$$
The table indexed by $\delta$ has support
$$
 H(t)=\frac{g(t+\delta)+g(t-\delta)}{2\cos\delta}. \tag{4}
$$
Here algebraic means polynomial containment as in the finiteness bound. For a circle, including a translated circle, there are no modes $m\ge2$. Equation (3) then permits every $0<\delta<\pi/2$, yielding the concentric circles in (4).

To see why the contact separation must be constant, let $w=e^{i\theta}$. Both $Q=gN+g'T$ and $T$ are Laurent polynomials in $w$. Arclength has the form
$$
 \rho\,d\theta=\frac{\widehat g_0}{i}\frac{dw}{w}+dU(w)
$$
for a Laurent polynomial $U$, since every nonconstant Fourier mode has a Laurent primitive in $\theta$. Its mean $\widehat g_0$ is the perimeter divided by $2\pi$. On the compact incidence curve the two parameters $w_\pm$ are meromorphic since they satisfy $X\cdot N(w)=g(w)$ and the two physical roots are simple. Equation (2) says that $d\log(w_+/w_-)$ is exact meromorphic. Its residue at each point is the order of $w_+/w_-$ there. All residues vanish, hence the ratio has no zeros or poles and is constant by compactness. Thus $b-a=2\delta$ is constant on the whole real table.

In the frame $N(t),T(t)$ with $t=(a+b)/2$, the intersection of the two tangents has components $H(t)$ in (4) and $B(t)=(g(t+\delta)-g(t-\delta))/(2\sin\delta)$. The reflection law says precisely that the normal is $N(t)$, or $B=H'$. Comparing Fourier coefficients gives (3), with the constant and first harmonics unrestricted. Conversely (3) gives $X=HN+H'T$ with $H+H''=(\rho(t+\delta)+\rho(t-\delta))/(2\cos\delta)>0$. This parametrizes a strictly convex oval. In fact $X'=(H+H'')T$ and $X(u)\cdot N(t)$ achieves its unique maximum at $u=t$ by the sign of its derivative. Also $H(t)>g(t)$ by adding the two strict support inequalities for $Q(t)$ at normals $t\pm\delta$. This proves enclosure and the tangent construction verifies reflection. The Laurent parametrization makes the table algebraic by elimination (the two coordinate functions in $\mathbb C(w)$ are algebraically dependent, and a real polynomial relation follows by taking real or imaginary parts). Distinct $\delta$ give distinct tables by uniqueness of the two real tangent lines.

The step from constant angle to (3) is Gutkin's characterization, expressed here in terms of the inner support. Equation (3) has exactly $\lfloor m/2\rfloor-1$ roots for one mode $m\ge2$. Indeed its left side $F_m$ has derivative $(m^2-1)\sin\delta\sin(m\delta)$, starts at zero, and takes values $(-1)^{k+1}m\sin(k\pi/m)$ at the interior grid points $k\pi/m$. There is one root in each interval $(k\pi/m,(k+1)\pi/m)$ for $1\le k\le\lfloor m/2\rfloor-1$, and none elsewhere. For odd $m$ the final half-interval ends at a zero at $\pi/2$, which is excluded. In the even case the value at $\pi/2$ is the same grid formula. A fixed noncircular inner support of degree $n$ therefore has at most $\lfloor n/2\rfloor-1$ such tables. For $g=1+b\cos(n\theta)$ every one occurs for small nonzero $b$.

The impact normal goes from $t$ to $t+2\delta$ because the outgoing tangent with normal $t+\delta$ is the incoming tangent at that next point. The real dynamics is rotation by $\delta/\pi$ turns. A root of (3) never has $\cos(m\delta)=0$. Van Cyr proved that $\tan(m\delta)=m\tan\delta$ has no solution with $m\ge2$, $0<\delta<\pi/2$ and $\delta/\pi$ rational. This implies a further rigidity statement. An algebraic billiard with a positive-curvature, finite-Fourier-support caustic of **rational rotation number** is a circle, and the caustic is a concentric circle. [Cyr](https://arxiv.org/abs/1103.5072)

## Nonsingular algebraic examples

For the converse construction on one fixed table, take $H=1+b\cos(nt)$ for $n\ge4$. For every root of (3) for mode $n$, set
$$
 g_\delta(t)=\cos\delta\left(1+\frac{b}{\cos(n\delta)}\cos(nt)\right). \tag{5}
$$
Equation (4) holds. At $b=0$ the inner radii $\cos\delta$ are distinct and strictly less than one. Since there are finitely many, for all sufficiently small $b\ne0$ their supports stay strictly ordered and all curvatures stay positive. The outer and inner curves have $n$-fold rotational symmetry and nonconstant support, so none is an ellipse. A noncircular ellipse has no rotation symmetry of order greater than two. The same argument applies to the fixed inner construction above. Thus the finite alternative in either construction can exhibit arbitrarily many nested ovals. The sharp count for a fixed inner support uses (3).

We verify regularity on the actual algebraic curve. For normalized support $1+b\cos(nt)$ the isotropic coordinates $Z=x+iy,V=x-iy$ have rational parametrization
$$
 Z(w)=w(1+Aw^n+Bw^{-n}),\qquad V(w)=Z(1/w),\qquad
 A=(1-n)b/2,\quad B=(1+n)b/2.
$$
Take $D=32$ and $0<|b|\le1/[10(n+1)^2D^n]$. Every point of the unit circle has image with both coordinate moduli between $1-n|b|>1/2$ and $1+n|b|<2$. For $|w|\ge D$, equality of $Z(w)$ with its value at a unit parameter would give $|A||w|^n\le1+2/D+|B|<2$. Since $|B/A|\le3$, it follows that $|V(w)|<(1+1+6)/D<1/2$. The case $|w|\le1/D$ follows by interchanging $Z,V$. At $0,\infty$ there are poles, hence the projective limits lie at infinity.

For $D^{-1}\le |w|\le D$ and $|u|=1$, the divided difference of $Z$ differs from one by at most
$$
 |A|(n+1)D^n+|B|(n-1)D^{n-1}<1.
$$
This follows by the geometric sum for each monomial, including the reciprocal powers. Thus the fiber of each physical point consists of a single parameter, and the differential there is nonzero, by the same estimate at $w=u$. The rational map extends from the projective line to its projective image. Properness ensures that near the given point all branches come from parameters near its unique preimage, where the map is an embedding by the inverse function theorem. The complex algebraic curve is consequently nonsingular there. Complex conjugation fixes the physical arc pointwise. Its fixed set near a real smooth point is a single real arc. The image of the unit circle is therefore both open and closed in the real locus and is a whole nonsingular oval. Positive scaling preserves the argument. These fixed inner examples have plane degree at most $2(n+1)$. Substitution into a generic affine line, followed by multiplication by $w^{n+1}$, gives a nonzero polynomial of degree at most $2(n+1)$. Every intersection with a generic line has at least one parameter preimage. Thus the largest possible number of enclosing tables among caustics of degree at most $2(n+1)$ grows at least linearly in $n$. For (4) or (5) one chooses $b$ small enough for each of the finitely many normalized amplitudes.

An exact example is $n=4$, $b=10^{-12}$ and $\tan\delta=\sqrt5$. Then $\cos\delta=1/\sqrt6$ and $\cos(4\delta)=-1/9$, giving
$$
 H(t)=1+b\cos(4t),\qquad g(t)=(1-9b\cos(4t))/\sqrt6 .
$$
Both amplitudes meet the bound above. Also $2\cos(2\delta)=-4/3$ cannot be the sum of a root of unity and its inverse, since a rational algebraic integer is an integer. Thus the rotation is irrational even without invoking Cyr. A rationally parametrized *curve* and a caustic of *rational rotation number* are different conditions. For arbitrarily large $n$ the root intervals above have mesh $\pi/n$, so any prescribed finite list of disjoint open rotation intervals inside $(0,1/2)$ can be met on one table.

Glutsyuk's complex-caustic condition requires preservation of *every complex tangent* through each reflection point. The real pair above preserves the two supporting tangents. Theorem 1.3 of his paper rules out complex caustics for the outer table with support $H(t)=1+b\cos(4t)$. His Problem 1.8 about a rational caustic of an integrable algebraic table has a different hypothesis. These finite examples supply no invariant open annulus.

## Verification

The mathematical proofs apply in arbitrary degree and genus independently of the scripts. From this directory, the first command checks curvature jets, contact derivatives, Sturm counts and the tangent fiber. The second checks the explicit ovals and their reflection identity by exact polynomial arithmetic, with wrong-angle and wrong-amplitude controls. Both use only the Python standard library and signal failed checks by exceptions or a nonzero exit status. For the distinction between real and complex tangents, the first script also takes a table normal with $w=(3+4i)/5$. It reduces the tangency polynomial in the inner normal modulo 101. The fiber is squarefree, and its polynomial fails to divide the product of the two sign choices of its reflected polynomial. Preservation of every unoriented tangent line over the algebraic numbers would imply divisibility after this good reduction, since the leading coefficient is a unit.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

See [sources](sources.md) for scope and [audit](audit.md) for the independent reviews.
