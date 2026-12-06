# Sharp fixed-degree Mahler envelopes for Boyd's seven-term polynomial

Let $F(X,Y)=(1+X)(1+Y)(1+XY)-XY$, let $m$ denote logarithmic Mahler measure (the torus mean of the log absolute value), and put $\mu=m(F)$. The ordinary measure $e^\mu\simeq1.255434$ is Boyd's small limit point. Among the specializations $F(sz^a,tz^b)$ with positive coprime exponents, signs $s,t=\pm1$, and degree $2N=2(a+b)$, their smallest and largest log measures are
\[
 \mu-C_-N^{-3/2}+o(N^{-3/2}),\qquad
 \mu+C_+N^{-3/2}+o(N^{-3/2}).
\]
Both constants are positive and given below by fixed one-dimensional extrema. The same constants hold when $2N$ is the degree **after removal of all cyclotomic factors**. Every asymptotically extremizing sequence has smaller exponent divided by the exponent sum tending to the algebraic number $0.05048\ldots$ specified below. Chervonyi, Gukov and Luong anticipated the direction and the inverse-three-halves power of the lower envelope at fixed degree. The proof here determines both sharp constants, the optimizing exponent ratio and the phases that attain them. See the [primary-source comparison](prior-work.md). The limits hold through every integer $N\to\infty$. At each sufficiently large even degree a positive proportion of primitive exponent choices give cyclotomic-free examples below Boyd's limit, and a positive proportion give examples above it.

## Reusable core & next barrier

The torus zero set is one positively curved oval. Its support function gives the exact number of roots on the unit circle. The same support function gives the phase of every harmonic in the leading Mahler correction. Curvature determines their common amplitude. A second-derivative estimate distributes these phases over primitive exponents at *each* degree, including fixed congruence conditions. The [second example](condon-specialization.md) uses the local Fourier calculation to determine the first omitted term in a numerical proposal of Condon.

The extrema here include reducible polynomials. For the irreducible fixed-degree problem the missing step is to control noncyclotomic factorization on exponent sets realizing the phases. No effective degree cutoff for the asymptotic formula or minimum for arbitrary integer polynomials follows here. Lehmer's problem remains open.

## The directional formula

Take $a,b\ge1$, $\gcd(a,b)=1$, $N=a+b$, and signs $s,t\in\{-1,1\}$. Write $Q(z)=F(sz^a,tz^b)$, $x=a/N$, $\gamma=b\arg s-a\arg t$ (modulo $2\pi$). These positive pairs represent all large-degree primitive integer directions up to a Laurent monomial and inversion. Indeed $F/(XY)=1+X+X^{-1}+Y+Y^{-1}+XY+(XY)^{-1}$ is invariant under permuting $X,Y,(XY)^{-1}$ and inverting all three. The exponent triple $(a,b,-a-b)$ sums to zero, so two entries have the same sign unless one is zero. In the latter case primitivity gives normalized degree at most two. The ratio conclusions below use the positive representative. Define the compact oval and its normalized support by
\[
 K=\{(u,v): |u|,|v|,|u+v|<\pi,\quad
          8\cos(u/2)\cos(v/2)\cos((u+v)/2)\ge1\},\qquad
 h(x)=\max_{K}((1-x)u-xv).
\]
Set $H=Nh(x)$, $\theta=H+\gamma$, and
\[
 P(\theta)=\sum_{j=1}^{\infty}\frac{\cos(j\theta-\pi/4)}{j^{3/2}},
 \qquad A(x)=\sqrt{\frac{2h''(x)}{\pi}}.
\]
With an absolute, direction-independent remainder one has
\[
                 m(Q)=\mu-N^{-3/2}A(x)P(\theta)+O(N^{-5/2}).       \tag{1}
\]
In particular the second and higher harmonics survive at the leading order. The number $U$ of unit-circle roots, counted with multiplicity, satisfies the **exact** identity
\[
 U=2\,\#\{j\in\mathbb Z:|\gamma+2\pi j|\le H\},\qquad
 U-\frac{2H}{\pi}=2-4\left\{\frac{\theta}{2\pi}\right\}.           \tag{2}
\]
Here braces denote fractional part, including zero at integers. Thus the rounding error in the exact root count determines the phase in (1).

### Geometry and exact counting

Dividing $F(e^{iu},e^{iv})$ by $e^{i(u+v)}$ gives the real function $G=8\cos(u/2)\cos(v/2)\cos((u+v)/2)-1$. In the open central hexagon, the log of the product has negative definite Hessian: its negative Hessian is the sum of three positive rank-one forms in the directions $(1,0),(0,1),(1,1)$. The log tends to $-\infty$ at the boundary. Its unique maximum is at the origin, above the level defining $K$. Hence the boundary is smooth with curvature bounded above and below by positive constants. In the remainder of the fundamental square $[-\pi,\pi]^2$ the product is nonpositive. This accounts for the whole torus zero locus, including the edges. Central symmetry gives opposite supporting points and equal curvatures there.

Primitivity identifies the parametrized geodesic with the full level $bu-av=\gamma\bmod 2\pi$, covered once. Each lift intersecting the interior meets the oval twice. At a supporting line positive curvature gives one zero of order two, so the endpoints are included. The curve stays away from the square edges. This proves the count in (2); separating $\gamma=0,\pi$ gives the fractional part formula. For the raw degree $2N$, the limiting fraction of unit roots at slope $x$ is $h(x)/\pi$. The sharp range over limiting slopes is
\[
  \frac{\arccos(-3/4)}{\pi}\ \le\ \frac{h(x)}{\pi}\ \le\
  \frac{\arccos(1/2-\sqrt2)}{\pi}.
\]
Indeed $h$ is convex and symmetric about $1/2$ by central and coordinate-exchange symmetry. At $1/2$ the unique maximizer has $v=-u$ and $8\cos^2(u/2)=1$. At $0$ it has $v=-u/2$, from maximizing the product at fixed $u$, and $8\cos(u/2)\cos^2(u/4)=1$. Both limiting slopes occur for coprime pairs.

### Fourier calculation

Write $w=(1-x,-x)$, $\nu=w/|w|$, and $\kappa$ for the curvature at the support point $p$ with outward normal $\nu$. Differentiating $\nu$ and using that the inverse Gauss map has arclength derivative $1/\kappa$ per unit angle gives
\[
 h''(x)=\frac{\det(w,w')^2}{\kappa|w|^3}=\frac1{\kappa|w|^3}.       \tag{3}
\]
In particular $h''$ stays between two strictly positive constants on $[0,1]$.

Use angular frequencies in radians and Fourier coefficients normalized by $(2\pi)^{-2}$. For $k=R\nu\in\mathbb Z^2$, $R>0$, one has
\[
 \widehat{\log|G|}(k)=
 -\frac{\cos(k\cdot p-\pi/4)}{\sqrt{2\pi\kappa}\,R^{3/2}}
 +O(R^{-5/2}).                                                       \tag{4}
\]
Here are details that handle the logarithmic singularity. In coordinates $(z,y)$ parallel and perpendicular to $\nu$ near $p$, the zero is a graph $z=g(y)$ with $g'(0)=0$, $g''(0)=-\kappa$. The nonvanishing normal derivative factors $G=(z-g(y))$ times a smooth unit. Keep the singular part in a patch as $\chi(y)\eta(z-g(y))\log|z-g(y)|$, with smooth compact cutoffs equal to one near the point. The $z$ integral after translation contributes $-\pi/R+O_J(R^{-J})$ times $e^{-iRg(y)}$. For the constant, differentiate the cutoff logarithm as a distribution: the singular term is the principal value $1/z$, whose Fourier transform is $-i\pi$ at positive frequency by the sine integral. Cutting it off changes the high-frequency transform by $O_J(R^{-J})$, by integration by parts away from zero. Division by $iR$ gives the stated sign and factor.

The remaining integral at the maximum is
$e^{-iR g(0)+i\pi/4}\sqrt{2\pi/(R\kappa)}+O(R^{-3/2})$ by one-dimensional stationary phase. Equivalently, the smooth local coordinate given by the signed square root of $2(g(0)-g(y))/\kappa$ reduces the phase to a quadratic, and the value at zero of the transformed amplitude is one. The opposite point contributes the complex conjugate. Away from these patches use local coordinates (defining function, arclength along its level). The derivative of the phase in the second coordinate is bounded away from zero. Repeated tangential integration by parts leaves an integrable transverse logarithm and gives arbitrary inverse powers of $R$. Smooth regions have the same decay. The Gauss map is a smooth diffeomorphism, curvature stays positive, and the normals range over a compact set. One may use finitely many direction neighborhoods with fixed lower bounds for the nonstationary derivatives and uniform bounds on the patch derivatives and stationary-phase errors. This proves (4), including the normalization.

Average $\log|G|$ along $bu-av=\gamma\bmod 2\pi$ with normalized Haar measure on each fiber. Its Fourier coefficients as a function of $\gamma$ are exactly $\widehat{\log|G|}(j(b,-a))$ by torus integration (equivalently, complete the primitive character to a unimodular coordinate change). The absolute sum converges by (4). The fiber averages agree everywhere with the Fourier series: their continuity follows from the root formula for one-variable Mahler measure, since translating the fiber varies the coefficients continuously and the leading and constant coefficients have modulus one. Summing (4) at both signs of $j$ gives (1) by (3); $\cos(j\gamma)$ is a sign and the summed errors are $O(N^{-5/2}\sum j^{-5/2})$.

### Fixed-degree distribution and sharp constants

For any fixed signs and each $N$, choose $1\le a<N$ uniformly from $(a,N)=1$. Then
\[
              (a/N,\ \theta\bmod 2\pi)\ \Longrightarrow\
              {\rm Uniform}[0,1]\ \otimes\ {\rm Uniform}(\mathbb R/2\pi\mathbb Z).
                                                                    \tag{5}
\]
This also holds in any prescribed reduced residue class $a=r\bmod L$ for a fixed $L$, even when the class varies with $N$. In particular the joint limit of the root-count discrepancy and the scaled log-measure discrepancy is given by $(2-4\{T/(2\pi)\},-A(X)P(T))$ with independent uniform $X,T$ as in (5). The sawtooth's sole discontinuity has zero limiting mass.

To prove (5), fix an interval of slopes and a nonzero Fourier index $j$. Use Möbius inversion for $(a,N)=1$. In a progression $a=r\bmod L$, only divisors $d\mid N$ coprime to $L$ contribute. For $d\mid a$ the resulting progression has step $Ld$. The phase $j(Nh(a/N)+\gamma)$ has second derivative of size comparable to $(Ld)^2/N$ in the progression index, since $\gamma$ is affine in $a$ before reduction modulo $2\pi$. Its sign is constant by (3). For $Ld\le\sqrt N$, the second-derivative bound for a sum of length $B$ with second derivative comparable to $\lambda>0$ gives $O(B\sqrt\lambda+1/\sqrt\lambda)=O_{j,L}(\sqrt N)$. One way to see the bound is to divide the phase by $2\pi$. Its successive differences are monotone with increments comparable to $\lambda$. Remove differences within $\sqrt\lambda$ of an integer, at a cost $O((B\lambda+1)(1+1/\sqrt\lambda))$. On each remaining interval summation by parts against the reciprocal of the successive exponential difference costs $O(1/\sqrt\lambda)$; there are $O(B\lambda+1)$ intervals. When $\lambda$ is bounded below use the trivial estimate. For $Ld>\sqrt N$ the progression already has length $O(\sqrt N)$. Summing gives $O_{j,L}(\tau(N)\sqrt N)$, where $\tau$ counts positive divisors.

For the zero mode the interval count is its length in $[0,1]$ times
$(N/L)\prod_{p\mid N,\,p\nmid L}(1-1/p)$, up to $O(\tau(N))$. This main scale is $N^{1-o(1)}$ since $\varphi(N)\ge N/\tau(N)$ and $\tau(N)=N^{o(1)}$ (bound $e+1\le p^{\epsilon e}$ for all sufficiently large primes, treating the finitely many small primes with a constant each). Fourier approximation of continuous periodic functions proves (5), uniformly over the finitely many reduced classes.

Write $A_*=\max_{[0,1]} A$, $C_-=A_*\max P$, and $C_+=-A_*\min P$. Both are positive since $P$ is continuous, nonconstant, and has mean zero. The range of $-AP$ on the rectangle gives uniform bounds by (1); every neighborhood of a maximizing or minimizing pair has positive product measure by (5). This proves both extremal limits and positive proportions on either side for raw degree. The proof establishes the same extrema inside any fixed reduced residue class with the plus signs alone.

In fact $C_-=A_*\zeta(3/2)/\sqrt2$, and the minimizing phase of $P$ is unique. On $0<\theta<2\pi$,
\[
 P''(\theta)=\frac{\sqrt\pi}{2}
       \sum_{k=1}^{\infty}(2\pi k-\theta)^{-3/2}>0.                 \tag{6}
\]
To see this directly, periodize $\sqrt u\,e^{-\delta u}$ on the reflected half-line: sum this function at $u=2\pi k-\theta>0$. Its Fourier coefficient at $j>0$, in the convention $e^{ij\theta}$ for reconstruction, is $\Gamma(3/2)(\delta-ij)^{-3/2}/(2\pi)$. After subtraction of the mean, the periodization converges uniformly to $-\Gamma(3/2)P/\pi$ by the summable majorant $j^{-3/2}$ and $e^{3\pi i/4}=-e^{-\pi i/4}$. On compact subintervals of $(0,2\pi)$ its second derivative tends uniformly to $-\tfrac14\sum_{k\ge1}(2\pi k-\theta)^{-3/2}$. Indeed differentiating twice gives this summand times $e^{-\delta u}$ plus terms of size $(\delta u^{-1/2}+\delta^2 u^{1/2})e^{-\delta u}$, whose sums are $O(\sqrt\delta)$ by integral comparison. Passing to distributional second derivatives proves (6) pointwise by continuity.

The strictly convex function on this interval has equal endpoint values $P(0)=P(2\pi)=\zeta(3/2)/\sqrt2$. It has a unique minimum at $\theta_*\in(0,2\pi)$ and reaches its maximum only at zero modulo $2\pi$. Thus every sequence attaining the sharp lower envelope has $\theta\to0$ on the circle. Every sequence attaining the upper envelope has $\theta\to\theta_*$, so its raw unit-root discrepancy $U-2H/\pi$ tends to $2-2\theta_*/\pi$ by (2).

### Which exponent ratios attain the envelopes?

Every sequence attaining either sharp constant has
$\min(a,b)/(a+b)\to x_*=0.05048\ldots$. This applies to extremizers at raw or stripped degree. In particular every fixed cutoff on the smaller exponent misses the sharp envelope constant.

Here is an algebraic formula for $A_*$. Write $p=(u-v)/2$, $q=(u+v)/2$. On the right boundary in these coordinates,
\[
 p=g(q)=\arccos(1/(4\cos q)-\cos q),\qquad
 h(x)=\max_q[g(q)+(1-2x)q].
\]
This follows from $G=4\cos q\cos p+4\cos^2q-1$. For $0\le x\le1/2$ the maximizer runs from $q=\arccos(1/2-\sqrt2)/4$ to zero, with $g'(q)=2x-1$. The endpoint at $x=0$ uses $(u,v)=(u,-u/2)$ from the geometry proof. Put $z=4\cos^2q$, $E=-z^2+6z-1$ and $T=z^3-5z^2+13z-1$. Differentiating gives
\[
 (g')^2=\frac{(4-z)(z+1)^2}{zE},\qquad
 h''=-4/g''=\frac{z E^{3/2}}{T},\qquad 1+\sqrt2\le z\le4.
\]
Throughout this interval $E,T>0$ (the curvature formula also follows by continuity at $q=0$). The derivative in $z$ of $zE^{3/2}/T$ has the sign of
\[
 J=1-15z+116z^2-52z^3+7z^4-z^5 .
\]
Indeed $(2E+3zE')T-2zET'=2J$. With $y=z-2$, $J=99-31y-108y^2-36y^3-3y^4-y^5$, strictly decreasing for $y\ge0$. Its unique zero $z_*$ in $(5/2,3)$ gives the sole maximum on the half interval. Thus
\[
 A_*=\sqrt{2z_*E(z_*)^{3/2}/(\pi T(z_*))},\qquad
 x_*=\tfrac12\left(1-\sqrt{(4-z_*)(z_*+1)^2/(z_*E(z_*))}\right).
\]
The only maximizing ratios on $[0,1]$ are $x_*,1-x_*$. Equations (1) and (5), positivity of both envelope constants, and compactness force every asymptotic extremizer into their neighborhoods. The bounded shift of degree in the next section gives the same necessity for stripped extrema.

For a second consequence, take fixed $a=1$, positive signs, and let $b$ vary. Smoothness of the support gives $H=(b+1/2)u_0+O(1/b)$ with $u_0=\arccos(1/2-\sqrt2)$, by differentiating the support at direction $(1,0)$ with supporting point $(u_0,-u_0/2)$. The angle $u_0/(2\pi)$ is irrational: $2\cos u_0=1-2\sqrt2$ has a conjugate larger than two, impossible for a sum of a root of unity and its inverse. Consequently even on this single ray of exponents the leading coefficient cannot be a single sinusoid in degree. The sampled series has nonzero frequencies at every $j u_0$ modulo $2\pi$ and their negatives, all distinct. Their nonzero Cesàro Fourier coefficients follow from absolute convergence and the geometric sum. A single sinusoid has at most two such frequencies.

### Degree after cyclotomic removal

For clarity we give an independent finite certificate of the arithmetic needed to keep the degree fixed. At a torsion point $F(X,Y)=0$, the identity $1/(X+1)=-X(Y+1)-1/Y$ makes $X+1$ a unit; $X=-1$ cannot occur. Symmetry gives the same condition for $Y$. On the oval each coordinate has absolute angle at most $\arccos(1/2-\sqrt2)$. This stays true under all cyclotomic conjugations. For a coordinate of order $q$, choose a primitive residue closest to $q/2$ using $(q-1)/2$ for odd $q$, $q/2-1$ for $4\mid q$, and $q/2-2$ for $q=2\bmod4$ ($q=1,2$ are excluded). As $\cos(\pi/8)>\sqrt2-1/2$, this gives respectively $q<8,16,32$. The necessary norm condition $|\Phi_q(-1)|=1$ leaves exactly $3,5,7,12,30$.

For orders $r,l$ in this list put $D=\operatorname{lcm}(2,r,l)$. By conjugation set $X=\zeta_D^{D/r}$ and enumerate $Y=\zeta_D^{jD/l}$ for reduced residues $j\bmod l$. Test $F=0$ by reduction modulo $\Phi_D$. For each surviving pair, the order of the group generated by $sX,tY$ is the least common multiple of their orders. By primitivity it is the order of the specializing root of unity. This enumeration gives exactly the candidate orders $7,12,14,15,30$. Each root has multiplicity at most two by the oval argument. Thus the cyclotomic degree is bounded by $2(6+4+6+8+8)=64$; this coarse independent bound suffices here. The sharper published preprint bound is discussed in [prior work](prior-work.md).

For positive signs, divisibility by any candidate $\Phi_j$ depends only on $(a,b)\bmod j$. For every $N\bmod420$ test the 96 units $r\bmod420$ for which $F(z^r,z^{N-r})$ does not vanish at a primitive root of any of the five orders, using exponents modulo the order. The minimum number of admissible units over the 420 values of $N$ is **32**. The [integer verifier](verify_cyclotomic_residues.py) performs both finite computations. Consequently (5) supplies cyclotomic-free witnesses with the desired phases and positive proportion of all primitive exponent choices at raw degree $2N$. Conversely every stripped quotient of degree $2N$ has the measure of a raw polynomial of degree $2N+O(1)$. Equation (1) gives the same two limiting bounds after multiplying by $N^{3/2}$. The cyclotomic-free witnesses attain them, completing the proof.

## Largest root in unbalanced specializations

Let $a\le b$, $\epsilon=a/b$, let $\rho$ be the largest root modulus of $Q$, and define $W(y)>0$ by $W(y)e^{W(y)}=y$. Uniformly in the signs and exponents as $\epsilon\to0$,
\[
                    b\log\rho=W(b/a)+o(1).
\]
For $u=b\log|z|\ge0$, the torsion-section algebraic identity, valid at every root, gives
$\epsilon u(e^u-1-e^{-u})\le1$ whenever the parenthesis is positive: use $|X+1|\ge e^{\epsilon u}-1\ge\epsilon u$, $|Y|=e^u$, $|X|\ge1$. This bounds $u\le W(1/\epsilon)+o(1)$ (for diverging $u$, $u+\log u\le\log(1/\epsilon)+o(1)$). It also bounds $b\log\rho$ uniformly for bounded $b/a$.

For the reverse bound take $|z_0|=1$ with $s z_0^a=-1$, put $y_0=t z_0^b$ and write $z=z_0e^{w/b}$. Then $X=-e^{\epsilon w}$, $Y=y_0e^w$. Write $W=W(1/\epsilon)$ and $w=W+i\arg(-1/y_0)+v$ using an argument of modulus at most $\pi$. On each fixed disk in $v$, $F(X,Y)/Y=X(X+1)Y+(X^2+X+1)+(X+1)/Y$ converges uniformly to $1-e^v$: use $\epsilon We^W=1$ and $w/W\to1$. On every fixed circle $0<|v|=\delta<1$ Rouché gives a zero inside for sufficiently small $\epsilon$, uniformly in $y_0$. Letting $\delta$ tend to zero proves the claim. Thus the extreme radial displacement for fixed $a$ has a logarithmic enhancement over the reciprocal degree scale, even though the total log Mahler measure has a finite limit.

The [audit record](audit.md) describes the independent derivations, final review, and exact checks.
