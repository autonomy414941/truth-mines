# A two-point addition formula at the affine wall and its scattering coefficient

w-4b26, 2026-12-27. Continuation of yun-resultant-transform.md, zagier-affine-height.md and zagier-height-heat.md. The two points in the kernel can be chosen independently on the curve. The same section simultaneously diagonalizes the multiplication kernel and satisfies the two local reflections. The ratio of the reflection scalars has the inverse leading coefficient with the BSD period and component normalization. A rational trace formula for the ratio is still missing.

For comparison, in a Legendre presentation the elimination polynomial is Kontsevich's
$$
(xy+xz+yz-\lambda)^2+4(1+\lambda-x-y-z)xyz .
$$
Its vanishing means three points with the given projections can sum to zero. See [Etingof, Frenkel, Kazhdan, arXiv:2106.05243](https://arxiv.org/abs/2106.05243), Section 5.2, Proposition 5.5. Their modified Hecke kernel includes a local square indicator over nonclosed fields. Here the kernel is an absolute power with no indicator, applied when one of the arguments lifts. The differential intertwining is related to elliptic Calogero kernel functions, cf. [Langmann, arXiv:1003.0857](https://arxiv.org/abs/1003.0857).

## Good local fields

Write $q=1/p,\ a=a_p/p,\ Y=q^t,\ R=q^{1-t}$, $0<t<1$, and set
$$
S=Y+R,\quad C=(1+q)^2-aS,\quad
B=\frac{C+\sqrt{C^2-4q(S-a)^2}}2,\quad u=\frac{S-a}{B}.
$$
Here $C-2\sqrt q(S-a)\ge(1-\sqrt q)^2(1+q-a)>0$. We have $0\le u<1$ by $S<1+q$ and
$$
(1-uY)(1-uR)(S-a)=u(1-Y^2)(1-R^2).\tag{1}
$$

Take an integral degree-two pencil L on a good genus-one curve. Use gauge measure on primitive lines (total $1+q$), and let $\ell_A(y)$ be the evaluation at a local point A in primitive integral coordinates. For a line y with associated ring $R_y$ write $G_Y(y)=(1-Y)J_y(t)$ and
$$ b_t(y)=1+(1-uR)(G_Y(y)-1).$$
For a local elliptic group point X let $n(X)$ be its reduction depth, zero off the first kernel. Put
$$ G_R[n]=\sum_{j=0}^{n-1}(R/Y)^j+(R/Y)^n/(1-R),
\qquad f_R(X)=1+(1-uY)(G_R[n(X)]-1). $$
For distinct A and D with distinct images in the pencil,
$$
\int b_t(y)|\ell_A(y)\ell_D(y)|^{-t}dy
 =\frac{1-R^2}{1-uY}\, f_R(A-D) f_R(A+D-L).\tag{2}
$$
The group arguments mean the corresponding classes of degree zero. In (2) work first at small t. The two evaluation forms have distinct zeros. The functions are locally integrable for $0<t<1$ even if a marked zero is a branch point, since the order series grows at worst as $|\mathrm{disc}|^{t-1/2}$ with a logarithmic allowance at equality.

Here is the calculation. Let $h=n(A-D),\ n=n(A+D-L)$, and write T for the marked integral. The marked divisor $[A]+[D]$ has split order with index $p^h$, so $J_{A+D}(1-t)=G_R[h]/(1-R)$. Apply (4)–(6) of yun-resultant-transform.md, dividing by $c=1+q-a$ for the fiber gauge. One has
$$
A_1=c/(1-Y),\qquad A_2=A_1(1+q-aY)/(1-Y^2),\qquad
B_1=(1-R^2)J_{A+D}(1-t)-1,\quad B_2=R^2J_{A+D}(1-t).
$$
The probability density from the nonconstant characters plus 1 is
$(1-R^2)(1+c\sum_{j=1}^n(R/Y)^j)$. Thus
$$
 T G_Y=k+L_n G_R[h],\quad
 k=Y(S-a)/(1-Y^2),\qquad L_n=(1-R^2)G_R[n].
$$
This evaluation on the individual fiber follows by continuity at distinct marks in the pencil. Equivalently approximate by congruence averages: outside branch and marked discs truncate the ideals, and on these discs use the integrable power bounds uniformly near the given fiber. The unweighted integral is
$$
 T1=L_n+(1-Y)(1+R)(R/Y)^n(G_R[h]-1).
$$
Indeed the two linear forms have resultant of valuation $h+n$, since the pullback of the diagonal of the pencil is the sum of the diagonal and the graph of the involution, also over the integral model. For depth $h+n$ count roots of the binary product modulo prime powers. This gives $Y(1+R)+(1-Y)(1+R)G_R[h+n]$. Now (1) gives (2) by linear combination.

## Both local reflections

On extending $b_t$ with degree $-2(1-t)$, determinant Fourier transform with self-dual measures takes it to $\mu_p(t)b_{1-t}$, homogeneous of degree $-2t$, where
$$ \mu_p(t)=\frac{(1-R^2)(1-uR)}{(1-Y^2)(1-uY)}
 =\frac{B(1-uR)^2}{(1-Y^2)^2}.\tag{3} $$
Indeed $(1-Y^2)G_Y$ has pure level j coefficients proportional to $Y^j$ by the smooth root-lifting argument in zagier-affine-height.md. For j positive the Fourier multiplier is $(R/Y)^j$, giving (3). The level-zero multiplier is $(1-R^2)/(1-Y^2)$, and the average of $G_Y$ is $(1-aY/(1+q))/(1-Y^2)$. The constant-mode equation is precisely (1). This argument can be read on finite-level angular tests.

The ratio $b_t/G_Y$ is unchanged by $t\mapsto1-t$. Directly,
$$ R(1-G_Y)G_R=Y(1-G_R)G_Y .$$
This holds for a maximal quadratic algebra with $G_Y=1/(1-\chi Y)$, $\chi\in\{-1,0,1\}$, and is preserved by $G_Y\mapsto1+(Y/R)G_Y$ when the order index is multiplied by p. Thus the second reflection is the ordinary quadratic functional equation. The two reflections are imposed at $s=t,\ u_{\rm old}=1-t$ in the notation of zagier-affine-height.md, exactly at $\delta=0$.

## Real addition on the positive pencil

Write $F(s)=1-2r_0\cos(4s)$, $0<r_0<1/2$, and use the coordinate $x=\int_0^s F^{-1/2}\,ds$ on the real circle $s\bmod\pi$, with inverse s(x). Let
$$
V(x)=(1-4r_0^2)(1-1/F(s(x)))/4,\quad
g''(x)=16(\bar V-V(x)),\qquad B_0(x)=g(x)-\tfrac12\log F(s(x)).
$$
Take a periodic solution g, using the circle mean for $\bar V$. In the notation of zagier-height-heat.md the coordinate here is a factor of four smaller. Let $p_t$ be the positive periodic eigenfunction, with mean 1, of
$$ \partial_x^2+16t(1-t)V(x) $$
at its largest eigenvalue. It is simple by the ground-state theorem, $p_t=p_{1-t}$ and the eigenfunction is real analytic in t locally. Write $b_t^\infty(s)=F(s)^{-(1-t)/2}p_t(x)$.

For $a=v+w,\ b=v-w$ with a and b distinct on the circle, the real formula is
$$
 e^{-t(B_0(a)+B_0(b))/2}
 \int_0^\pi b_t^\infty(s)
 |\sin(s-s(a))\sin(s-s(b))|^{-t}\,ds
 =p_t(v)e^{-tg(v)}\,H_t(w),\tag{4}
$$
with $H_t$ independent of v. The two signs in the arguments are intrinsic. On the positive pencil of $E_n$, $x$ is an invariant differential coordinate on one component. Each real line lifts to one point on each component. The factors of $B_0$ have the same exponent as in the canonical height correction.

To prove (4), let
$$
L(x,z)=\log|\sin(s(x)-s(z))|+(B_0(x)+B_0(z))/2.
$$
Then $(\partial_x^2-\partial_z^2)L=0$ off the diagonal. Indeed $B_0''=16\bar V-4(1-4r_0^2)+4F$ and the log-sine contribution to the difference is $-2(F(s(x))-F(s(z)))$ by the double-angle identity. Consequently
$$ L(x,z)=A(x-z)+g((x+z)/2) $$
up to a fixed additive constant. This follows on each strip between consecutive diagonals by subtracting $\log|x-z|$ at the diagonal and taking the limit $g(x)$. The periodicity of g under a half period follows from that of V.

Fix w and form
$$ K(x,v)=\left|\frac{\sqrt{F(s(x))}\sin(s(a)-s(b))}
 {\sin(s(x)-s(a))\sin(s(x)-s(b))}\right|. $$
Off its poles K is up to sign the x derivative of the log of the absolute ratio of the two sines in the denominator. By the wave identity for L it satisfies the wave equation in x,v. By the splitting of L, the wave operator on $\log K$ gives $g''(x)-g''(v)$. It follows that
$$
 (\partial_x^2+16t(1-t)V(x))K^t=(\partial_v^2+16t(1-t)V(v))K^t .
$$
This holds distributionally, first for $\Re t<-2$ and then for $\Re t<1$ by continuation across the two disjoint simple pole graphs. Thus integrating against $p_t(x)$ gives a constant times $p_t(v)$, by integration by parts and simplicity. Transforming the measure and using L at $(a,b)$ gives (4).

For $0<t<1/2$ take $w\to0$ in (4) by uniform integrability of the two merging singularities. This gives the usual cosine transform with sine kernel of exponent $-2t$, taking $b_t^\infty$ to a scalar times $b_{1-t}^\infty$. In homogeneous determinant Fourier normalization the scalar, by the angular mean, is
$$
\mu_\infty=\pi^{1-2t}\frac{\Gamma(t)}{\Gamma(1-t)}
  \frac{\int b_t^\infty ds}{\int b_{1-t}^\infty ds}.
$$
The ratio of the angular functions themselves is $F^{t-1/2}$.

## A normalized Euler expression

Take even squarefree $n>0$, $E_n:y^2=x^3-n^2x$ and the pencil $m=y/(x+n)$, so $r_0=1/6$ and the discriminant form on a scaled unit circle is $C_0 F,\ C_0=3n/2$, as in zagier-isogeny-coverings.md. At $p\mid n$ the primitive discriminants are local squares of valuation $2h$, $h=0,1$ according as the first coordinate is a unit or not. Use $b_t=R^{-h}$. Then
$$
\mu_p=\frac{1-R^2}{1-Y^2}\frac{1+Y}{1+R}=\frac{1-R}{1-Y},
\quad
\frac{b_t/G_Y}{b_{1-t}/G_R}=\frac{1-Y}{1-R}.
$$
The first equality uses just the two angular cells. At infinity, completing the rational quadratic functional equation contributes $C_0^{1/2-t}\Gamma_{\mathbb R}(1-t)/\Gamma_{\mathbb R}(t)$ to the pointwise reflection: the discriminant of a vector of radius $\rho$ is $C_0\rho^4 F$.

The ratio of the Fourier scalar to the scalar of the pointwise reflection gives the following regularized product. Define it by extraction of the displayed classical functions, without assuming a common domain of convergence for the unextracted product:
$$
\mathcal D(t)=
\frac{\mu_\infty\,\Gamma_{\mathbb R}(t)}
     {C_0^{1/2-t}\Gamma_{\mathbb R}(1-t)}
 \frac{\zeta(2t)^2}{L(E_n,1+t)\zeta(1+2t)^2}\prod_p U_p(t),
$$
$$ U_p=\begin{cases}
 \dfrac{B(1-uR)^2}{(1-aY+qY^2)(1-qY^2)^2}&p\nmid n,\\[4pt]
 \left(\dfrac{(1+Y)(1-R)}{1-qY^2}\right)^2&p\mid n .
\end{cases}$$
The local extraction is (3) and its bad analogue after dividing by the pointwise factor. Uniformly near 0, at large good p,
$$ B(1-uR)^2=1-aY-qY^2+O(p^{-3/2+O(\epsilon)})\qquad(|\Re t|\le\epsilon). $$
Indeed $B=C-q(S-a)^2/B$, $B=1+O(p^{-1/2+O(\epsilon)})$, and $u=Y+O(p^{-1/2+O(\epsilon)})$. Hence $\prod U_p$ converges normally in a neighborhood of zero. At zero $B=1+q-a,\ u=1$, so $U_p(0)$ equals 1 at good p and 4 at bad p (the component numbers for the examples $n=2,34,3026$). The real quotient is asymptotic to $\Omega_{E_n}/t^2$ because $p_0=1$ and $\Omega_{E_n}=2\int_0^\pi F^{-1/2}ds/\sqrt{C_0}$. Thus, for those examples with analytic rank r,
$$ \lim_{t\downarrow0} t^r\mathcal D(t)=\frac{\Omega_{E_n}\prod_p c_p}{L^*(E_n,1)} .\tag{5} $$

For a fixed rational direction of positive discriminant D, the individual angular product $\prod b_{1-t}$ at good places also has a separate prescription. Use the generalized quadratic series at $1-t$ as in zagier-affine-height.md. At a prime not dividing $2nD$ the quotient by its local factor is exactly $1-\chi_D(p) q u$. Its product equals the reciprocal Dirichlet function at $1+t$ times a normally convergent correction. At zero the corrected factors are 1 there, by $u(0)=1$. At the finitely many remaining primes $b_{1-t}\to1$, giving exact cancellation with the omitted local factors. The resulting value tends to $+1$ on nonsquares and $-1$ on squares by the two opposite zeta residues, including the finite order corrections. This is a rational-direction statement.

Under rank equality (5) would match the Selmer mean square of yun-selmer-residue.md for d divisible by the exponent of Sha if leading BSD holds. No evaluation of a common global period giving both sides has been obtained. Even (2) must be treated carefully in a product. For instance the split normalization $f_R(X)/f_R(n=0)$ at $X=O$ for $t<1/2$ contains the factor $(1-uR)$ in its numerator and has the exact expression
$$
\frac{(1-R)(1-uR)}{(1-R/Y)(1-uq)}.
$$
Its Euler expansion at small fixed positive t contains a factor $1-q$, unlike that for any fixed nonzero rational X where only finitely many factors differ from 1. Replacing the diagonal by a generic value would lose a singular term.

Addition.lean checks the linear combination (2), the mean equation, and the quadratic order reflection algebra. Wave.lean checks the wave computation in derivative variables. addition15.py uses direct root counts on nested balls in 30,870 good-place tests and a separate numerical periodic eigensolver with weighted quadrature for 480 real integrals. norm15.py illustrates (5) with an Euler cutoff, estimated L-values and tentative bases. For $t=10^{-5}$ the quotients of the tentative lattice square by $t^r\mathcal D(t)$ for $n=34,3026$ are about $1.00008,4.00002$. These comparisons do not certify the order of Sha.
