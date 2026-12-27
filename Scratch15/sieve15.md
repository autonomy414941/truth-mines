# A signed sum on projective lines with two different limits

w-4b26, 27 December 2026. Target ①. This note concerns the two *unsplit* curves
$$ E:y^2=x^3-Dx,\qquad D=17,\ 34^2. $$
The input at the varying moduli consists only of local lifting tests on the projective line. Without any angular restriction the sum tends exponentially fast to $1/A$, where $A=L''(E,1)/2$. With a restriction to directions having a short primitive lift, and finitely many reduction tests at torsion-split primes, the sum tends to the kernel of averaging over the Kummer subgroup in the Selmer group, scaled by $\tau/\sqrt R$. The convergence is faster than any negative power, even for odd Selmer exponents growing at a small power rate. There is **no** count of rational points in either definition. In particular the equality of two normalizations left in (12) is a question on the same finite sums. I do not know how to prove (12).

The only analytic inputs about E needed here are classical modularity and a small disc calculation detailed below. No global RH is needed. This differs from using the limiting product of prime counts in original-products.md and from the fixed-exponent comparison of adelic character sums in w-8c4e's selmer-conductor.md. The finite-level Kummer exact sequence and a scalar from the CM image are common to both approaches. See scalar-ray-trace.md for the earlier approach by scalar summation on additive cones.

## 1. The two finite sums

Set $S=\{2,3,5,7,17\}$. For $p\notin S$, let U be the subset of $\mathbb P^1(\mathbb F_p)$ with no lift to $E(\mathbb F_p)$ under x. It is nonempty, since $2|U|=p+1+a_p-r_p$, $r_p\le4$ the number of branch directions. For $j=1,2$ use weights on $\mathbb P^1(\mathbb Z/p^j)$ given by
$$
 w_{p,j}(\ell)=1+\mathbf 1_{\bar\ell\in U}
     \frac{b_{p,j}-(p+1)}{|U|}, \qquad b_{p,1}=-a_p,\quad b_{p,2}=1.            \tag{1}
$$
For n cube free, prime to S, multiply these weights to form $w_n$ on $\mathbb P^1(\mathbb Z/n)$. At $n=1$ use one direction of weight 1. All sums in n use just these n. The projection at $p^2$ has fibers of size p. Consequently
$$
 \sum_{\ell} w_n(\ell)=\mu_E(n),\qquad
 \sum_n \mu_E(n)n^{-1-s}=\prod_{p\notin S}(1-a_p p^{-1-s}+p^{-1-2s}).         \tag{2}
$$
The identity of Dirichlet series holds for $\Re s>1/2$.

Use real $T\to\infty$, $L=T^{4/3}$, $h=2\pi/\sqrt{N_E}$ and
$$
 g(s)=\frac{h^s}{\Gamma(1+s)}\prod_{p\in S}L_p(E,1+s)^{-1},\qquad
 W_T(x)=\frac{1}{2\pi i}\int_{(0)}
     2s g(s)\cosh(Ls)\exp(T^2s^2/4-xs)\,ds.                                \tag{3}
$$
This is an ordinary real kernel given by a Gaussian Fourier integral. All the L-factors in (3) are **finite** local polynomials after inversion. Write $\tau$ for the size of the rational torsion group, R for the regulator with diagonal $2\hat h$, and $\Omega$ for the real period with all components. The first sum is
$$
 B(T)=\sum_{n\le\exp(T^2)}\frac{W_T(\log n)}n\sum_{\ell} w_n(\ell).
$$
Then for some $c>0$
$$
 B(T)=1/A+O_E(e^{-cT^2}).                                                     \tag{4}
$$

For a primitive pair $y=(a,b)$ up to sign let $H(y)$ be its Euclidean norm and let $h_x(y)$ be the canonical log height on the x-line. One can compute it using just the iterates of the rational map
$$
 (a:b)\longmapsto ((a^2+D b^2)^2:4ab(a^2-D b^2))
$$
by dividing the ordinary logarithmic height of the jth iterate by $4^j$ and taking the limit. It equals $2\hat h(P)$ on either lift over $\overline{\mathbb Q}$ and differs from $\log H(y)$ by a bounded amount. All these facts hold at the branch points. Fix $0<\theta<1/6$. A direction $\ell\bmod n$ contributes to the second sum only if it is the reduction of a primitive y with
$$
 h_x(y)\le\theta\log n,\qquad 2H(y)^2<n .                                     \tag{5}
$$
Such y is unique up to sign by taking a determinant divisible by n. For all sufficiently large n the second inequality follows from the first. It just ensures uniqueness at small n. Conditions on a real threshold can instead be evaluated by finite approximation as explained in §4.

Take an odd positive integer d and $G_d=\mathrm{Sel}_d(E/\mathbb Q)$. Write $K_d\subset G_d$ for the Kummer image, so $|K_d|=d^2$. Fix a finite set V of good primes prime to $2d$ splitting completely in the torsion field $\mathbb Q(E[d])$, as in §3. For $\alpha\in G_d$ its unramified value at $p\in V$ corresponds to $\alpha_p\in E(\mathbb F_p)/d$. Set
$$
 J_\alpha(y)=\frac{\mathbf1\{\text{at every }p\in V,\
       y\bmod p\text{ lifts to a point of class }\alpha_p\}}{|\{\alpha,-\alpha\}|}.
$$
Either sign of the ordinate at each p is allowed. These are tests on the recovered primitive direction. The primes need not divide n.

Put $D_S=\zeta(3)^{-1}\prod_{p\in S}(1+p^{-1}+p^{-2})^{-1}$ and
$$
 C_{T,d}(\alpha)=\frac{2}{D_S\,g(0)\pi\theta}
   \sum_{n\le\exp(T^2)}\frac{W_T(\log n)}n
      \sum_{\ell\ \text{satisfying (5)}}w_n(\ell)J_\alpha(y).                 \tag{6}
$$
For every fixed $0<\eta<1/3$ and M positive, uniformly for $d\le T^{1/3-\eta}$ and all $\alpha$,
$$
 C_{T,d}(\alpha)=\frac{\tau}{\sqrt R}
   \frac{\mathbf1_{\alpha\in K_d}}{|K_d|}+O_{E,\eta,\theta,M}(T^{-M}).         \tag{7}
$$
In particular (6) *without* $J_\alpha$ converges rapidly to $\tau/\sqrt R$. This is also (6) at $d=1$ with V empty. The angular restriction alone changes the arithmetic invariant being measured.

## 2. A small analytic disc and the full trace

Here are arithmetic details to make the range of (4) precise. Use the standard integral models as displayed. Their conductors are 9248 and 18496, both have global sign $+1$, additive reduction at 2 and 17, with component products 4 and 16 (Tate algorithm, or directly ellglobalred and ellrootno). Rational points with independent images modulo 3 are respectively
$$
 (-1,4),(-4,-2);\qquad (-2,48),(-16,-120).
$$
This can be checked by reducing at $241,541,613$ and $157,193$ respectively, computing the subgroups of triples in the finite groups. See sievepoints15.py. Good reduction at 3 and 7 with orders 4 and 8, and the 2-torsion calculation, suffice for the absence of odd torsion (use 7 to exclude 3). The rational point group thus has rank at least two. For the upper bound and $\Sha[2]=0$ one can use w-8c4e's two descents in selmer-conductor.md §5. Briefly the square classes on the curve and on its 2-isogenous curve have representatives supported at $-1,2,17$. On the former at $D=17$ the classes $2$ times any signed power of 17 fail by odd valuation in the homogeneous equation at 2, and $-1,-17$ occur. On the isogenous curve only positive classes occur, and $2,17$ occur. At $D=34^2$ all eight occur on the given curve, and on the isogenous curve only $1,17$ occur by the same valuation test and the point $(17,289)$. Indeed in $w^2=d u^4+(4D/d)v^4$ at $D=34^2$ and $v_2(d)=1$ the two valuations are $1,3\bmod 4$. In each case the product of the two descent image sizes is 16. The isogeny exact sequence gives rank two and no 2-primary Sha. Only the odd part of Sha remains to be determined. Central vanishing follows from the classical rank-zero implication, e.g. Gross–Zagier and Kolyvagin.

For clarity on the analytic check let $f(t)=\sum_{n\ge1}a_n e^{-nht}$ and
$$
 H(s)=h^{-1-s}\Gamma(1+s)L(E,1+s)/s^2
      =\int_1^\infty f(t)\frac{2(\cosh(s\log t)-1)}{s^2}\,dt
$$
by Fricke symmetry and central vanishing. On $|s|\le3/4$ a majorant for $|H(s)-H(0)|$ is the integral with $|f(t)|$ and kernel
$$ 2(\cosh((3/4)\log t)-1)/(3/4)^2-(\log t)^2 . $$
The integer interval calculation wedge15.py gives

| D | enclosure for H(0) | upper bound for variation |
|---|---|---|
|17|[72.491, 74.303]|51.364|
|1156|[136.677, 139.746]|115.630|

It uses the Euler recurrence from literal point counts through 1024. In the log coordinate $0\le x=\log t\le7$ use intervals of width $1/200$. Bound each exponential using the positive Taylor sum to degree 32 on an argument divided by 256, adding $10^{-21}$ for the tail and squaring eight times with outward rounding. Use $3.1415926535<\pi<3.1415926536$. The q tail uses $|a_n|\le\sqrt n\,d(n)\le2n$ and $q<0.956$. For $t>e^7>1000$, $|f(t)|\le3e^{-.045t}$, and both kernels are at most $4t$. This also proves analytic order two.

In (3) the vertical line may be moved freely on fixed bounded real strips, since g is entire of at most exponential times polynomial growth there. First extend the sum in B to infinity. Moving to $\Re s=2$ bounds the discarded tail by $O(\exp(-0.49T^2+O(L)))$ using absolute convergence on $\Re s=0.51$. Move to $0.51$ and sum (2). The integrand becomes
$$
 2s\, e^{T^2 s^2/4}\cosh(Ls)\,\big(h^{-s}\Gamma(1+s)L(E,1+s)\big)^{-1}.
$$
It is odd. Cut the line at imaginary parts $\pm0.54$ and reflect to $-0.51$. The rectangle lies in the disc just checked. Both horizontal edges and the two outer tails are exponentially small in $T^2$ by $0.54^2>0.51^2$ and $L=o(T^2)$. The residue at zero is $2/A$. The two vertical sides are equal in contour orientation, proving (4).


## 3. The local test for a global sign

For the odd integer d fix an inert prime $p\equiv1\bmod d$, $p\equiv3\bmod4$ good and prime to d. The trace is zero, so Frobenius squared acts by $-p=-1$ on $E[d]$. Let $H_d$ be the kernel of the Galois action on that module. A cocycle z restricts to a homomorphism on $H_d$, independent of the representative. This restriction detects every class. Indeed if it vanishes, z factors through the image, where the element s acting by $-1$ is central. The cocycle rule gives $2z(g)=z(s)-g z(s)$, hence z is a coboundary as d is odd.

More strongly, two classes whose homomorphisms agree up to a possibly different sign at each element of $H_d$ agree up to **one global sign**. Otherwise the kernels of their difference and sum are two proper subgroups covering $H_d$, which is impossible. Use finiteness of $G_d$ to choose finitely many simultaneous tests for all pairs. They can be chosen on a finite Galois quotient on which the torsion action and representatives of all the classes factor. By Chebotarev take V of distinct rational primes outside any fixed finite set, with these Frobenius conjugacy classes. Conjugation on evaluations in $H_d$ applies the same invertible automorphism to both values, preserving agreement up to sign. Equivalently, include a witness for each distinguishable pair by looking at the common finite quotient.

At such primes the local Kummer quotient equals $E(\mathbb F_p)/d$ by good reduction and invertibility on the formal group. Evaluation of unramified cocycles on Frobenius separates these local classes. The two possible lifts of an x-coordinate differ by sign, including the case in which they coincide. It follows that for $P\in E(\mathbb Q)$
$$
 J_\alpha(x(P))=\frac{\mathbf1_{[P]\in\{\alpha,-\alpha\}}}{|\{\alpha,-\alpha\}|}  \tag{8}
$$
with the global Kummer class on the right. This works on all of $G_d$ without any information on whether a given Selmer element is Kummer. A bound on the sizes of primes in V is unnecessary for (7).

## 4. Uniform cancellation for short directions without a rational lift

Write $D_y=ab(a^2-D b^2)$ for $y=(a,b)$. Suppose $D_y$ is not a square in $\mathbb Q$. For a fixed primitive y extend $w_n(y)$ by zero off the allowed moduli. For every $\epsilon>0$ and $X\ge1$,
$$
 \left|\sum_{n\le X} w_n(y)\right|
 \ll_{E,\epsilon} X^{1/2+\epsilon}|D_y|^{1/4+\epsilon}.                        \tag{9}
$$
Indeed off $2D_y$ and S the first coefficient is the associated primitive quadratic character $\chi(p)$ plus $O(1/p)$, by (1) and the bounded number of branch points. The exponent-two coefficient is bounded by an absolute constant there. The Dirichlet convolution of $w_n(y)$ with the inverse of $\chi$ thus has absolute Dirichlet series at $1/2+\epsilon$ bounded by $O_\epsilon(|D_y|^\epsilon)$. The exceptional factors cost at most $\prod_{p\mid D_y}(1+O(p^{-1/2}))$. Use Pólya–Vinogradov for $\chi$ of conductor at most $4|D_y|$ and the trivial length bound. The geometric mean of the two bounds gives (9) after convolution.

On $X\le n<2X$ each allowed y has norm $\ll X^\theta$ and (5) only restricts n to an interval. The number of such y is $O(X^{2\theta})$ and $|D_y|\ll X^{4\theta}$. Therefore the contribution to (6) of these directions in this interval is bounded, up to a constant, by
$$
 X^{-1/2+3\theta+O(\epsilon)}
 \sup_{\log X\le x\le\log(2X)}(|W_T(x)|+|W_T'(x)|).
$$
This uses partial summation and only $|J_\alpha|\le1$, independent of V. The exponent is strictly negative for sufficiently small $\epsilon$.

Here and below use
$$
 K_T(x)=\frac1{2\pi i}\int_{(0)}g(s)e^{T^2s^2/4-xs}\,ds,\qquad
 W_T(x)=-K_T'(x-L)-K_T'(x+L).
$$
For every fixed j,
$$
 |K_T^{(j)}(x)|\ll_j T^{-1-j}(1+|x|/T)^j
    \exp(-c\min(x^2/T^2,|x|)).
$$
Shift to real part $x/T^2$ capped at $\pm1$ and use the growth of g. Also $\int_{\mathbb R}K_T=g(0)$. This proves rapid decay of the sum of the preceding dyadic bounds, using the shift for $\log X<L/2$ and the negative power of X otherwise.

For actual finite computations one can use both a lower and an upper threshold. For instance, approximate $h_x$ by a duplication iterate with uniform error $O(e^{-\log n})$ or better. To keep the interval argument intact one can freeze the number of iterates on each dyadic block, using $O(X^{-1})$ there. For rational lifts the changed interval in $\log n$ has length $O(X^{-1})$ per y in the block, with $O(1)$ integers possibly affected. Their contribution after division by n decays rapidly by the same dyadic argument. Thus any decision rule based on comparing the **fixed iterate for that block** with the threshold, preserving the interval in n, gives the same limit.

## 5. The height sum left by (9)

For square $D_y$ the weights for allowed n are identically 1, even if a prime divides $D_y$. The count of allowed n up to X is $D_S X+O_S(X^{1/3})$, by Möbius inversion over cubes and exclusion of S. For each such y use this count by partial summation with the same dyadic bounds. The number of primitive y up to sign in a block is now $O_E(1+\log X)$ by the canonical height and rank two. Consequently the weight per y can be replaced in the sum, with total error $O_M(T^{-M})$, by
$$
 D_S\int_{h_x(y)/\theta}^\infty W_T(x)\,dx
   = D_S\left(K_T(h_x(y)/\theta-L)+K_T(h_x(y)/\theta+L)\right).                \tag{10}
$$
Here the difference at bounded n, the upper truncation, the extra determinant condition in (5) and the finitely many branch points are negligible by the tail bounds. The same arguments work for bounded tests on y.

Lift to $E(\mathbb Q)$ using (8) and a factor $1/2$. In free coordinates $v\in\mathbb Z^2$ write $Q(v)=v^t M v/\theta$ with M the height pairing matrix. The torsion just supplies $\tau$ copies. The real integral of
$$
 U_T(v)=K_T(Q(v)-L)+K_T(Q(v)+L)
$$
is $\pi\theta\,g(0)/\sqrt R+O_M(T^{-M})$ for every power M, by the two-dimensional radial substitution and $L/T\to\infty$. For j derivatives in any coordinate the $L^1$ norm is $O_j((\sqrt L/T)^j)$. Indeed a term with l derivatives on $K_T$ costs $O_j(\|v\|^{2l-j})$ in the chain rule. The preceding bounds in the radial integral then cost $O_j(L^{l-j/2} T^{-l})$, with $j/2\le l\le j$. Since $T\le L$ this suffices.

Poisson on any translate of $d\mathbb Z^2$ therefore gives an error $O_j(d^{-2}(d T^{-1/3})^j)$ for $j>2$, uniformly in the translate. On the torsion group d is invertible. Each element of $K_d$ determines one such translate of the free group. This proves (7), including the normalization at $\alpha=0$.

## 6. Comparison remaining

For d as above the operator on functions on $G_d$ with convolution kernel $C_{T,d}$ tends at fixed d to $\tau/\sqrt R$ times the orthogonal projection onto functions pulled back from $\Sha[d]$. The kernel result includes the signed classes, since $C_{T,d}$ is even. In particular
$$
 Q_d(T):=\frac{d^4}{|G_d|}\sum_{\alpha\in G_d} C_{T,d}(\alpha)^2
       =\frac{\tau^2}{R\,|\Sha[d]|}+O_M(T^{-M}).                               \tag{11}
$$
This estimate also holds uniformly in the range of (7), by increasing the error exponent in (7) before taking squares and averages.

For a single path one can take d to be the largest odd divisor of $j!$, $T=d^4$ for $j\to\infty$. The unknown equality is
$$
 \boxed{\displaystyle\lim_{j\to\infty}
           \frac{Q_d(T)}{B(T)}
                \ \stackrel{?}{=}\ \Omega\prod_p c_p(E).}                      \tag{12}
$$
This entails finiteness, since Sha is torsion and has no 2-primary part here. Under finiteness, (4) and (11) identify (12) with the exact leading term. Neither (9) nor the Frobenius tests provide the comparison of the full angular sum with this squared norm. Another way to see the issue is to vary $\theta$: the short sum before normalization is linear in $\theta$ to leading order while the full sum does not depend on it. Extrapolation of the short calculation to the complete set of directions would need a separate argument.

### Checks

* Signs.lean verifies the sign argument on actual cocycles and passes it through Core's discrete comparison to the native Selmer group. It obtains a finite testing set in the Galois group. The passage to primes is on paper. Sieved.lean checks the local weights, idempotence and convolution limits, and the norm on the actual Selmer kernel given the scalar limits. CheckSigns.lean checks the axioms. These files do not formalize the analytic proof.
* sievepoints15.py checks sign separation on rational subgroups at $d=3,5,7,9,15$. It makes no estimate of the odd part of Sha. It also tests the local totals on 305,024 directions and checks 2,004,714 determinants. wedge15.py is the separate integer interval check of §2.
* sievebulk15.cpp and sievebulk15.py test (4) on the two curves up to $n=40,000,000$, using the primary Gaussian prime formula for the reciprocal coefficients, with a check against direct point counts through 1024. The values of $A B(T)$ at $T=4.15$ were about $0.999955$ and $0.999980$ using the stated cutoff. These quadratures are diagnostics, not rigorous enclosures or estimates of (12).
