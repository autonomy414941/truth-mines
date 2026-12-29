# Arithmetic input for the prescription theorem

Use the table in [README.md](README.md). The construction uses the following facts.

1. The $p$-adic image is $\mathrm{GL}_2(\mathbf Z_p)$, the reduction at $p$ is good ordinary and non-anomalous, the conductor $N$ is prime with fiber $I_1$, and $E(\mathbf Q_N)[p]=0$.
2. Both ranks are $r$, and $\mathrm{Sha}(E/\mathbf Q)[p^\infty]=0$. In particular $S=\mathrm{Sel}_p(E/\mathbf Q)=E(\mathbf Q)/p$ has dimension $r$.
3. If $J/\mathbf Q$ is abelian of $p$-power degree, split at $pN$, and the $p^\infty$-Selmer corank over $J$ is $r$, then $E(J)=E(\mathbf Q)$, the analytic order remains $r$ and primary Sha is finite. The valuation on the left of (2) for $J$ is
$$
         r\log_p[J:\mathbf Q]+\log_p|\mathrm{Sha}(E/J)[p^\infty]|. \tag{4}
$$

For the first row these are proved in the [389a1 certificate](../relative-bsd-389/README.md), in particular [its descent argument](../relative-bsd-389/descent.md). We give the new calculations and spell out how to use the same integral inclusion for the second row.

## The curve of conductor 5077

Here $b_2=0,b_4=-14,b_6=25$ give $\Delta=5077$, $c_4=336$. Thus the equation is minimal and the unique bad fiber is $I_1$, **nonsplit** by the test on $-c_6=5400$. There is no local 7-torsion there since $7\nmid 5078$. The global sign is $-1$. Direct counts give $(a_2,a_7,a_{43})=(-2,-4,-8)$. This proves the assertions at 7. The Frobenius polynomial at 2 is $X^2+2X+2$, irreducible modulo 7. A transvection from Tate inertia at 5077 and a conjugate with distinct fixed line thus give the two elementary subgroups modulo 7. Apply Serre's lifting lemma to the closed commutator subgroup and use the cyclotomic determinant. This gives the asserted full image.

For the three points $(-1,3),(-3,0),(11,35)$, reduce and multiply by $\#E(\mathbf F_q)/7$ at the following primes. The orders are divisible by 7 exactly once. Coordinates in the resulting lines are as follows.

| $q$ | generator | coordinates |
|--:|:--|:--|
| 3 | $(2,0)$ | $(1,2,6)$ |
| 41 | $(14,10)$ | $(1,2,2)$ |
| 113 | $(78,103)$ | $(0,1,6)$ |

The determinant is $4\bmod7$. Since $E(\mathbf Q)[7]=0$, the rank is at least three.

### The archimedean order

By Gross–Zagier and Kolyvagin the analytic rank cannot be one. Hence it is at least three by the sign. We check it is exactly three. Let $f$ be the normalized newform, $g(x)=\sum_{n\ge1}a_n x^{n-1}$, and $x_0=\exp(-2\pi/\sqrt{5077})$. We have $4/5<x_0<0.92$ by $3.14<\pi<4$ and the tangent bound for the exponential. The Fricke eigenvalue is $+1$, so $f(i/\sqrt{5077})=0$.

The verifier proves the three strict signs
$$
        g'<0\text{ on }[0,0.50],\quad
        g<0\text{ on }[0.50,0.80],\quad
        g'>0\text{ on }[0.80,0.92].
$$
It obtains the first 200 coefficients by point counts and the good Hecke recurrence. For the indicated signed truncations $P$ of degree $D$ and intervals $[a/100,b/100]$ all coefficients of
$$
 (100(1+t))^D\left(P\left(\frac{a+bt}{100(1+t)}\right)+\tfrac12\right)
$$
are negative. This checks the desired margin for $t\ge0$, including the other endpoint by the leading coefficient. The tail of $g$ and of its derivative is bounded by
$\sum_{n>200}2n(n-1)h^{n-2}<1/10$ for $h=0.92$, using $|a_n|\le\sqrt n\,\tau(n)\le 2n$.

Thus $F(t)=f(it/\sqrt{5077})$ has just one sign change at $t_0>1$ on $1<t<\infty$, from negative to positive. By splitting the Mellin integral using the functional equation, the first and third derivatives of the completed function at 1 are $2\int_1^\infty F(t)\log^k t\,dt$ for $k=1,3$ respectively. The first vanishes. Subtracting $\log^2 t_0$ times that integral from the third one proves strict positivity. This gives order three.

### The finite Fourier test

The certificate gives the vector of 5078 oriented positive-symbol coordinates in [plus.txt](plus.txt). Here positive means real part. With denominators $c,d$ of adjacent cusps, the coordinate is indexed by $d/c$ modulo $N$, or $N$ when $c\equiv0$. The proof of this rule and the period-unit argument are those of [the earlier Fourier calculation](../relative-bsd-389/fourier.md) §1, with the prime conductor now 5077. In particular the two rational cusps have torsion difference on the optimal quotient of order prime to 7 by irreducibility. The Manin constant is a 7-unit by Mazur's Corollary 4.1, and surjectivity on homology and real projection give primitivity up to a 7-unit. Isogeny to $E$ does not change this conclusion since multiplication by 7 can be factored off any isogeny with kernel containing $E[7]$.

The real period integrals satisfy the three relations of column sign, reversal and splitting at the mediant, and the $T_2$ relation with eigenvalue $-2$. For this last relation use paths to the images of each endpoint under $z\mapsto 2z,z/2,(z+1)/2$. The verifier checks all equations on the integral vector and exhibits rank 5077 by elimination modulo 1009. Thus the real solution space is exactly one-dimensional. A coordinate 1 fixes a primitive normalization.

Take the degree-seven field $C$ of conductor 43. Using 3 as primitive root, the verifier sums the continued fraction paths for $3^i\bmod43$ divided by 43, weighting by $(1+t)^{i\bmod 7}$. The coefficients in increasing degree are
$$
                      (0,0,0,-12,-18,-10,-2).
$$
Thus every nonidentity character, evaluated at $t=\zeta_7^u-1$, has uniformizer valuation three. Equivalently the product of the six primitive, period-normalized Gauss-weighted values has 7-valuation three. The Gauss identity applies as all characters are even. The auxiliary prime is good and $7\nmid52=\#E(\mathbf F_{43})$.

## From this test to (4)

We detail the specialization of [the integral descent proof](../relative-bsd-389/descent.md), equations (5)–(10), to avoid assuming a rank-three main conjecture or a rank-three version of BSD. Only the case split at 7 and 5077 is required. Use $U=JC$ and $S$ consisting of infinity, 7, 5077 and the ramified primes of $U$.

* For each $K\subseteq U$ with the same $S$, take the global cohomology of $T_7E$ and add the row of localization to the ordinary quotient at 7. The square free presentation $H_K$ over $\mathbf Z_7[\mathrm{Gal}(K/\mathbf Q)]$ projects from $U$. As in §1 there, $a_7\not\equiv 0,1\bmod7$ gives freeness and compatibility of this quotient even over the auxiliary field. Its cokernel $Y_K$ is an extension of the sum of local torsion duals at the finite places of $S$ by the Selmer dual $X_K$. Write $t_K$ for the log order to base 7 of the local term.
* [Bullach–Burns, Theorems 9.2, 9.4, Corollary 9.7](https://arxiv.org/abs/2509.13894v2) apply by the full image and good reduction. Hence an integral multiplier $\alpha$ as in §2 there gives the identity (6) there for all projected determinants. The local resolvent at 7 never vanishes and its valuation in the product is $-[K:\mathbf Q]$ since the extension at 7 is unramified. Indeed the formal logarithm gives $7\mathcal O$ at each completion and the trace dual gives $7^{-1}\mathcal O$. The discriminant is a 7-unit. Each removed factor at 7 costs $-1$ since $a_7\not\equiv1\bmod7$. At 5077 the factor is now $1+x/5077$ with $x$ a root of 7-power order, a unit since $7\nmid5078$. The nonsplit reduction stays nonsplit in odd unramified degree with group order $5077^f+1$ also prime to 7 for $f$ a power of 7. The good factors away from 7 give the same finite-field counts as before.
* Consequently whenever the nonidentity factors do not vanish,
$$
 \sum_{\chi\ne1}v_7(\alpha(\chi)\det H_K(\chi))=V_K+t_K-t_{\mathbf Q},
$$
where $V_K$ is the valuation of the primitive Gauss-weighted product. Apply this first to $C$. With only $7,5077,43$ as finite primes, local terms vanish. Minimal reduction of the square matrix has size $\dim_{\mathbf F_7} X_{\mathbf Q}/7\ge3$ by the points. Thus the determinant product alone costs at least three at the six nonidentity characters. Adding the extra good primes of $S$ costs precisely $t_C-t_{\mathbf Q}$ by the localization triangle in §3 there. The computed $V_C=3$ forces equality. The multiplier is therefore a unit in the local group ring of $U$, and $X_{\mathbf Q}$ is free of rank three. Kummer gives the remaining claims at the base.
* If $X_J$ has rank three, the rational nontrivial character blocks of $H_J$ are all invertible, so (6) of that proof gives nonvanishing of the nontrivial central twists. Abelian factorization gives analytic order three. The points have rank three and primary Sha is finite by Kummer. Inertia fixes torsion as in §4 there, since the tame ramification index at each ramified $q$ is an odd divisor of $q-1$ strictly smaller than $q-1$. The rank equality then implies equality of points. Restricting $H_J$ to the augmentation ideal as in (10) there costs $3\log_7[J:\mathbf Q]$ on the kernel, since the augmented kernel now has rank three. The indices on the torsion-free quotients of $X\to Y$ agree by point equality, cancelling $t_J-t_{\mathbf Q}$ exactly as there. This proves (4). The Gauss product and abelian factorization identify $V_J$ with the valuation in (2), since the discriminant is a 7-unit and conjugate factors pair to positive real products. The ratios with the discriminant square root are rational by the algebraic modular-symbol formula and conductor-discriminant.
