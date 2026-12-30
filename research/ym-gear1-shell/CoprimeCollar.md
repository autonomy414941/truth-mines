# The signed replica estimate XV. A single coprime pair, an outer collar and no Fisher zero hypothesis in the interior

We give a finite criterion for the **unmodified** periodic Wilson trigger of III. Even **consecutive** sizes suffice. This improves the type of complex information needed in XI and XII. It is a sufficient condition. I have no upper estimate on the actual collar count in the SU(2) crossover.

## 1. Finite test

Use \(D=4\), SU(2) or U(1), and also allow \(D=5\) for the SU(2) control. Write
\[
 Z_n(z)=\int e^{z\sum_p\operatorname{Re}P_p}\,dU,\quad
 P_n=n^{-D}\log Z_n,\quad F=P'_n-P'_m,\quad
 D_{2n}=\log Z(n,2n,\ldots,2n)-\tfrac12\log Z_{2n}.
\]
Here \(P_p\) in the action denotes the normalized plaquette trace, the integration uses product Haar probability on the periodic equal n cube, and the logarithms of real partition functions use the real branch. Only the log **derivative** is needed off the real axis. Put \(A=\binom D2,\ 14\le n<m,\ g=\gcd(n,m),\ l=\operatorname{lcm}(n,m)\). For \(B>0\) and \(d(z)=\operatorname{dist}(z,[0,B])\) choose
\[
       0<r<\frac{\pi}{2A g^D}.
\]
Count the **distinct actual poles** of F in
\[
       r/4\le d(z)\le5r/4
         \quad\text{or}\quad \operatorname{dist}(z,[-r,0])\le r/4 .              \tag{1}
\]
Call their number Q. A zero shared with proportional multiplicities costs nothing. Any other zero costs one regardless of multiplicity. The second set can be deleted for \(r=1/500\) or smaller, see §5. There is **no count required near any real coupling of the interval** for such r.

Use the constants
\[
\begin{split}
 R&=B+2r,\qquad J=\lceil32(B/r+1+\pi)\rceil,\qquad
 c=\max\{1,m/(2(m-n))\},\\
 M&=2eA\left(3+\log^+(4ARm^D/\pi)+16R/r\right),\\
 H&=M\exp\left(-(4n-1)2^{-J}\log4+Q(1+\log(8R/r))\right).
\end{split}
\]
Then
\[
 \boxed{\quad (B/\pi+r)H < 2/l^D \quad\Longrightarrow\quad
       Z_nZ_m\ne0\text{ on }\{d<r/2\},\qquad
       \sup_{[0,B]}D_{2n}\le 2^{D-1}n^D c^D B H.\quad}                         \tag{2}
\]
In four dimensions a right side at most .01981 gives a positive thermodynamic transfer gap throughout the interval by III. In particular it suffices to have **any unbounded sequence** of coprime comparable pairs with \(Q=o(n)\) in one fixed collar. A sufficiently small positive linear rate works too. For \(m=n+1\) an exponentially small H gives a gap independent of n via the logarithmic bound in III. Without an upper bound on Q these conclusions remain conditional.

## 2. A sharp universal strip count

For a positive probability on \([-a,a]\) write \(Z(z)=\int e^{zx}\,d\mu(x)\), \(\ell(t)=\log Z(t)\). Let \(N_r\) count zeros in \(|\operatorname{Im}z|\le r\) with multiplicity, with **no** restriction on the real part. Then
\[
                         N_r\ \le\ 4 a r/\pi .                                 \tag{3}
\]
Indeed \(U(x,y)=\ell(x)-\log|Z(x+iy)|\ge0\). It tends to zero uniformly for bounded y at either real infinity, since tilting by x concentrates at the corresponding endpoint of the support and the normalized transform tends in modulus to one. Thus the strip count is finite. In distributions
\[
              \Delta U=\ell''(x)-2\pi\sum_\zeta \operatorname{ord}_\zeta Z\,
                         \delta_\zeta .
\]
Test against \(\chi(x/T)(h-|y|)_+\), with smooth nonnegative compact cutoff equal to one near zero. Choose h avoiding zero ordinates. The x derivative term on the test tends to zero as \(T\to\infty\), using the uniform limit at both ends. The y derivative term is nonnegative because \(U(x,0)=0\) and the other two lines have positive coefficients. This test follows by smoothing first. Since \(\int\ell''\le 2a\), this gives
\[
        \pi\sum_\zeta \operatorname{ord}_\zeta Z\,(h-|\operatorname{Im}\zeta|)_+
                  \le a h^2 .
\]
Take \(h\to2r\). Equality in (3) occurs at \(r=\pi/(2a)\) for \(Z(z)=\cosh(az)\). In particular the arithmetic exclusion below cannot be obtained at the endpoint just from positivity and the action range. Take \(Z_j=\cosh(A g^D z)^{(j/g)^D}\) on both sides \(j=n,m\), with all normalized residues cancelling.

## 3. Reaching one enclosing curve

We detail the analytic bounds for arbitrary m. As in XII, F vanishes at zero to order at least \(4n-1\). Normalize each plaquette weight by its Haar mean, cancelling in the pressure difference, and expand it as \(1+B_p\). Give each \(B_p=O(z)\) a separate marker. In the logarithm, marker supports are connected by shared links because the integral factors across components. Each term is a product of moments of sets of **distinct** marked plaquettes, with repeats possible between moments. Every used link in each nonzero moment occurs at least twice by the zero Haar mean in any single link. Plaquettes crossing one axial layer in that moment form a simple transverse graph of nonisolated degrees at least two. It needs at least four edges. For an order below \(4n\), strictly fewer than n physical layers are used in each direction, on either cube. The connected support lifts from a product of cut paths to the integer lattice. There its width in each direction is at most the number of used layers, hence at most \(n-1\). Projection to either torus is injective on these vertices and preserves all link incidences. Rooting at one marked plaquette (or ordering all marker slots before taking the coefficient) gives identical contributions per unit volume. This justifies the vanishing without requiring a common covering of small degree.

Let K be the union of \([-r,0]\) and \(\{r/2\le d\le r\}\), and E the set of poles counted in (1). Multiply F by \(\Pi(z)=\prod_{\zeta\in E}(z-\zeta)/(2R)\). The product \(G=\Pi F\) is holomorphic in a neighborhood of the closed \(r/8\)-neighborhood of K, with \(|G|\le M\) there. Here is the estimate. Jensen on radius et about zero and \(|Z_j(z)|\le e^{A j^D|z|}\) give a normalized count at most \(eAt\) inside radius t. With residues \(a_\zeta\) of F, this gives \(\sum_{|\zeta|\le t}|a_\zeta|\le 2eAt\). Also \(|\zeta|\ge\pi/(2Am^D)\) by the real-part test, and \(F(0)=0\). Order-one Hadamard factorization gives
\[
               F(z)=\sum_\zeta a_\zeta(1/(z-\zeta)+1/\zeta).
\]
On the indicated neighborhood \(|z|\le R,\ |\Pi|\le1\). For \(|\zeta|\le2R\) the term with \(1/(z-\zeta)\) after multiplication is bounded per absolute residue by \(1/(2R)\) on E and by \(8/r\) outside E. This costs at most \(2eA\cdot16R/r\). Summing \(1/|\zeta|\) by parts costs \(2eA(1+\log^+(4ARm^D/\pi))\). Outside \(2R\) the subtracted term costs at most \(2R/|\zeta|^2\) per absolute residue, giving at most \(4eA\) by integration of the count. This proves the claimed M.

Set \(\rho=r/32\). On radius \(\rho\) about zero the bound is improved by \(4^{-(4n-1)}\) by the high order zero on radius \(4\rho\). At every step to a center in K at distance at most \(\rho\), the improvement on radius \(\rho\) is at least the square root of the preceding one, by three circles on \(\rho,2\rho,4\rho\). Any point of \(d=s,\ r/2\le s\le r\) is reached in at most J steps by going to \(-s\) and following the shorter part of the curve. Finally,
\[
 \frac2r\int_{r/2}^r \sum_{\zeta\in E}\log\frac{2R}{|s-d(\zeta)|}\,ds
                    \le Q(1+\log(8R/r)).
\]
For one pole the maximum is at the midpoint. Since d is 1-Lipschitz, we obtain \(|F|\le H\) everywhere on one curve \(d=s\), avoiding **all** zeros of both functions. One can take the limit from \(H+\epsilon\) throughout the argument.

## 4. From the integral to an infinite-volume trigger

Let \(N_n,N_m\) be the counts in \(d<s\) with multiplicity. They are even by conjugation and real positivity. The contour just reached has perimeter \(2B+2\pi s\), hence
\[
    |N_n/n^D-N_m/m^D|\le (B/\pi+r)H<2/l^D.
\]
The left side must vanish by integrality. Its two terms now have a common value in \(2g^{-D}\mathbb Z\). But (3) puts each term below \(2g^{-D}\). **Both counts are zero.** By the maximum principle and integration along the real axis,
\[
                    0\le P_n-P_m\le B H .
\]

For completeness the comparison with doubling loses only a polynomial, even at \(m=n+1\). In one axis t with other sides v fixed, the real pressure density \(q(t,v)\) is nondecreasing and convex in \(1/t\). Indeed it is the perspective of the convex log power sum of a positive transfer spectrum, divided by the transverse volume. Monotonicity also follows by the power norm. This argument uses only integer partition functions in the comparison. For \(m<2n\) convexity gives
\[
 q(m,v)-q(2n,v)\le(c-1)(q(n,v)-q(m,v)).
\]
Lengthen the axes of the m cube one by one to \(2n\). With each change the deficit from \(P_n\) grows by at most a factor c, since \(q(n,v)\le P_n\). For larger m use monotonicity directly. Thus
\[
         P_n-P_{2n}\le c^D(P_n-P_m),\qquad
         D_{2n}\le 2^{D-1}n^D(P_n-P_{2n}),
\]
which proves (2). The last inequality uses monotonicity along each spatial axis. No boundary-state overlap or spatial shift is needed.

In \(D=4\) use III with \(L=2n\) for every integer spatial side \(N\ge L\). The gap is at least \(n^{-1}\log(1/(26D_{2n}))\) under the .01981 trigger. A coarse version for either dimension \(D=4,5\) is as follows. If \(D_L\le d_0=10^{-6}\), then \(D_{2L}\le K_0 D_L^2,\ K_0=16384\), and the thermodynamic gap is at least \((2/L)\log(1/(K_0D_L))\). To see this put \(u=D_L,\ b_0=0\). After i axes are doubled, bound the density loss times \(L^D\) by \(b_i\). On the next axis the half-time defect is at most \(a_i=2^i(u+b_i/2)\) by monotonicity at the shorter time. For \(a_i\le1/8\) the thermal excess x over the top eigenvalue at half time is at most \(2a_i\). In fact the top normalized probability is at least the sum of squares \(e^{-2a_{\rm actual}}\), so \(x\le e^{2a_i}-1\le1/2\), and \(a_i\ge\log(1+x)-\tfrac12\log(1+x^2)\ge x-x^2\). Hence take
\[
 b_{i+1}=b_i+2^{-i}4a_i^2,\qquad D_{2L}\le2^{D-1} b_D .
\]
The final step bounds the shorter density by that of the original cube. Each \(b_i/u^2\) increases with u. The code checks the endpoint and also \(4\cdot 2^{D-1}(u+b_D/2)\le K_0u\). Thus on all spatial sides from L to \(2L\) the half-time defect is at most \(2^{D-1}(u+b_D/2)\) and the excess is at most \(K_0u\) by \(e^{2a}-1\le4a\) for \(a\le1/4\). Iterating on dyadic L and taking vacuum limits gives the stated bound as in III.

## 5. The short initial segment and the two controls

For \(d_*=4(2D-3)\), the closed disc \(|z|\le1/(12d_*+6)\) contains no Wilson zeros. One elementary check uses the plaquette graph joining faces with a common link, of maximum degree at most \(d_*\). Expand in \(e^{z\operatorname{Re}P}-1\), of sup norm at most \(a=1/(12d_*+5)\). Connected components of occupied sets have factorizing weights of modulus at most \(a^{\rm size}\). For each induced face set S the ratio of its partition function to that after deletion of one face differs from one by at most \(\theta=1/(2(d_*+1))\). Indeed induct on size and condition on the connected occupied component of the marked face. A size k component costs at most \(a^k\), has at most \((4d_*)^{k-1}\) choices by plane rooted spanning trees, and deletion of its closed neighborhood from the denominator costs at most \((1-\theta)^{-(d_*+1)k}\le2^k\). The sum is at most \(2a/(1-8d_*a)<\theta\). The empty set starts the induction. This proves the asserted omission in (1).

For U(1) the local filling and Ward tests give \(D_{2n}(8)>.105\) for all \(n\ge14\). Consequently **every** sufficiently large consecutive pair has at least \(\delta(r)n\) distinct uncancelled poles in the outer collar alone at \(B=8,\ 0<r\le1/500\), for some \(\delta(r)>0\). For example take \(\delta=2^{-J}\log4/(1+\log(8R/r))\). The finite constants are intentionally conservative. At \(r=1/500,\ n=2^{128155},\ m=n+1\) the exact checks force more than 1,048,576 such poles. These are implications for the same ordinary pressures as XII, not simulated roots. For 5D SU(2) the implication is conditional on failure of the corresponding trigger. For 4D SU(2) a proof of the opposite, **sufficiency** side of the count at any scale reaching crossover would address the missing input. A real-axis pressure estimate alone has not established it.

The script checks the arithmetic in each dimension and verifies two conditional examples at B=8. The second examples omit the short initial segment. It uses no estimate of roots from sampled Wilson fields.
