# The signed replica estimate XXV. A mean logarithm criterion at one fixed physical side

Here is a sufficient condition for the **fixed** side in the junction ledger, in contrast to the growing periods of XXIV. It involves just the mean growth of finite trigonometric polynomials built from real pressures. The kernel and normalization depend on the lattice size alone. The condition does not require a small constant, or any bound at all at any prescribed finite list of sizes. It would yield a common offset on infinitely many dyadic lattices, with
\[
       L_0 a=r_*>0,\qquad a R(\beta)\longrightarrow1,\qquad
       D_{L_0}(\beta)\le.01981 .
\]
In particular the physical normalization agrees asymptotically with the two-loop one. We do **not** know the required mean logarithm bound for 4D SU(2).

## 1. The test

Use \(P_m,Y_m=P_m-P_{2m},D_N,b(x),F(x),\alpha,\kappa,R\) of XXIV §1 on ordinary untwisted Wilson cubes in dimension D. In particular \(R(\beta)=\exp(\beta/\alpha)\beta^{-\kappa}\) and \(R(b(x))\sim\alpha^{-\kappa}e^x/512\) at \(+\infty\). For each \(k\ge13,\ N=2^k,\ m=N/2\), put \(Z=\log N\). Use the same kernel K of XXIV with **period \(P=4k\)**, including in \(l_j=P2^j\) and the formula for the degree B. Write \(\langle\cdot\rangle\) for the mean over this period, \(a_0=\langle K\rangle\). The input on \([-2k,2k]\), extended periodically, is now
\[
 W_k(v)=N^D e^{-e^v}Y_m(b(Z+v)),\qquad
 G_k(z)=\langle K(z-v)W_k(v)\rangle_v/a_0,\qquad
 \ell_k(v)=\log^+|G_k(v+i\pi/2)|.
\]
Use \(\log^+0=0\). Evaluating \(G_k\) uses real sine and cosine moments of the input through degree \(B=O(k^4\log^4 k)\). Only the finite polynomial is evaluated off the real axis.

One sufficient condition is
\[
 \boxed{\quad
 \limsup_{k\to\infty}\int_{-2k}^{2k}\frac{\ell_k(v)}{\sqrt{1+|v|}}\,dv
                         <\infty .\quad}                                      \tag{1}
\]
In fact use just
\[
 \begin{split}
       L_k&=\int_{-2k}^{2k}\ell_k(v)\,dv\le 4k
                         &&\text{for all sufficiently large k},\\
       B_k^{\rm loc}&=\int_{-2k}^{2k} e^{-|v|/2}\ell_k(v)\,dv\le C_0
                         &&\text{for infinitely many k}
 \end{split}                                                                  \tag{2}
\]
with any fixed finite \(C_0\ge0\). Condition (1) implies the first line by \(L_k=O(\sqrt k)\), the second by \(e^{|v|}\ge1+|v|\). The proof uses no presumed zero-free disks, initial polymer input above bare coupling \(10^{-5}\), or matching of a renormalized measure.

## 2. The two bounds on the strip

The mean over the kernel is now normalized, so positive mass survives averaging a target interval. Since the Fourier coefficients are nonnegative, sum to one and are each at most \(a_0\) by nonnegativity on the real line, we have
\[
                  1\le 1/a_0\le 2B+1\le6B<N^4.
\]
The last inequality follows from \(B<3PB_0,\ B_0=67584 k^3 h_k^4\) and \(h_k\le k/2\), starting at 13. Also
\[
         \frac1{P a_0}\int_{-1/4}^{1/4}K(y)\,dy\ge\tfrac12 .                    \tag{3}
\]
Indeed on the remaining period the second factor alone is at most \(4^{-p_2}\), with \(p_2\ge B_0/8\).

On the strip \(|\Im z|\le\pi/2\), let U be the harmonic function with boundary data \(\ell_k\) on both lines and period P. By subharmonicity on the periodic strip,
\[
         \log|G_k|\le U,\qquad U\ge0.
\]
A real interior point satisfies
\[
       U(x)=\frac1\pi\int_{\mathbb R}\frac{\ell_k(y)}{\cosh(x-y)}\,dy
             \le \min\{L_k/2,\ 3 e^{|x|/2} B_k^{\rm loc}\}.                     \tag{4}
\]
The formula follows by the right-half-plane Poisson kernel under the exponential map, adding the two boundary values. For the first bound, the sum over period images of the kernel before division by \(\pi\) is at most \(1+4e^{-P/2}/(1-e^{-P})\). For the second use \(\operatorname{sech}(x-y)\le 2e^{(|x|-|y|)/2}\) and sum the images relative to the centered interval, costing at most \(1+2/(1-e^{-P/2})\).

## 3. The long-period stage

Choose any integer t at least 12 large enough that the first line of (2) holds for all \(k>t\). Neither \(W_k\) nor \(G_k\) depends on t. Set \(A,X_k\) as in XXIV. We claim for every \(k\ge t\) that
\[
               D_N(b(x))\le8192^{-1}e^{-A N e^{-x}F(x)}
                               \qquad(x\le X_k).                               \tag{5}
\]
The common elementary disk in XXIV §2 initializes this at t for D equal to four or five. We give the modifications of its continuation proof.

For one step use \(a=X_{k-1}-1,\ M=A N e^{-a}F(a+1/2)\) and the slit multiplier
\[
 g_r(z)=\frac{e^{-z}}{(1+\epsilon\sqrt{1-e^{-2z}})^2}-e^{z-2r},
 \quad \epsilon=\frac1{24kh_k^2},\quad
 w=\log(1+1/\epsilon),\quad r=1+\log2+\tfrac12\log(1/\epsilon).
\]
On the rectangle \([-w,r]\times[-\pi/2,\pi/2]\) slit from \(-w\) to 0, apply the maximum principle to
\[
   \log |G_k(a-Z+z)| + M\Re g_r(z)-U(a-Z+z).
\]
On the outside it is nonpositive by the multiplier calculation of XXIV §3. On the slit the same averaging bound of XXIV §4 holds with an extra factor \(N^D/a_0\) on the value before the log, since the new taper is at most one. Indeed the displacement \(|y|\le1/2\) used there needs no wrapping as \(2k>Z+w+3\) for \(k\ge13\). The whole-period bound \(Y_m\le100k\) still holds. Thus the slit upper bound for the display is at most \((D+5)\log N\).

For \(X_{k-1}\le x\le X_k\), use (4) at \(x-Z\), and the same gain \(16k\) as in XXIV. This gives
\[
   \log G_k(x-Z)\le -A N e^{-x}F(x)-14k+(D+5)\log N.
\]
The short-interval recovery in XXIV §5 now has the factor \(N^D/a_0\) in its lower bound and still has taper at least \(1/64\). In detail, \(X_k<Z\), and on \(0\le y\le1/(200N^D)\) the thermal quantity can fall by at most a factor four by the eigenvalue comparison there, while \(K(y)\ge1/2\) by the new degree bound. Hence \(D_N\le51200 P N^D G_k(x-Z)\). We have
\[
              8192\cdot51200\,(4k)\,2^{15k}e^{-14k}<1,\qquad k\ge13 .
\]
This proves (5); the earlier interval is covered by direct spatial doubling. The first line of (2) alone therefore suffices for the growing-side conclusion of XXIV.

## 4. Selecting a fixed physical seed

Now use k from the second line of (2), with \(a,Z,M\) as before, but take \(r=Z-a+2\) and multiply by **half** the previous exponent. On the same slit consider
\[
       \log |G_k(a-Z+z)| +(M/2)\Re g_r(z)-U(a-Z+z).
\]
It is again nonpositive on all outside edges. This time it is also nonpositive on the slit for all sufficiently large k. To check this at \(s\in[-w,0]\), use \(\Re g_r(s)\le e^{-s}\). For \(|y|\le1/2\), the old bound for \(Y_m(b(a+s+y))\) gives a net factor at most
\[
               \exp[-(e^{-1/2}-1/2)M e^{-s}] .
\]
For \(|y|\ge1/2\) in the period, (4) of XXIV gives the net factor at most \(100k\exp[-3M/(2\epsilon)+(M/2)(1+1/\epsilon)]\). These two bounds absorb \(N^D/a_0\) since \(M/k\to\infty\). This proves the assertion.

Fix \(V\ge0\) sufficiently large to have
\[
               3 C_0 e^{(V+1)/2}\le A e^V/5,\qquad A e^V/4>8 .
                                                                                \tag{6}
\]
Use \(I=[-V-1,-V]\). For \(v\in I,\ \delta=Z+v-a\) is eventually positive since \(Z-X_k\to\infty\), and \(r-\delta\ge2\). Thus \(g_r(\delta)\ge .95e^{-\delta}\). Apply (4) and (6) to get on this interval
\[
         G_k(v)\le \exp(3 C_0 e^{(V+1)/2}-.475 A e^V)
                        \le e^{-A e^V/4}.                                     \tag{7}
\]
The target lies a distance of order \(\log k\) to the right of the previous slit. Losing a constant fraction of M here is harmless. In contrast, using such a loss in every induction step in §3 would not preserve the two-loop normalization.

Take \(I'=[-V-3/4,-V-1/4]\). By (3), Fubini and nonnegativity,
\[
 \frac1e\int_{I'}D_N(b(Z+v))\,dv
       \le \tfrac12\int_{I'}W_k(v)\,dv
       \le \int_I G_k(v)\,dv\le e^{-A e^V/4}.
\]
We used \(N^D Y_m\ge2D_N\) and \(e^{-e^v}\ge e^{-1}\) on \(I'\). Fatou along these k implies that on a subset of \(I'\) of positive measure the lower limit of \(D_N(b(Z+v))\) is strictly smaller than .01981, since \(e e^{-8}<.01981/4\). Fix **one** such v and pass to a further subsequence with the required inequality at every index.

Set \(L_0=N,\ \beta=b(\log N+v),\ r_*=512\alpha^\kappa e^{-v},\ a_{\rm mesh}=r_*/N\). Then
\[
     D_{L_0}(\beta)\le .01981,\qquad L_0a_{\rm mesh}=r_*,\quad
     a_{\rm mesh}R(\beta)\to1,\quad
     \frac{\beta}{\log(1/a_{\rm mesh})}\longrightarrow\alpha.
\]
Also \(L_0>33R(\beta)/400\) eventually. These are compatible with the fixed-seed requirement even if a nondivergent ratio of side to R is required as well. They do not result from changing the units on the growing boxes of (5).

In 4D, III applies on every integer spatial side at least \(L_0\), with lattice log gap greater than \(1.32/L_0\). For example take all four cutoff periods \(2^j L_0\) on the jth selected lattice. The physical periods tend to infinity, are multiples of the seed length, and dyadic propagation makes the full-period thermal excess tend to zero. The four-copy estimate in XXIII then gives the universal OS time-gap implication with \(\Delta=1.32/r_*\) on this trajectory. As before, proving the existence of the required continuum limits and the remaining field axioms is separate. In particular a nonzero separated covariance for the selected observables is still needed.

## 5. Checks and scope

The first line of (2) must fail infinitely often on 4D Wilson U(1), since otherwise (5) contradicts the thermal Ward bound at eight. This follows for the actual circle using the common start, not just for its free approximation. The same implication on 5D SU(2) is conditional on an independent violation of the trigger. The free controls are those of XXIV. These tests do not prove (1) or (2) for 4D SU(2).

Run python3 fixedband.py beside pressureband.py of XXIV. The program checks the constants for the change of period, the two estimates for the harmonic majorant, both transfers and a finite kernel example, using rational arithmetic.
