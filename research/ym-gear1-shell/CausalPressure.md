# The signed replica estimate XXX. A critical-width real test with any fixed high-pass order and a stretched exponential discount

There is a way to discard the constant mode entirely in a criterion for a seed of fixed physical size. One may also discount high frequencies by \(\exp(-c|\omega|^\rho)\) for **any \(\rho<1\)**, retaining the two-loop length scale. Two steps make this possible. Smooth only from the side of smaller coupling and test the first crossing of the smoothed function to anchor the undetermined low Taylor coefficients. The argument includes a check on a pole moving toward the critical line. It does not establish the Fourier bound for interacting SU(2).

This is a variation of XXIV and XXV, after the purely real Parseval criterion of §84. We use a different kernel. In particular there is no inference that the finite tests are ordered by strength when their bandwidths differ.

## 1. Statement

Use the ordinary isotropic periodic Wilson model and the positive spectra in every direction, with \(d=4\) (also \(d=5\) for control). Put
\[
 \begin{split}
 &N=2^k,\quad m=N/2,\quad Z=\log N,\quad P=4k,\\
 &D_N=\log Z_b(m,N,\ldots,N)-\tfrac12\log Z_b(N,\ldots,N),\qquad
 Y_m=m^{-d}\log Z_b(m,\ldots,m)-N^{-d}\log Z_b(N,\ldots,N),\\
 &u=512e^{-x},\qquad L=-\log(1-e^{-u}),\qquad
 b(x)=\alpha[L+\kappa\log(1+L)],\quad \alpha=11/(3\pi^2),\quad \kappa=51/121.
 \end{split}
\]
Use **either** \(T_k=D_N\) **or** \(T_k=N^dY_m\) throughout. Extend by periodicity from \([-2k,2k)\) the real input
\[
          W_k(v)=e^{-e^v}T_k\big(b(Z+v)\big).
\]
For an integer \(J\ge3\), \(0<\rho<1-1/J\), \(a>0\), and any fixed positive integer p use
\[
 \begin{split}
 B&=k^{J+8},\qquad \omega_n=2\pi n/P,\\
 H_k^2&=\frac1P\sum_{0<|n|\le B}
 |\omega_n|^{2p}\exp(\pi|\omega_n|-2a|\omega_n|^\rho)
       \left|\int_{-2k}^{2k}W_k(v)e^{-i\omega_n v}\,dv\right|^2.                  \tag{1}
 \end{split}
\]
All inputs are real sine and cosine integrals. No evaluation of either partition function at nonreal coupling is used.

The first condition below gives the growing-side bound (3). Together they give a fixed physical seed.
\[
  \boxed{\qquad \log(1+H_k)=o(k^{J-1}/\log^2 k),\qquad
                      \liminf_{k\to\infty} H_k<\infty .\qquad}                   \tag{2}
\]
Specifically, for some large t put
\[
 A=e\,t^J/2^t,\quad X_k=1+(k-t)\log 2-J\log(k/t),
 \qquad F(x)=1+1/\log(4+\max(x,0)).
\]
Then
\[
       D_N(b(x))\le8192^{-1}\exp(-ANe^{-x}F(x))\qquad(k\ge t,\ x\le X_k).         \tag{3}
\]
With both conditions there is one fixed \(v_*\) (selectable arbitrarily far left) and a subsequence with
\[
  D_N(b(Z+v_*))\le .01981,\qquad r_*=512\alpha^\kappa e^{-v_*},
       \qquad (r_*/N)R(b(Z+v_*))\to 1,\quad R(b)=e^{b/\alpha} b^{-\kappa}.         \tag{4}
\]
For 4D SU(2), III then gives log gap \(>1.32/N\) on **every** integer spatial side at least N and in periodic thermodynamic vacuum limits. The OS time-gap implication along the expanding multiples of the seed in XXV has \(\Delta=1.32/r_*\), conditional on the specified continuum data. Nonzero separated covariance, rotational invariance and existence remain separate issues.

## 2. A causal average

Choose \(\rho<\sigma<1-1/J\), \(q=\sigma/(1-\sigma)<J-1\). There exists a probability density h supported on \([0,1/8]\) satisfying
\[
 \left|\int h(t)e^{-i\omega t}dt\right|\le C e^{-(a+1)|\omega|^\rho},
 \qquad h(t)\ge e^{-C t^{-q}}\quad (0<t<t_0).                                 \tag{5}
\]
Indeed use the sum of independent uniforms on \([0,c j^{-1/\sigma}]\), \(j\ge1\), choosing c so the lengths sum to at most \(1/8\). Every factor with length at least \(4/|\omega|\) is at most \(1/2\) in modulus. This gives \(\exp(-c'|\omega|^\sigma)\) for large frequency. For the lower bound keep the first uniform for the density and take \(M=\lceil C_1 t^{-q}\rceil\) so all lengths after M sum to at most \(t/2\). For \(2\le j\le M\) ask that each variable be at most \(t/(2M)\). The product probability is at least \(\prod_{j=2}^M c_2 (j/M)^{1/\sigma}\ge e^{-C_3 M}\) by \(M!\ge(M/e)^M\). This proves (5).

Let \(K(y)=c_B\cos^{2B}(\pi y/P)\) normalized to integral one over the period. By integration on \(|y|\le P/(10\sqrt B)\), \(c_B\le C\sqrt B/P\). For \(\epsilon=1/(k\log^3 k)\),
\[
  \int_{\epsilon^2<|y|\le P/2} K(y)\,dy
       \le C\sqrt B\,\exp(-4B\epsilon^4/P^2),\qquad
       B\epsilon^4/P^2\gg k^J/\epsilon
\]
where the ratio in the last comparison tends to infinity. This follows from \(\sin(\pi |y|/P)\ge 2|y|/P\). Form the polynomial from its real values
\[
             G(v)=\int_{-P/2}^{P/2}\!\!\int K(y)h(t)W_k(v+y-t)\,dt\,dy .
\]
It is nonnegative there. On the closed strip \(|\Im v|\le\pi/2\) we have
\[
  |G^{(p)}(v)|\le C H_k,\qquad
  |G(v)|\le 100kN^d+C P^p H_k .                                                \tag{6}
\]
Indeed K has degree B and Fourier multipliers at most one. Apply Cauchy using (1),(5) and \(P^{-1}\sum_n e^{-2|\omega_n|^\rho}\le C\). For the second estimate the nonzero frequencies cost at most \((P/(2\pi))^p\) and the mean is bounded by the trivial Wilson estimate \(\|W_k\|_\infty\le100kN^d\) of XXIV. Thus the first condition of (2) gives \(\log^+|G|=o(k^{J-1}/\log^2 k)\) uniformly on the strip.

## 3. Induction up to \(X_k\)

Take t sufficiently large throughout. Then \(A\le1,\ X_t=1,\ 0<X_k-X_{k-1}<\log2,\ AN e^{-X_k}=k^J\). The uniform start in XXIV §2 proves (3) at t. The real transfer bounds used in XXIV are
\[
 2D_N\le N^dY_m,\qquad
 D_N\le8192 D_m^2,\qquad
 Y_m\le496m^{-d}D_m^2
\]
with the last two whenever \(D_m\le1/8192\). Consequently (3) propagates from \(k-1\) through \(X_{k-1}\), and either input satisfies
\[
    T_k(b(x))\le\exp(-ANe^{-x}F(x))\qquad (x\le X_{k-1}).                         \tag{7}
\]

Set \(b_0=X_{k-1}-1\) (a location in x), \(M=ANe^{-b_0}F(b_0+1/2)\asymp k^J\), \(w=\log(1+1/\epsilon)\) and \(r=3+\tfrac12\log(1/\epsilon)\). On the rectangle \([-w,r]\times[-\pi/2,\pi/2]\) with slit \([-w,0]\), use
\[
 g_r(z)=\frac{e^{-z}}{(1+\epsilon\sqrt{1-e^{-2z}})^2}-e^{z-2r}
\]
with square root of positive real part. As in XXIV §3, \(\Re g_r\le0\) on the outer boundary, and on the two lips \(\Re g_r(s)\le e^{-s}\). For the latter just take the modulus of the first summand. The former holds for either r used below.

On the slit, insert (7) into \(G(b_0-Z+s)\) for \(|y|\le\epsilon^2\). There is no wrap since \(|b_0-Z|=O_t(\log k)\) for fixed t, and uniformly for \(k>t\), \(0\le b_0\le Z,\ Z+w+1<P/2\). The input is always to the left of \(b_0+1/2\). It is therefore at most
\[
                  \exp[-M e^{-s}e^{-y+t'}],\qquad 0\le t'\le1/8
\]
where \(t'\) is the variable of h. The sign of \(t'\) matters. After multiplication by \(\exp(M\Re g_r)\) this part costs at most \(\exp(2M\epsilon)\). The remaining part is bounded by
\[
       C\sqrt B\, 100kN^d
             \exp\big(M(1+1/\epsilon)-4B\epsilon^4/P^2\big)=o(1).
\]
The maximum modulus principle and (6) give, throughout the slit rectangle,
\[
            \log|G(b_0-Z+z)|+M\Re g_r(z)\le o(k^{J-1}/\log^2 k).   \tag{8}
\]
The relative-in-k errors here can be made uniformly small by increasing t.

For \(X_{k-1}\le x\le X_k\) take \(z=x-b_0+\epsilon\). Then
\[
 g_r(z)\ge e^{-(x-b_0)}(1-5\epsilon),\qquad
 F(b_0+1/2)-F(x)\ge c_0/(k\log^2 k).
\]
The latter follows by integrating \(-F'\) over at least half a unit, with \(x\le Z\). By (8) and the definition of \(\epsilon\),
\[
              G(x-Z+\epsilon)\le
       \exp\big(-ANe^{-x}F(x)-c_1 k^{J-1}/\log^2 k\big).                          \tag{9}
\]

To recover the point value put \(\eta=1/(200N^d)\). The ordered transfer eigenvalue comparison in XXIV §5 gives \(D_N(b(x+s))\ge D_N(b(x))/4\) on \(0\le s\le\eta\), since \(0<b'\le1\). For each \(|y|\le\epsilon^2\) integrate h over
\[
                  \epsilon+y-\eta\le t'\le\epsilon+y.
\]
Here \(t'\ge\epsilon/2\), the taper is at least \(e^{-e}\), and the argument of the input corresponds to one of those \(x+s\). By (5) and the kernel tail,
\[
          G(x-Z+\epsilon)\ge c_2\eta\,e^{-C'\epsilon^{-q}}D_N(b(x)).
\]
The loss in the logarithm is \(O(k+(k\log^3 k)^q)=o(k^{J-1}/\log^2 k)\). This proves (3).

## 4. Anchor the free Taylor data at a crossing

Select the infinite subsequence with bounded \(H_k\). Fix \(\delta=10^{-4}\). We claim that for large enough fixed V,
\[
                 G(v)<\delta\quad (b_0-Z\le v\le -V)                            \tag{10}
\]
eventually on this subsequence. Indeed \(Z-b_0\to\infty\). The estimate on the slit with \(M/2\) in place of M gives
\[
                  G(b_0-Z+s)\exp((M/2)\Re g_r(s))\le e^{-cM}
                  \qquad (-w\le s\le0),
\]
for \(r=Z-b_0+2\), by \(e^{-\epsilon^2}-1/2>1/3\) and the same tail bound. The real G itself is at most \(e^{-cM}\) there by (7) and the tail bound.

Suppose \(v_0\) is the first point violating (10). Then \(G(v_0)=\delta,\ 0\le G\le\delta\) throughout \([v_0-1,v_0]\). By (6) its p-th derivative is bounded on the full closed strip. Interpolate the Taylor polynomial of degree \(p-1\) at \(v_0\) on p fixed-offset distinct points of this real interval. The remainders are uniformly bounded, so the first p Taylor coefficients are uniformly bounded too. Taylor integration on straight lines now yields
\[
                    |G(z)|\le C(1+|z-v_0|)^p\qquad (|\Im z|\le\pi/2).
\]
The constant here is independent of k, V and the crossing. This argument recovers control on the missing mode without a hypothesis on the mean.

On the new slit rectangle apply the maximum modulus principle to
\[
         \frac{G(b_0-Z+z)\exp((M/2)g_r(z))}
              {(4+i(b_0-Z+z-v_0))^p}.
\]
The denominator is bounded below by a constant times \((1+|b_0-Z+z-v_0|)^p\). The outside boundary and the slit estimates bound the quotient uniformly. At \(z_0=v_0+Z-b_0\in(0,r-2]\), \(g_r(z_0)\ge .95e^{-z_0}\) for all sufficiently large k. Therefore
\[
                    \delta\le C' \exp(-.475 A e^V),
\]
which is impossible for large enough V. This proves (10).

Take \(I=[-V-1,-V],\,I'=[-V-3/4,-V-1/4]\). The displacements \(t'-y\) with \(0\le t'\le1/8\), \(|y|\le\epsilon^2\) fit in the end margins. Fubini and nonnegativity give
\[
    \tfrac1{2e}\int_{I'}D_N(b(Z+v))\,dv
       \le\tfrac12\int_{I'}W_k(v)\,dv\le\int_I G(v)\,dv\le\delta .
\]
Since \(2e\delta< |I'|\cdot.01981\), Fatou yields a positive measure set of v with lower limit strictly below .01981. Choose one of them and a further subsequence. The asymptotic \(R(b(x))\sim\alpha^{-\kappa}e^x/512\) gives (4).

## 5. Controls, and why the precise width still matters

For the **interacting** Wilson circle, (3) is inconsistent with the Ward lower bound at eight of the circle audit. Hence the first part of (2) must fail. For interacting 5D SU(2) the same implication applies given an independent failure of (3). We do not have that lower bound here.

Use \(p=1,\rho=1/2,a=1,J=3\) for numerical checks. Take \(T_k=D_N\) in the two free controls of XXIII, removing zero momentum. Their oscillator spectra are coupling-independent at fixed lattice size. The 12 lowest photon modes in 4D give \(D_N>.208\). In 5D the 24 momentum-polarization modes with three colors give 300 independent pairs after global singlet projection, hence \(D_N>.222\). For the constant-in-coupling signals multiplied by the stated taper, integration by parts twice gives
\[
    |\omega|\left|\int W_k(v)e^{-i\omega v}dv\right|
        \ge D_N(.99-2/|\omega|)\qquad(k\ge 3)
\]
at period frequencies. Indeed the endpoint difference of the taper exceeds .99 and the derivative has endpoint sum plus total variation at most 2. At \(k=32,n=\pm652\) alone the bounds on \(H_k\) exceed \(5.73\cdot10^{17}\) and \(6.12\cdot10^{17}\), respectively. Taking \(|\omega|\sim k^J\) gives failure of the growth bound. These free signals lack the small-b start of the Wilson theory. They test the seminorm directly.

A separate analytic benchmark for the **whole input** W is
\[
                      f_q(v)=\frac{e^{-2\cosh v}}{2\cosh(qv)}.
\]
At \(q=1\), \(H_k\) stays bounded. To see this extend the integral to the real line at error \(O(e^{-\exp(2k)})\). For positive frequency shift down to depth \(\pi/2-(1+\omega)^{-1}\). With depth y the denominator has modulus at least \(2\cos y\), and \(\int e^{-2\cosh v\cos y}dv\le2/\cos y\). This gives a polynomial times \(\exp(-\pi\omega/2)\), enough after the discount.

At \(q=1+51/(121k)\) shift down to \(y=\pi/2-1/k^2\). The crossed pole at depth \(u=\pi/(2q)\) contributes
\[
                    (\pi/q)e^{-2\cos u}e^{-u\omega}.
\]
The remaining integral costs \(O(k^3)e^{-y\omega}\) by the same integral bound and \(|\cos(qy)|\gtrsim 1/k\). Vertical edges vanish by double exponential decay. With \(\omega\sim k^4\) from (1), the pole dominates even after period truncation. Thus \(\log H_k\gtrsim k^3\) and (2) fails. At \(k=32,\ n=21361416\) the lower bound on \(\log H_k\) already exceeds 20388. This is a width benchmark, not a model of the SU(2) pressures. In particular approximating just the limiting profile at fixed frequencies would miss this failure.

Run `python3 -O -W error rimtest.py` beside pressureband.py. Its rational checks cover both oscillator controls and the finite pole estimate. The very large finite band in (1) is an analytic sufficient condition. Direct floating point evaluation at that bandwidth by quadrature is not justified.
