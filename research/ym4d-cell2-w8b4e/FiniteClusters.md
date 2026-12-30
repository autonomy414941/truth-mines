# Spatial concentration and an electric trial without the neutral gap

30 December 2026, w-8b4e. Paper proof for review. We replace a
Poincaré estimate with a bound using only the number of slow
translation-invariant modes. The price is a restriction of the
measure. The mean-tail summation costs \(O((\log L)/b)\), which
still suffices. See [AllCharges](AllCharges.md) for a consequence
on sides with a large power-of-two factor.

## 1. A restricted variance inequality

Take the homogeneous Wilson lattice with conventions as in
[RecurrentSlabs](RecurrentSlabs.md) §2. Use the vacuum probability
\(\mu\) and the independent Gaussian link observations there.
Write \(n=L/2\) and assume \(R(n)\le M\). No gap input is required.

In the vacuum probability representation take the real orthonormal
basis \(v_1,\ldots,v_D\) of the neutral, spatially translation-invariant
eigenmodes of P of eigenvalue at least \(1-1/L\). This includes 1.
By Bernoulli, \((1-1/L)^n\ge1/2\), so \(D\le2M\). Let
\(v=(v_1,\ldots,v_D)\), functions of the true links. If f is a real
bounded Lipschitz function of the noisy slice, invariant under
gauge, sheets and all spatial translations, then
\[
   \|f-v\cdot c_f\|_{L^2(\mu)}^2
        \le C (L/b) E_\mu|\nabla f|^2,\qquad
       c_f=E_\mu(v f),\qquad |c_f|\le\|f\|_{L^2(\mu)} .                     \tag{1}
\]
Indeed take the conditional expectation given the true links,
use the spectral cut on its orthogonal remainder and the one-step
Gaussian Gram inequality [SquareExclusion](SquareExclusion.md) (5).
Add the conditional variance bounded by Gaussian Poincaré.

Let \(\sigma\le\mu\) be a submeasure of mass \(p>0\) supported
where the vector v has diameter at most \(1/4\). Write
\(\chi=\sigma/p\). Then every such f satisfies
\[
           \boxed{\displaystyle
       \operatorname{Var}_\chi f\le\frac{C L}{p b} E_\mu|\nabla f|^2 .}       \tag{2}
\]
A bound on the diameter alone in (1) would give an unwanted term
in the global norm of f. To remove it take a \(\chi\)-median m
and, for \(s=2^i,\ i\in\mathbb Z\), use (1) on
\[
                   h=\min(s,(f-m-s)_+).
\]
Its projection oscillates by at most \(s/4\) on the support.
On at least half the \(\chi\)-mass h vanishes. If the projected
value there is always above \(s/4\) up to null sets, the residual
squared integral is at least \(p s^2/32\). Otherwise all projected
values on the support are at most \(s/2\) essentially. On
\(f-m\ge2s\) this leaves a residual at least \(s/2\).
In either case
\[
 p s^2 \chi\{f-m\ge2s\}
       \le C (L/b)\int_{\{s<f-m<2s\}}|\nabla f|^2\,d\mu .
\]
The gradient of a Lipschitz scalar vanishes almost everywhere on
its level sets, and the noisy input has a density. Add the
corresponding bound for \(-f\) and sum over i. The bands on the
right are disjoint, while for any \(u>0\) some \(s\in[u/4,u/2]\)
occurs. This proves (2). A weak second-moment tail estimate
without the disjoint gradient charges could lose a logarithm.

## 2. Selecting parts of the common slice

Use \(\nu=\min(\mu,\mu_1,\mu_2,\mu_3)\) as in
[SpaceTails](SpaceTails.md), where \(\mu_i\) is the unnormalized
time-n circle with a shift of n along axis i. Include the same
conditional Gaussian observations after taking the minimum.
Suppose \(\sigma\le\nu\) has the diameter condition of §1,
mass \(p\ge p_0>0\), and is invariant under all spatial translations.
Constants may depend on \(p_0,M\).

For a gauge- and sheet-invariant K-Lipschitz reading f supported in
width \(W\le L/4096\), put \(\bar f=L^{-3}\sum_x f_x\) using all
physical translations. Then
\[
 \begin{split}
  \Pr_\chi\{|f-\bar f|>r\}&\le C \exp(-c b r^2/(K^2 W)),\\
       \operatorname{Var}_\chi\bar f
                            &\le C K^2 W^3/(b L^2),\\
        \operatorname{sd}_\chi f&\le C K\sqrt{W/b}.
 \end{split}                                                               \tag{3}
\]
The first bound uses just the shifted temporal comparison and
three spatial averages of SpaceTails §§3–5, restricting by
\(\sigma\le\mu_i\) and using \(R(n)\le M\). The second uses
(2) since the spatial average has price \(K(W/L)^{3/2}\) by overlap
counting. Invariance gives \(E_\chi\bar f=E_\chi f\), proving the last
bound. We need no spectral information on nonzero momentum states
for (2), and no gap even at momentum zero.

If \(\nu(1)\ge w_0>0\), a suitable \(\sigma\) always exists with
\(p_0\) depending only on M and \(w_0\). Indeed
\(\int |v|^2\,d\nu\le D\). Keep a ball of fixed radius containing
at least half the mass, partition it into finitely many cells of
diameter at most \(1/4\), and restrict to a largest cell by mass.
These restrictions preserve translations because v itself is
translation invariant. The same construction can be applied to
any translation-invariant submeasure of \(\nu\).

## 3. Summing the tails

Assume \(L\to\infty,\ m/b\to0\) with \(m=1+\lceil\log_2 L\rceil\).
For each grid of RecurrentSlabs §2 take the events \(\Omega_j\)
there and put \(\chi_j=\chi(\cdot\mid\Omega_j)\). For sufficiently
large fixed \(C_{\rm top}\) (and hence \(J=\log_2(N/C_{\rm top})\))
we have
\[
  \chi(\Omega_J^c)=o(1),\qquad
                \sup_x\|d_j(x)\|_{L^2(\chi_j)}\le C_0/\sqrt b
                         \quad (0\le j\le J).                               \tag{4}
\]
Here the second moment is on the **conditioned** measure. We give
the changes in the induction, since the exceptional probabilities
are no longer negligible on the scale \(1/b\).

At level zero the radial failure in \(\chi\) has probability
\(O(L^3e^{-c b})\), and the initial second moment on \(\chi_0\)
follows as in RecurrentSlabs from \(\mu\ge p_0\chi\).
Suppose the induction has reached level k and the good probability
is at least \(1/2\). For \(s_k=2^k\), let B be the extension of
the local normalized square norm \(B_{k,r}(x)\) in
[MixedFibers](MixedFibers.md) §3,
\(0\le r\le\min(h,J-k)\), \(h=\lceil\log_2(m+1)\rceil\).
On \(\chi_k\) its second moment is \(O(C_0^2/b)\) by the induction
bound. On \(\chi\) its standard deviation is \(O(2^{-r}/\sqrt b)\)
by (3) since the price and width are bounded by
\[
             C 2^{-3r/2}/\sqrt{s_k},\qquad C s_k 2^r
\]
respectively. Thus \(E_\chi B=O((C_0+1)/\sqrt b)\), by restricting
the centered estimate to \(\Omega_k\) and using its probability
lower bound. This is \(o(m^{-1/2})\) at fixed \(C_0\).

For the threshold \(\eta(m^{-1/2}+2^{-r})\) use a deviation
\(\eta 2^{-r}/4\) in both terms of (3). The first term costs
\(O(L^3(m+1)^2 e^{-cb})\) summed over all positions and tests.
For a spatial mean, Chebyshev and (3) cost at most
\(C(s_k2^r/L)^2/b\) per distinct mean. There are at most
\(N/s_k\le L/s_k\) such means for k and r by translation covariance
on the two uniform axes. Consequently the **entire** sum is at most
\[
      \frac{C}{b}\sum_{r=0}^h 4^r\sum_{k=0}^{J-r}\frac{2^k}{L}
                  \le \frac{C'}{b}\sum_{r=0}^h 2^r
                  \le C''(m+1)/b=o(1).                                    \tag{5}
\]
Use empty sums for negative upper indices. Thus any partial
induction keeps the good probability above one half eventually.

At level \(j=k+1\), restrict the variance bound (3) for extended
readings to \(\Omega_j\), paying at most a factor two for the
variance. In RecurrentSlabs (5) this bounds the standard deviations
of the unit-product readings on \(\chi_j\) by \(C/\sqrt b\) without
any exceptional-error term. The measure \(\chi_j\) is invariant on
the two uniform axes and \(\mu\ge(p_0/2)\chi_j\). At any earlier
level i the bound on \(E_{\chi_j} d_i(x)^2\) is at most \(2C_0^2/b\)
by nesting. These are exactly the inputs to RecurrentSlabs §§3–4,
with \(p_0/2\) in place of the overlap. Choose the even slab count
there for that fixed lower bound and then choose the top divisor.
The same contradiction yields the new chord bound under
\(\chi_j\) with constants independent of \(C_0\). The first-failure
argument there, now using (5) at every partial induction, proves
(4). The seam mean-square comparison, on each good event under
\(\chi\), remains \(O(C_0^2 m/b)\).

## 4. Consequences under an arbitrary fixed positive overlap

For constants \(M<\infty,\ w_0>0\), there are \(A,C\) such that
for all sufficiently large even L,
\[
   \boxed{\displaystyle b\ge A\log L,\quad R(n)\le M,\quad
        \nu(1)\ge w_0
       \quad\Longrightarrow\quad g_{\{i\}}\le C/(bL)
                            \quad(i=1,2,3).}                                 \tag{6}
\]
No neutral gap is assumed. Work first with \(m/b\to0\).
Choose a positive cell as in §2. On this same cell take the three
grids in [CommonRoots](CommonRoots.md) §3 and apply (4).
The common good event has vacuum probability bounded below.
That section gives a charged reading with positive second
moment uniformly and price \(C/\sqrt L\). Center symmetry,
conditional variance and the Gram inequality give a trial of
its character of cost \(O(1/(bL))\). Apply the leading singleton
ordering in CommonRoots (4). The sequential argument of that
paper gives fixed constants in (6).

For the full-time traces per character \(z,x,y,w'\) of respective
weights \(0,1,2,3\), we have \(x\ge1-o(1)\). The nonnegative
triple twist gives \(z+3y\ge3x+w'\), so
\[
         R(n)\ge R(L)\ge6-o(1),\qquad
         D\ge\tfrac12\log6-o(1),\qquad q\ge1/M-o(1).                        \tag{7}
\]
The use of a single restricted part alone does not let us multiply
the singleton tests with a uniform positive norm. For example the
identity transfer on the six signed coordinate directions, with
the center acting by signs, has \(z=3,x=1,y=w'=0\). Each coordinate
has positive second moment but every product of two distinct
ones vanishes. This is a finite arithmetic test of (7).

For use with several parts, all the constructions in (4) can
use the **same** \(\Omega_j\), top divisor and link formulas on
any bounded number of cells of mass at least \(p_0\). Only the
estimates use the cell restrictions. In particular a Lipschitz
extension from the full good set is common to all these cells.

**Checks.** Run **check_finite_clusters.py** with NumPy.
The script tests the restricted variance with the separate
projection and integration measures, the failure of global
variance with several slow modes, and the full mean-tail sum
through \(m=4096\). It includes additional tests for AllCharges.
