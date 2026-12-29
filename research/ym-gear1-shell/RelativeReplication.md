# The signed replica estimate VII. Relative spatial doubling with constant 27 after entry and limiting constant 8

This addresses Target A of the replica audit for the original isotropic four-dimensional SU(2) Wilson law. III gave absolute quadratic propagation. The estimate here has the **actual longer-time defect in the denominator**, even for a spectrum with very many excited states. It applies after a specified initial enlargement. There is no use of a single flat-boundary observable or thermal fit.

## 1. Result

Suppress b in the unmodified periodic partition function \(Z(t,v)\) at integer time t and three integer spatial lengths v. Use any single scalar normalization per unit volume. Set
\[
 A_p(t,v)=\log Z(t,v)-p^{-1}\log Z(pt,v),\qquad
 F_p(b;R,t)=A_p(t,(R,R,R)),\qquad D_R=F_2(b;R,R/2).
\]
Assume \(b\ge1\) and **one even** \(L_0\ge28\) with \(D_{L_0}\le .01981\). Then for **all integers** \(L\ge3072 L_0\) and \(p\ge2\) integral,
\[
 \boxed{\quad F_p(b;2L,L) \ \le\ 27\,F_p(b;L,L).\quad}                        \tag{1}
\]
In particular the coefficient is below 32. For \(Q=L/L_0\to\infty\) there is the stronger uniform result for all three \(v_i\in[L,2L]\),
\[
 A_p(L,v)\ \le\ \frac{|v|}{L^3}
        \big[1+O((\log Q)^2/Q)\big]\, F_p(b;L,L),\qquad |v|=v_1v_2v_3 .         \tag{2}
\]
Thus the limiting upper coefficient for doubling is eight. The same statements hold with the ground-normalized log heat in place of \(A_p\) on either or both sides, including \(p=\infty\).

The seed is a hypothesis at the **same** coupling. In particular (1) is not asserted at \(L=L_0\). On that first scale and all subsequent doublings III supplies \(D_{2L}\le26D_L^2\) instead, and already the fixed-coupling gap at every intermediate size. The existence of appropriate initial boxes in the weak crossover remains open. This paper requires no new trigger statistic.

## 2. A short heat on larger spatial boxes

Write \(q(t,v)=\log Z(t,v)/(t|v|)\), and \(X_v(t)=\sum_{j>0}(\lambda_j(v)/\lambda_0(v))^t\) with multiplicities. By transfer positivity on **all** axes, q is decreasing in each side, with common infimum \(q_\infty\) as all sides grow. It is bounded below by the bounded face log weights. In particular
\[
                   \log(1+X_v(t))\le t|v|\,[q(t,v)-q_\infty].
\]
Here the top log eigenvalue per spatial site, obtained as time tends to infinity with v fixed, is at least \(q_\infty\). The spectrum and energies are always from the physical Wilson transfer.

At \(R=2^j L_0\), put \(r=26\cdot.01981=.51506\). The all-integer proof of III §§2–4, including the final y=2 density bracket, gives
\[
 D_R\le r^{R/L_0}/26,\qquad q(R^4)-q((2R)^4)\le23D_R^2/R^4 .
\]
Here \(q(R^4)\) indicates four equal periods. Summing the latter from R up, using monotonicity of \(D_R\) along this sequence, gives
\[
 q(R/2,R,R,R)-q_\infty
   \le (2+23\cdot.01981\cdot16/15)D_R/R^4 < (5/2)D_R/R^4.
\]
Thus for \(v_i\in[L,2L]\), \(R\le L,\ n=R/2\),
\[
             \log(1+X_v(n))\le \tfrac{10}{26}(L/R)^3 r^{R/L_0}.                 \tag{3}
\]
Use the largest such dyadic R at most \(2L/192\). Then \(R\ge32L_0,\ R>L/192\). Equation (3) is at most .001639, less than \(\log(1+e^{-6})\). The power inequality now gives
\[
           X_v(n)<e^{-6},\qquad m_v:=-\log X_v(L)\ge6 L/n\ge1152 .
\]
By the plaquette trial VI, **also**
\[
                              M_v=m_v/L\le74 .                                \tag{4}
\]
The upper bound in (4) makes the integer rounding uniform. An upper bound on the excited heat alone would not supply it.

## 3. A relative estimate for changing one spatial side

Start with one spatial axis still of length L and replace it by yL for \(1\le y\le2\), keeping both lengths integral. Write v and w for the old and new spatial boxes, \(x=X_v(L),\ x'=X_w(L),\ M=M_v\). For any \(s\in(n/L,1)\) with sL integral, coordinate monotonicity gives
\(\log Z(sL,w)\le y\log Z(sL,v)\), and exchanging time with the changed axis gives \(\log Z(L,w)=\log Z(yL,v)\). Therefore
\[
 \log(1+(x')^s)-s\log(1+x')
 \le \log(1+X_w(sL))-s\log(1+X_w(L))
 \le y\log(1+X_v(sL))-s\log(1+X_v(yL)).                                      \tag{5}
\]
Only the positive spectra and the true integer comparisons enter. The first inequality uses subadditivity of the concave power s.

Choose the integer time specifically for the **old** heat,
\[
  k=\lceil6/M\rceil,\quad h=k/L,\quad s=1-h,\quad z=e^{kM}=x^{-h}.
\]
By (4), \(6\le kM\le74,\ h\le6/1152+1/L<.006\). Hölder interpolation from n to L and \(X_v(n)<1\) give
\[
            X_v(sL)\le x^{1-h/(1-n/L)}
                          \le xz\exp(74/191).
\]
This interpolation permits unbounded spectral multiplicity.

Suppose \(x'\ge d x,\ d=1.495 y\). The leftmost function in (5) increases with \(x'\in(0,1)\). Substitute dx, use \(\log(1+t)\ge t-t^2/2\) and divide by \(y x z\). The result is at least
\[
 \frac{d^{1-h}}{y}(1-(dx)^s/2)-\frac{d}{y z}
   \ \ge\ 1.495\big[(1-.006\cdot1.1)(1-e^{-10}/2)-e^{-6}\big]
    \ >\ 1.4813 .
\]
We used \(d\le2.99<e^{1.1}\). But the upper bound from (5) after division is at most \(e^{74/191}<1.4733\), a contradiction.

Apply \(x'<1.495 y x\) on the three axes successively. The factor relating X to the input defect costs at most \(1/(1-x)\) since
\[
 \log(1+x)\ge A_p(L,v)\ge A_2(L,v)
     \ge\log(1+x)-\tfrac12\log(1+x^2)\ge x-x^2 .
\]
The middle comparison is the power norm inequality including the top. In particular \(2.99^3/(1-e^{-10})<26.733<27\), proving (1).

## 4. Asymptotic volume coefficient

Let R instead be the largest dyadic multiple of \(L_0\) at most \(20L_0\log Q\). Then \(n/L\le 10\log Q/Q\), and (3) gives \(X_v(n)\le Q^{-3}\) for all large Q since \(-\log r>.66\). Thus \(m_v\ge.3Q,\ M_v\le74\). Take \(k=\lceil(\log Q)/M_v\rceil\). Now
\[
       \log Q\le kM_v\le74+\log Q,\qquad h=O(\log Q/Q),\qquad z\ge Q .
\]
If \(x'\ge d x,\ d=y[1+C(\log Q)^2/Q]\), the same lower comparison after division is at least
\[
 (d/y)[1-O(\log Q/Q)] ,
\]
while the upper is at most
\[
 \exp\!\left((74+\log Q)\frac{n/L}{1-n/L}\right)
       =1+O((\log Q)^2/Q).
\]
The constants are independent of C once \(d\le3\). Fix C sufficiently large, then Q sufficiently large. This proves (2). Eight cannot be improved on the abstract symmetry and positive spectra alone. Independent identical two-state chains along all four coordinate directions, with a separate spin per direction and transfer eigenvalues 1 and \(e^{-1}\), have \(Z=\prod_i(1+e^{-L_i})^{\prod_{j\ne i}L_j}\). They satisfy the seed at large size and double with exact ratio eight.

## 5. Scope of propagation

For the signed combination in the replica audit the fixed-coupling part \(F_2(b;2L,L)-8F_2(b;L,L)\) is at most \(19 F_2(b;L,L)\) on the scales of (1), and at most \(O((\log Q)^2/Q) F_2(b;L,L)\) as Q grows. This is an upper bound, without taking an absolute value. The result gives no control of the change in **coupling** at an unseeded crossover. Neither the massless anisotropic example of that audit nor a single observable at flat boundaries has the inputs used in (5) and (3).

The check uses rational bounds only. The initial doubling coefficient and pressure bracket have a separate Arb check in III.
