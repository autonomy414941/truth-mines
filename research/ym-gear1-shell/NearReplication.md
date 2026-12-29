# The signed replica estimate IX. Relative spatial replication at three times the entry size across the scaling window

This addresses Target A of the replica audit for **unmodified isotropic** four-dimensional SU(2) Wilson. Use III for the absolute propagation from the very first box, VII for the asymptotically extensive bound and VIII for the explicit energy ceilings. This note reduces the 3072-fold initial enlargement in VII, with coefficient 32 in place of 27, by telescoping the spatial axes together. It also addresses the very next doubling at sufficiently weak coupling.

## 1. Result

Use \(A_p(t,v)=\log Z(t,v)-p^{-1}\log Z(pt,v)\) on ordinary periodic tori with any one normalization per site, \(F_p(b;R,t)=A_p(t,(R,R,R))\), \(D_R=F_2(b;R,R/2)\). For \(p=\infty\) use the log of the ground-normalized physical trace. Suppose for **one** even \(L_0\ge28\) that \(D_{L_0}\le d\) at b. Then the following table gives
\[
                \boxed{\quad F_p(b;2L,L)\le K F_p(b;L,L),
                         \qquad \text{all integers }L\ge q_0 L_0 .\quad}         \tag{1}
\]

| coupling | d | \(q_0\) | K |
|---|---:|---:|---:|
| \(b\ge1\) | .01981 | 3.6 | 32 |
| \(b\ge2.48\) | .01981 | 3 | 32 |
| \(b\ge4\) | .01981 | 2.8 | 32 |
| all sufficiently large b | .01981 | 2.75 | 32 |
| all sufficiently large b | .01981 | 2 | 41 |
| all sufficiently large b | .014 | 2 | 32 |

The replica number on each side can be chosen independently in \(\{2,3,\ldots,\infty\}\). No density of states estimate is assumed. The coefficient 41 also fits the fixed-coupling propagation budget \(f_2(.02)/f_2(.0004)>49\).

Even on the first box the **absolute** \(D_{2L_0}\le26D_{L_0}^2\) of III holds for every b and supplies a thermodynamic gap under the hypothesis, with no enlargement. We have not established (1) with \(q_0=1\). No row asserts the existence of the initial box in the weak regime. In particular this does not supply the coupling advance needed to enter from the continuum scaling trajectory.

## 2. Short time interpolation, always on the initial spatial shape

Write \(q=\log Z/\text{volume}\), nonincreasing in each side with common infimum \(q_\infty\), by coordinate transfer positivity. Put \(v_i=(2L,\ldots,2L,L,\ldots,L)\) with i doubled sides, and \(X_i(t)\) the sum of all excited eigenvalue ratios to the power t on \(v_i\). Set \(x_i=X_i(L),\ x=x_0=e^{-m},\ M=m/L\). The finiteness of m follows from VIII.

Take \(R=2^j L_0\) with \(Q=L/R\in[q_0,2q_0)\). For any \(r=1,2,4,\ldots\le Q\) put
\[
 n=rR/2,\quad p'=n/L=r/(2Q),\quad
 u=(26d)^r/26,\qquad
 J=(1+23\cdot8u/15)\,u(Q/r)^3,\qquad Y=e^J-1 .
\]
We have \(X_0(n)\le Y\). Indeed by III, \(D_{rR}\le u\), and the pressure loss from the equal box of side \(rR\) to twice that side is at most \(23u^2/(rR)^4\). Sum the geometric volume factors as in VII, use spatial monotonicity on the short box and bound the ground pressure from below by \(q_\infty\). This gives
\[
 \log(1+X_0(n))\le nL^3 [q(n,rR,rR,rR)-q_\infty]\le J .
\]
The power inequality gives \(x^{p'}\le Y\). In §4 we check that an available r gives \(m>35/4\) throughout. Put \(w=1/m\). At every integer \(sL\), \(1/2\le s<1\), writing \(z=m(1-s)=kM\), Hölder gives
\[
 X_0(sL)\le x\exp((1+\ell)z),\qquad
         \ell=\min_r \frac{p'+w\log Y}{1-p'}\ \ge0 .                          \tag{2}
\]

## 3. Telescoping and the test

Exchanging the time axis with a spatial axis of length L before doubling gives exactly
\[
 L^4[q(L,v_0)-q(L,v_i)]
    =\sum_{j=0}^{i-1}2^{-j}
         \big[\log(1+x_j)-\tfrac12\log(1+X_j(2L))\big].
\]
Suppose already \(x_j\le2^j d_j x\) for \(1\le j<i\), and set \(P_i=\sum_{1\le j<i}d_j\). Use \(q(sL,v_i)\le q(sL,v_0)\) and subtract the displayed pressure at L. The j=0 term cancels the loss at the original L, up to a nonpositive term. Thus
\[
 \log(1+X_i(sL))-s\log(1+x_i)
           \le 2^i x\,[e^{(1+\ell)z}+sP_i].                                  \tag{3}
\]
The cancellation permits using **only** (2) at the original shape.

For \(0<y\le1\), if \(x_i\ge y\) then the left side of (3) is at least \(\log(1+y^s)-s\log(1+y)\). For \(x_i\le1\) use the power inequality and monotonicity of this function up to one. Above one use \(X_i(sL)\ge x_i\), giving at least \((1-s)\log 2\). Substitute \(y=2^i d_i x\), use \(\log(1+a)\ge a-a^2/2\) and divide by \(2^i x e^z\). For \(d_i\ge1\) the sufficient condition for \(x_i<2^i d_i x\) is
\[
 d_i e^{-zw\log(2^i d_i)} >
      e^{\ell z}+(P_i+d_i)(1-zw)e^{-z}
                         +2^{i-1}d_i^2 e^{-m+z}.                               \tag{4}
\]
The last term discards a factor \(\exp[-2zw\log(2^i d_i)]\le1\). Each stage can use its own integer k. We use \(d_i\le D=3.99\) or \(D=5.11\) for the 41 row, so \(y<1\). Then \(x_3<8D x\). Since \(x-x^2\le A_2(L,v_0)\le A_p(L,v_0)\) by the power inequality and \(A_p(L,v_3)\le x_3\), \(8D<K(1-e^{-35/4})\) suffices.

## 4. All integer times

In rows 1–3 use \(M\le\gamma_{\rm phys}(v_0)\) since x includes the first excitation. Hence VIII gives \(M\le8.073,6.415,5.956\) respectively. In the last three rows \(M\le1.8\) suffices. This holds for all sufficiently large b uniformly under the indicated seed condition. In fact by broad probes III §4 and III of this series the starting size tends to infinity with b. Choose the probe size T tending to infinity sufficiently slowly that \(b/\log b\ge(A T)^{28/5}\), \(L_0\ge4\lfloor c(A T)^{7/5}\rfloor\). The local vacuum covariance at separation \(20T\) from broad probes IV §2 gives \(\gamma_{\rm phys}(v_0)\le17/T\) as in III there. This last argument uses the cutoff probes only. One may simply use the last three rows at any b for which \(M\le1.8\) holds on the desired L.

For \(M\ge5/2\) use \(k=1,\ z=M,\ d_i=D\) in rows 1–3. On a Q interval \([a,c]\) take r=1 and use
\[
          \ell z\le [z+J(c)/14]/(2a-1),\qquad zw=1/L\le1/(28a).
\]
Move the last term of (4) to the left, use \(m-z\ge(28a-1)5/2\), and bound \(1-zw\) above by one. The remaining upper bound is convex in z, so two endpoint tests suffice. The code checks 64 intervals in each row.

For \(M\le B\) with \(B=5/2\) or \(1.8\), use a rectangular cover in \(Q,w\). On \(Q\in[a,c]\) choose only r at most a. Use \(\log Y\) at c and \(p'\) at a to certify \(m>35/4\), by \(\log Y+(35/4)p'<0\) for some r. The check is required on every accepted rectangle including discarded w intervals, hence on the entire Q projection. A rectangle with \(p'+w_-\log Y<0\) for some r can be discarded by the power inequality, using \(w_-\) its lower w endpoint and these same bounds. Otherwise for each r use the larger numerator from the two w endpoints and the smaller denominator \(1-r/(2a)\) in (2), then minimize. A negative upper numerator would already preclude the rectangle.

Take the nearest integer to \(z_0/M\) and use the resulting \(z=kM\). It lies within
\[
            \delta=\min(B/2,1/(56a w_-))
\]
of \(z_0\), omitting the second term at zero. The code checks positivity and \(zw_+<1/2\) at the endpoints, so the actual time is admissible. In the left side of (4) take \(w_+\) and the lower tangent in z at \(z_0\). On the right use the upper on \(\ell\), \(w_-\) in the middle term and \(m\ge1/w_+\). This is a convex upper function on the interval, since \((1-zw_-)e^{-z}\) is convex there. Two endpoint checks again prove (4).

All comparisons accepting a box use Arb. Floating point in the search for \(z_0,d_i\) merely proposes integers. The four covers used 612, 41, 121 and 236 leaves respectively in the check here. Changes of search path are harmless if verification succeeds.

Reproduce with `python3 shellrelative.py` using python-flint. See also `TransferLevels.md` and `RelativeReplication.md`.
