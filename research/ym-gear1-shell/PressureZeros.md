# The signed replica estimate XI. A first failure needs at least order n over log n distinct uncancelled Fisher zeros on every large pair of ordinary cubes

We give a coupling propagation test for the **unmodified** periodic four-dimensional Wilson theory. It takes data from equal cubes of integer sides n and 2n only. Zeros need not be absent from a complex neighborhood, even one crossed during continuation. A fully cancelled zero costs nothing, and multiplicities of the others need not be charged. The test does not yet establish the required upper bound on the number of zeros in the scaling window.

## 1. Finite statement

Write \(Z_n(z)\) for the equal-cube Wilson partition with weight \(\exp(z\sum_p\operatorname{Re}U_p)\), normalized trace, product Haar probability. Put
\[
 P_n=n^{-4}\log Z_n,\quad Y_n=P_n-P_{2n},\quad
 D_N=\log Z(N/2,N,N,N)-\tfrac12\log Z(N,N,N,N)
\]
on the nonnegative real axis, with N even. Let \(\mathcal Z_n\) be the set of distinct zeros **or poles** of \(Z_n^{16}/Z_{2n}\) after cancellation. These are the actual poles of the meromorphic function \(Y'_n\). For real b and positive h use
\[
                  A_n(b,h)=\sum_{\zeta\in\mathcal Z_n,\ |\zeta-b|\le9h}
                               \log\frac{2^{20}h}{|\zeta-b|}.                   \tag{1}
\]
Use \(d=.01981,\ \rho=26d\). Suppose on \([c-h,c]\subset[0,\infty)\) there is a common even \(L\ge28\) such that \(D_L\le d\). For **any integer** \(n\ge L\) put \(R=2^{\lfloor\log_2(n/L)\rfloor}\). Assume \(R\ge5,\ 1/(12n^4)\le h\le1\). Then on \(c\le b\le c+h\),
\[
 \boxed{\begin{split}
 D_{2n}(b)\le{}&\tfrac{16}{3}\rho^{2R}\\
 &+32h n^4(533+15\log^+(512h n^4))\,
                              4^{-R/5}\exp A_n(b,h).
 \end{split}}                                                                 \tag{2}
\]
In particular,
\[
       R\ge128+40\log n,\qquad A_n(b,h)\le R(\log 4)/10
                   \quad\Longrightarrow\quad D_{2n}(b)<.001.                 \tag{3}
\]
This implies a thermodynamic physical log transfer gap of at least \(\log(1/.026)/n\) at b by III. No trigger on the intervening interval \((c,b)\) is assumed. The interval used as input can be very short. For example \(D_{32}(0)=0\) and \(|D'_{32}|\le 6\cdot32^4\) give a starting interval through \(10^{-9}\).

## 2. Real pressure estimates

Coordinate transfer positivity gives monotonicity of the pressure per site in every side. In particular
\[
           D_{2n}\le 8n^4 Y_n,\qquad Y_n\ge0.                                 \tag{4}
\]
The first inequality compares the short denominator-normalized box \((n,2n,2n,2n)\) to the equal n cube in pressure per site. By III, from any input under the threshold, \(26D_{RL}\le\rho^R\) and \(Y_{RL}\le23 D_{RL}^2/(RL)^4\) on every such dyadic enlargement. Compare \(P_n\) with \(P_{RL}\) and \(P_{2n}\) with the limit over all equal cubes. Summing geometric volume factors gives on the input interval
\[
   0\le Y_n\le \frac{23\cdot16}{15\cdot26^2}\frac{\rho^{2R}}{(RL)^4}
               \le\frac{2\rho^{2R}}{3n^4}.                                   \tag{5}
\]
On the whole real line \(|Y'_n|\le12,\ |Y''_n|\le612 n^4\), by the range of the real action and the variance formula. At every point of the input interval one of the directions allows a step of size \(\rho^R/(24n^4)\) inside it. Taylor's formula and (5) show
\[
                  |Y'_n|\le (16+306/24)\rho^R <29\rho^R .                       \tag{6}
\]
The derivative is important here. Its meromorphic continuation has simple poles even at zeros of high multiplicity.

## 3. Complex bound after one factor per pole

Each \(Z_m\) is entire of exponential type, \(Z_m(0)=1\), and for real t,
\[
             |Z_m(t+z)|\le Z_m(t)e^{6m^4 |z|}.
\]
Jensen's formula on radius er bounds the zero count with multiplicity inside radius r about t by \(6e m^4 r\). Also no zeros occur at \(|\operatorname{Im}z|<\pi/(12m^4)\) since the real part of every Boltzmann factor is positive there. Consequently, with \(a_\zeta\) the signed residue of \(Y'_n\), we have
\[
  \sum_{|\zeta-t|\le r}|a_\zeta|\le34 r,\qquad
              |\zeta-t|\ge1/(64n^4)\quad(\zeta\in\mathcal Z_n).
\]
By Hadamard factorization of the two order-at-most-one partition functions,
\[
        Y'_n(z)-Y'_n(c)=\sum_\zeta a_\zeta
                \left(\frac1{z-\zeta}-\frac1{c-\zeta}\right).
\]
After subtraction this is absolutely convergent off the poles by the count just given. Set
\[
  E=\mathcal Z_n\cap\{|z-c|\le8h\},\quad
  \Pi(z)=\prod_{\zeta\in E}\frac{z-\zeta}{16h},\qquad G(z)=\Pi(z)Y'_n(z).
\]
On the disc of radius \(7h\) centered at c, G is holomorphic, \(|\Pi|\le1\), and
\[
                   |G|\le M=504+15\log^+(512h n^4).                            \tag{7}
\]
Indeed for a pole in E, \(|\Pi(z)/(z-\zeta)|\le1/(16h)\). Its contribution after subtraction is bounded by \(7|a_\zeta|/(16|\zeta-c|)\), whose sum is at most \((7/16)34(1+\log^+(512h n^4))\) by partial summation. For an outside pole, \(|z-\zeta|\ge|\zeta-c|/8\). The sum is at most \(56h\cdot68/(8h)=476\) by integrating the count against \(2r^{-3}\) from \(8h\) to infinity. Include 12 for the initial derivative. This proves (7), independent of c.

## 4. Extrapolation and a path to the actual target

Let \(k=\lfloor R/5\rfloor\). Interpolate G on \([c-h,c]\) at the \(k+1\) extrema of the Chebyshev polynomial \(T_k\), in the coordinate \(y=1+2(z-c)/h\). On the whole **complex disc** \(|z-c|\le h\), each fundamental polynomial in absolute value is bounded by its absolute value at \(z=c+h\), since every root is in the real segment to the left. Their absolute sum there is \(T_k(3)\le6^k\) by the alternating signs. By (6) the interpolant is bounded by \(29\rho^R6^k\). The divided difference for the error is bounded by \(M/(6h)^{k+1}\) by the simplex formula for divided differences and Cauchy's estimate on the convex hull. The nodal product is bounded at the same right endpoint. In y it is \(2^{1-k}(y^2-1)U_{k-1}(y)\) with the second-kind Chebyshev polynomial. Thus the relative error factor is at most
\[
           \frac{8\cdot 2^{1-k} U_{k-1}(3)}{12^{k+1}}
                 \le4^{-k-1},
\]
using \(U_{k-1}(3)\le6^k/(2\sqrt8)\). Since \(24\rho^5<1\),
\[
                     \sup_{|z-c|\le h}|G(z)|\le(29+M)4^{-R/5}.                 \tag{8}
\]

We need division by \(\Pi\) only on one path. There is a point \(c'\in[c-h/2,c]\) such that, with \(N=|E|\),
\[
                 -\log|\Pi(c')|\le (1+\log64)N .
\]
Average on that interval. The contribution of each pole is worst for a real pole at its midpoint, by projection to the line and symmetry of the decreasing logarithmic kernel. Let w be uniform on the complex disc of radius h at c and join \(c'\) to w and w to b by straight segments. For a segment from either endpoint p, its distance from any pole is at least
\[
            |p-\zeta|\cdot|\sin(\arg(w-p)-\arg(\zeta-p))|.
\]
The argument density is at most \(2/\pi\), by integration in polar coordinates to distance at most \(2h\). Thus the expected sum of the negative log sine penalties, over both segments and all poles, is at most \(8(\log2)N\). Select one w with this bound. On that whole path,
\[
 -\log|\Pi|\le \sum_{\zeta\in E}\log(16h/|b-\zeta|)
                     +(1+14\log2)N\le A_n(b,h).
\]
Indeed both endpoint log losses are nonnegative and \(1+14\log2<16\log2\). Also all these poles lie within \(9h\) of b. The path avoids every pole and has length at most \(4h\).

The real part of the integral of \(Y'_n\) on that path is **exactly** \(Y_n(b)-Y_n(c')\). Winding contributes only imaginary periods of logarithms. Thus even an accumulation of poles near an intervening real point need not be priced by their distances from that point. Apply (5), (8) and (4) to obtain (2). Under (3) the second term is bounded by \(32(628+60\log n)2^{-25}n^{-1}\), since \(\log2>.69\). This decreases for \(n\ge1\). Adding \((16/3)\rho^{256}\) gives less than .001.

## 5. A necessary concentration at any boundary of success

Let
\[
   \mathcal G=\{b\ge0:\text{some even }L\ge28\text{ has }D_L(b)<d\}.
\]
The set is relatively open, and replacing \(<\) by \(\le\) gives the same set by III. A compact subinterval of \(\mathcal G\) admits a common L as in §1. Indeed take a finite subcover by strict triggers. For each original trigger, III §4 bounds the excited heat at time \(R/2\) on every spatial cube of side \(N\in[R,2R]\), \(R=2^j L\), by \(\rho^{2^j}\). Increasing time to \(N/2\) only reduces it. Thus all sufficiently large even N work uniformly on the finite subcover.

Suppose the component of \(\mathcal G\) containing zero has a finite right endpoint B. For every \(0<h\le1\) with \(2h<B\), use a common L on \([B-2h,B-h]\). Necessarily
\[
 \boxed{\qquad
  \liminf_{n\to\infty}\frac{A_n(B,h)}n\ge \frac{\log4}{10L},\qquad
  \liminf_{n\to\infty}\frac{\log n}{n}
     \#\{\zeta\in\mathcal Z_n:|\zeta-B|\le9h\}
                   \ge \frac{\log4}{40L} .\qquad}                            \tag{9}
\]
Indeed \(D_{2n}(B)>d\), \(R>n/(2L)\) and the prefactors in (2) are polynomial up to a logarithm, giving the first bound. Each summand in (1) is at most \(\log(2^{26}h n^4)\) by the elementary strip, giving the second. These are statements for **every sufficiently large integer** n in the liminf sense. The constants depend on h through the earlier common trigger.

It follows, for example, that to obtain the fixed-cutoff gap at every \(0\le b\le b_{\max}\) it suffices that every \(B\in(0,b_{\max}]\) have arbitrarily small h with
\[
                \liminf_{n\to\infty} A_n(B,h)/n=0 .
\]
A sufficient count condition is \(o(n/\log n)\) along some sequence for each such disc, even counting all distinct zeros of the two original partitions. Conversely (9) requires concentration at a failure, without asserting that such concentration suffices for failure.

If in §1 one has \(\limsup A_n(b,h)/n=a<\log4/(10L)\), the physical thermodynamic log gap at b is at least \(\log4/(10L)-a\). Apply III with the starting size \(2n\) and use (2) in \(\log(1/(26D_{2n}))/n\), then pass to the limit. A fixed-cutoff conclusion of this kind does not by itself bound the gap in running physical units.

Run pressurezeros.py in standard Python. It checks rational constant comparisons and the nodal recurrence, and tests cancellation on a small algebraic fixture. It does not count zeros of any scaling-window Wilson partition.
