# The signed replica estimate XIII. One real cumulant per dyadic scale, a divergent series and logarithmically shrinking Fisher radii

Here is a purely real continuation criterion on ordinary 4D SU(2) Wilson. It uses **one order near log side**, with one-sided control of a **difference** between two pressures. A sufficient Fisher-zero version allows distances decaying like \(1/(\log n\log\log n)\) for side n, even on a compact coupling interval containing an alleged transition. All conditions below are sufficient tests or necessary consequences of failure. We do not know the required upper estimates for the scaling window.

## 1. The series

Use \(P_n=\log Z_n/n^4\) on isotropic periodic cubes as in XI. For one fixed \(B>0\) and \(q\ge1\), define
\[
 H_q(f)=\max_{0\le x\le y\le B}
        \frac{f^{(q)}(y)-f^{(q)}(x)}{q!}.
\]
Only the upward change counts. This can be bounded by \(\int_0^B (f^{(q+1)})_+/q!\), or by twice the supremum of \(|f^{(q)}|/q!\). The derivative \(P_m^{(q)}\) is precisely the q-th cumulant of the sum of the \(6m^4\) normalized plaquette traces, divided by \(m^4\), with ordinary Wilson weight at the evaluation point.

For \(k\ge48,\ n=2^k,\ q=k-1\), use
\[
 r_k=\max_{\substack{n\le m\le2n\\4n\le M\le8n}}
        \min\{1,H_q(P_m-P_M)^{-1/q}\}.                                         \tag{1}
\]
The sides are integers. Take radius one if the denominator vanishes. A single choice of pair, such as \(m=n,M=4n\), suffices for a lower bound. Then
\[
 \boxed{\qquad\sum_{k\ge48}r_k=\infty
   \quad\Longrightarrow\quad
   \inf_{0\le b\le B}\gamma(b)>0.\qquad}                                        \tag{2}
\]
The conclusion includes a common periodic trigger and the gap on all sufficiently large integer spatial cubes and their thermodynamic vacuum limits. No statement about nontrivial reconstruction in running physical units is built into (2).

For instance, (2) applies if the relevant derivatives of the two pressures are individually bounded by \(C^q(q!)^2\), with C independent of k. More generally the right side of this derivative assumption can be multiplied by \((\log(q+2))^q\). Indeed \(q!\le q^q\) gives a divergent lower series. The hypothesis only concerns these orders on the chosen pairs. It need only hold at a set of k giving a divergent subseries. In particular a Gevrey order two bound suffices here despite not giving analytic continuation in general.

## 2. Quantitative propagation

Write
\[
 D_L=\log Z(L/2,L,L,L)-\tfrac12\log Z(L,L,L,L),\qquad
 t_k=10^{-5}3^{-k}.
\]
Let \(a_k\) be the largest a in \([0,B]\) on which \(D_{2^k}(b)\le t_k\) for every \(0\le b\le a\). We claim
\[
 \boxed{\qquad a_{k+2}\ \ge\
   \min\{B,\ a_k+\min(a_k/3,r_k/192)\}.\qquad}                                \tag{3}
\]
Start with \(a_{48}\ge\min(B,10^{-9})\). In fact the action range gives \(|D'_{32}|\le6\cdot32^4\), so this interval has \(D_{32}\le.01981\). Use III to iterate \(D_{2L}\le26D_L^2\). Also \(a_{k+1}\ge a_k\) by \(26t_k^2\le t_{k+1}\). If \(a_k<B\) forever, (3) and the positive starting length force \(\sum r_k<\infty\), since \(r_k\le1\) and \(\sum_{k=48}^K(a_{k+2}-a_k)\le2B\). This proves (2) from (3). At any successful k, III gives the simultaneous lower bound \(2^{1-k}\log(1/(26t_k))\) for all spatial sides at least \(2^k\). The constants in (3) were chosen for simplicity of a summability test, not for a practical first simulation size.

To prove (3), first use coordinate monotonicity of pressure and the density loss bound \(P_n-P_{2n}\le23D_n^2/n^4\) of III. For every allowed pair and \(Y=P_m-P_M\),
\[
  0\le Y\le P_n-P_\infty\le\frac{25t_k^2}{n^4}\quad (0\le b\le a_k),
    \qquad D_{4n}\le128n^4Y\quad (b\ge0).                                      \tag{4}
\]
Indeed the sum of the dyadic volume factors is \(16/15\), all later defects are at most \(t_k\), and in the latter comparison the numerator box has sides \(2n,4n,4n,4n\). The second estimate uses no information about \(D_n\).

Put \(a=a_k,\ \delta=\min(a/3,r_k/192)\), select a maximizing pair in (1) and interpolate Y at k Chebyshev roots on \([a-3\delta,a]\). Consider \(a<b\le\min(B,a+\delta)\). In the coordinate mapping the interpolation interval increasingly to \([-1,1]\), b has coordinate at most \(5/3\). Each absolute Lagrange coefficient is nondecreasing to the right. Their sum at \(5/3\) is at most \((3/2)3^k\), since the root derivatives of \(T_k\) have magnitude at least k, the distance to every root is at least \(2/3\) and \(T_k(5/3)=(3^k+3^{-k})/2\). The positive monic nodal product at b is at most \(2(9\delta/4)^k\).

For the error use the recursive divided difference with extreme nodes \(x_1<b\), where \(x_1<\cdots<x_k\) are the roots in coupling coordinates. In
\[
 (b-x_1)[x_1,\ldots,x_k,b]Y
   =[x_2,\ldots,x_k,b]Y-[x_1,\ldots,x_k]Y
\]
the two terms on the right are averages of \(Y^{(k-1)}/(k-1)!\) by the simplex formula. Use the **same** uniform barycentric coordinates, matching \(x_i\) to \(x_{i+1}\) and \(x_k\) to b. The first evaluation is always to the right of the second. The whole right side is therefore at most \(H_q(Y)\), with its sign retained. As \(b-x_1\ge3\delta/2\), the upper interpolation error is at most
\(3(9\delta/4)^{k-1} H_q(Y)\).

Combining with (4) gives
\[
 D_{4n}(b)\le128\left[\tfrac32 3^k\,25 t_k^2+
                3\cdot16^k(9/(4\cdot192))^{k-1}\right]<t_{k+2}.
\]
After division by \(t_{k+2}\) the first term is .432 and the second is less than .030 at 48 and decreases with ratio \(9/16\). This proves (3). The improvement over repeatedly invoking a fixed trigger from a fixed accuracy is to carry the polynomially decaying \(t_k\) forward. The **square** in (4) pays for the extrapolation without any extra dyadic steps.

## 3. Zeros and failure

For a pair in (1) let s be the distance of \([0,B]\) to the poles of \(P'_m-P'_M\), truncated at one. These poles are exactly the distinct zeros and poles of \(Z_m^{M^4}/Z_M^{m^4}\) after cancellation. Let \(s_k\) be the maximum such s at k. Then
\[
                    r_k\ge s_k/2 .
\]
Indeed at any \(b\in[0,B]\) the total absolute residue within distance u is at most \(34u\) by the real-centered Jensen estimate in XI. Differentiate the subtracted Hadamard formula there. For \(q=k-1\), integration of the counting estimate gives
\[
 \frac{|Y^{(q)}(b)|}{q!}\le
 \frac1q\sum_\zeta\frac{|\operatorname{res}_\zeta Y'|}{|b-\zeta|^q}
             \le\frac{34}{q-1}s^{1-q}.
\]
Thus \(H_q(Y)\le2s^{-q}\). This proves the claim. In particular **any** first failure below or at B requires
\[
              \sum_k s_k<\infty,\qquad \sum_k r_k<\infty .                      \tag{5}
\]
An arbitrarily small constant in a lower bound \(s_k\ge c/(k\log k)\) would exclude failure. No uniform positive lower distance is needed.

One can take an even smaller segment for a local obstruction. If B is the first point without any III trigger, then (5) is necessary with the definitions of both series restricted to **every** \([B-h,B]\), \(0<h<B\). Indeed on \([0,B-h/2]\) a common trigger exists by XI §5. Its iterates and the intermediate-side heat estimate of III give \(D_{2^k}\le t_k\) there for all sufficiently large k. Take \(\delta=\min(h/6,r_k/192)\) in the preceding proof. This keeps all interpolation arguments in the smaller segment. Summation gives (5) on it.

For the 4D circle foil the positive-transfer proof III is unchanged (all Fourier multipliers are nonnegative), and the established Wilson lower bound \(D_{2n}>.105\) at \(b\ge8,\ n\ge14\) precludes the conclusion on \([0,8]\). Thus (5) holds there. The moment and pressure conditions distinguish a genuine phase obstruction from a failure to choose a uniform open complex domain. They have not been verified on the SU(2) side of the comparison. Five dimensions have different volume factors and the four-axis constants here are not applied there.

## 4. Relation to existing proposals

Denbleyker, Du, Liu, Meurice and Zou, [arXiv:1005.1993](https://arxiv.org/abs/1005.1993), and [arXiv:1112.2734](https://arxiv.org/abs/1112.2734) report finite-size evidence concerning the contrasting Fisher zeros of lattice gauge theories. Meurice's [TRG roadmap](https://arxiv.org/abs/2612.06189) discusses avoiding a pinch as a route to a gap. We do not take numerical stabilization as a hypothesis proved for every volume. The argument above gives a quantitative Wilson implication even with shrinking radii or with only the real cumulant estimates. It uses positivity on **all** four axes and gives a fixed-cutoff conclusion. For a lower rate in running units one needs additional control at weak coupling, for example XII §4.

Run cumulstep.py with standard Python. It checks the rational constants, Chebyshev recurrence and oriented divided-difference fixtures, without supplying any Wilson high cumulant data.
