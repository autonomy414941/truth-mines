# The signed replica estimate XXVI. First crossing, fixed orders on a real mesh and the sharp factorial rate

We give two sufficient tests for a **fixed physical seed at every large dyadic cutoff**. They use the ordinary replica defect itself. Each order can be kept fixed while the lattice grows, and only *upward changes* count. There is an option with real partition functions on an arithmetic progression instead of derivatives. Compared with the cumulants in XXIII, the cancellation required here is on the scale of a total quantity, with no volume divisor.

For the second test the sharp factorial rate is \(6\pi/11\) in bare Wilson units. We prove sharpness among positive isotropic transfer examples by a massive lattice Gaussian field with the wrong logarithmic correction. We have **not proved** either upper test for interacting 4D SU(2).

## 1. Two tests

On the periodic Wilson lattice in four dimensions take Haar probability and exponent b times the sum of normalized real plaquette traces. Use
\[
 N=2^k,\quad D_N(b)=\log Z_b(N/2,N,N,N)-\tfrac12\log Z_b(N,N,N,N),
 \quad \alpha=\frac{11}{3\pi^2},\quad\kappa=\frac{51}{121},\quad
 b_k=\alpha[\log N+\kappa\log\log N].
\]
Throughout take \(k\ge5,\ d=.0172\). Use III, including its axis positivity hypotheses. In particular \(D_N\ge0,\ D_N(0)=0\) and \(D_{2N}\le26D_N^2\) when \(D_N\le d\).

Choose any positive \(h_k\to0\), the same for all orders, for instance \(1/k\). For even \(p\ge2\) put
\[
 T_{p,k}(b)=h_k^{1-p}\sum_{i=0}^{p-1}(-1)^i{p-1\choose i}D_N(b-i h_k).
\]
Alternatively take the derivative \(D_N^{(p-1)}\). In this case T is a difference of the two **total** action cumulants of order \(p-1\), with factor \(1/2\) on the second. Define
\[
 A_p=\lim_{V\to\infty}\limsup_{k\to\infty}
        \sup_{u\le v,\ v-u\le1}\frac{T_{p,k}(v)-T_{p,k}(u)}{p!}.                 \tag{1}
\]
Require all evaluation points in \([0,b_k-V]\). One may restrict the supremum to intervals, including the stencil on the left, on which \(D_N\le d\), taking zero for an empty test. In the mesh version require \(v-u\) an integer multiple of \(h_k\). Arbitrary real origins are used. The limit in V exists by monotonicity. The mesh supremum is bounded by the derivative version by iterated integration over \(p-1\) intervals with the same displacements for both terms.

Either of the tests
\[
 \boxed{\qquad 2A_2<.03974\qquad\text{or}\qquad
     \limsup_{p\to\infty,\ p\ {\rm even}} A_p^{1/p}<6\pi/11 \qquad}             \tag{2}
\]
implies that for some finite V, enlargable at will, eventually
\[
                   D_N(b)\le d\qquad (0\le b\le b_k-V).                         \tag{3}
\]
Even finiteness of just one \(A_p\) implies (3) on every fixed compact coupling interval in place of the moving interval. The order of the limits in (1) matters.

Set \(R(b)=e^{b/\alpha}b^{-\kappa}\). At the right endpoints of (3) take
\[
      r_*=\alpha^\kappa e^{V/\alpha},\qquad a=r_*/N .
\]
Then \(aR(b_k-V)\to1,\ b/\log(1/a)\to\alpha\), and \(N>33 R(b)/400\) eventually for large fixed V. Equation (3) and III yield the gap \(>1.32/N\) on every integer spatial cube of side at least N and in periodic thermodynamic vacuum limits. Between successive endpoints use the larger N, giving also \(\liminf_{b\to\infty}R(b)\gamma(b)\ge.66/r_*\). The reflected-double time-gap implication of XXIII–XXV applies with cutoff periods \(2^kN\) and physical gap \(1.32/r_*\). This step presupposes the stated continuum OS data. It does not give existence, rotational invariance or nontriviality of that data.

## 2. Where the test must fail

Write \(s_k\) for the first b with \(D_N(b)=d\), using infinity if absent. Then \(0<s_5\le s_6\le\cdots\) since \(26d<1\). If (3) fails for every V, \(s_k-b_k\) is unbounded below. Use successive new minima tending to minus infinity. At each such index and \(1\le j\le k-5\),
\[
 s_k-s_{k-j}\le b_k-b_{k-j},\qquad
 D_N(s_k-x)\le(26d)^{2^j}/26
            \quad (b_k-b_{k-j}\le x\le s_k).                                   \tag{4}
\]
This uses only the real fixed-b estimate. For fixed j, \(b_k-b_{k-j}\to j\delta,\ \delta=\alpha\log2\).

We give the proof on the mesh. Along these minima, any fixed interval to the left of \(s_k\), intersected with \([0,s_k]\), meets the cutoff \(b_k-V\) eventually for every fixed V. The limsup of the order p test there is therefore at most \(A_p\). In fact it suffices in the mesh proof to use the points \(s_k-i h_k\) in that interval, and an arbitrarily slowly diverging left width suffices.

Here is a nonconcentration observation. Suppose \(A_p\) finite. Write \(h=h_k\), take C strictly above \(A_p\), and denote the **undivided** backward difference by \(\nabla_h\). For \(u=m h\le1\), \(p u<s_5\), eventually
\[
        \nabla_u^p D_N(s_k)
                   \le p! C u^{p-1}.
\]
Indeed \(\nabla_u^{p-1}\) equals \(\nabla_h^{p-1}\) followed by the sum of \(m^{p-1}\) translates with nonnegative multiplicities. Take the last difference over u. Fix \(0<\tau<\min(1,s_5/p)\) with \(p! C\tau^{p-1}<d/2\). For every m with \(\tau/2\le m h\le\tau\) this gives
\[
          \sum_{i\ {\rm odd}}{p\choose i}D_N(s_k-i m h)>d/2.                     \tag{5}
\]
Extend the values at \(s_k-i h\) as step data \(f_k(x)=D_N(s_k+h\lfloor x/h\rfloor)\) on the negative half-line, setting them to zero when the argument is negative. Thus \(0\le f_k\le d\). Summing (5) over m and multiplying by h, the sets of used cells are disjoint for fixed i. It follows that
\[
         \liminf \int_{-p\tau}^{-\tau/3} f_k(x)\,dx\ge \tau d/2^{p+1}.
                                                                                \tag{6}
\]
If \(s_k\) has a finite limit, then throughout this interval \(s_k+x<s_{k-j}\) eventually for any fixed j. Thus \(f_k\to0\) uniformly there by arbitrary numbers of doublings, a contradiction. This proves the compact-interval assertion as well, since a bounded sequence of first crossings would necessarily give such minima.

Suppose now \(s_k\to\infty\). For \(p=2\), take the last interval of length \(\delta+o(1)\) before \(s_k\), rounded **up** from \(b_k-b_{k-1}\) to a mesh length. On the other end take the interval of distances from \(s_k\) between \(b_k-b_{k-3}\) rounded up and 1 rounded down. The average first differences telescope. Each change from the earlier to the later interval is bounded above by the supremum in (1) before division by 2. The value at the left end of the later interval is at most \(J^{\circ4}(d,2^{1/4})+o(1)\), iterating the function in III (3) through four successive even sizes from \(N/2\) to N with the ratios tending to \(2^{1/4}\). The earlier interval has right value bounded by (4) at \(j=3\). Thus
\[
          2A_2\ge
           \frac{d-J^{\circ4}(d,2^{1/4})}{\delta}
             -\frac{(26d)^8}{26(1-3\delta)}>.03974 .                            \tag{7}
\]
Here the iterate applies to the first argument. This proves the first test.

## 3. The analytic obstruction from only one sign of even derivatives

Assume the second test and continue along the same minima. Choose one p in (6). Fix \(0<\epsilon<\tau/12\), and convolve \(f_k\) with a nonnegative smooth kernel \(\varphi\) of integral one, increasing then decreasing on its support \([-\epsilon,\epsilon]\). Pass to a subsequence with smooth local convergence on \(x<-\epsilon\), by the uniform bounds \(d\|\varphi^{(j)}\|_1\). Its limit g is nonnegative and nonzero by (6). By (4) it satisfies on the far left
\[
              g(x)\le C_1\exp(-c_1 e^{-x/\alpha}),\qquad c_1>0.                \tag{8}
\]
Indeed at fixed x there use \(j=\lfloor(-x-\epsilon)/\delta\rfloor-1\) in (4) before taking the limit.

For **each fixed even p** with finite \(A_p\),
\[
                  g^{(p)}(x)\le p!\|\varphi\|_\infty A_p,\qquad x<-\epsilon .    \tag{9}
\]
To see this, replace the derivative of the convolution by the backward difference divided by \(h^p\), at a uniform error tending to zero by its order \(p+1\) bound. In the last difference use summation by parts, or decompose the kernel vertically into indicators of intervals. On a kernel interval the integral of the last difference divided by h is the difference of two averages over length h of \(\nabla_h^{p-1}f_k/h^{p-1}\). Pair corresponding points, using the same fractional position in the averaging intervals. Their cell endpoints are ordered and differ by at most \(2\epsilon+h<1\), so the result is bounded above by \(p!\) times the test on the grid. Integrating over the kernel heights proves (9). There is no assumption of analyticity of the limiting temperature profile.

Choose \(r_1>\pi\alpha/2\) with \(g^{(2j)}\le C (2j)!r_1^{-2j}\) for all j. This follows from (9) including finitely many exceptional orders by the direct convolution bounds. At a point x on this half-line use
\[
             H(u)=\frac{C}{1-(u/r_1)^2}-g(x+u).
\]
Every even derivative of H is nonnegative on any symmetric interval \([-r,r]\) within the domain, \(0<r<r_1\). By Taylor's formula at zero with even derivative remainder, every \(H^{(2j)}(0)r^{2j}/(2j)!\) is bounded by \((H(r)+H(-r))/2\). Hence
\[
          |g^{(2j)}(x)|\le C_r(2j)!r^{-2j}
\]
uniformly where this interval is allowed. Taylor with even remainder now identifies g locally with its power series. For uniform bounds on the odd coefficients on the far left, bound \(g^{(2j+1)}(x)\) by the secant over length 1 of \(g^{(2j)}\) and half the absolute bound on \(g^{(2j+2)}\) there. Consequently g extends as a bounded analytic function on a left half-strip of any half-width \(r'<r_1\), by choosing \(r'<r<r_1\) and going sufficiently far left. It cannot vanish identically there by real analyticity along the whole interval.

Take \(\pi\alpha/2<r'<r_1\). Map that half-strip onto the right half of the unit disk by \(w=\exp(\pi(z-z_0)/(2r'))\), with right edge at \(z_0\). Write F for the transported function scaled to modulus at most one. By (8), on \([s,2s]\) for all sufficiently small positive s we have \(\log|F|\le-c_2 s^{-\nu}\) with \(\nu=2r'/(\pi\alpha)>1\). Slit the half-disk there. The harmonic function
\[
             U_s(w)=\int_1^2\log\left|\frac{w+st}{w-st}\right|dt-16s\Re w
\]
is at most 4 on the slit by integration of the log singularity. It vanishes on the imaginary axis and is nonpositive on the semicircle for \(s\le1/4\), since the integrand is at most \(2st\Re w/|w-st|^2\). The maximum principle gives \(\log|F(w)|\le-(c_2/4)s^{-\nu}U_s(w)\). For every fixed real \(0<w<1/4\), eventually \(U_s(w)\ge3s/w-16sw\). Sending s to zero forces \(F(w)=0\) on this interval. This contradiction proves (3).

## 4. The sharpness example

Consider instead the ordinary real Gaussian nearest-neighbor scalar with lattice mass \(m(b)=e^{-b/\alpha}\). It has positive spectra on all axes by the Mehler kernel or the positive power expansion of the coupling across a time step. Although \(D_N(0)\) need not be zero, it is below d at every sufficiently large starting side. In the proof above one can start at any such dyadic side, since only that strict inequality was needed. With \(\xi\) the three spatial frequencies and \(\widehat \xi^2=4\sum_i\sin^2(\xi_i/2)\),
\[
 D_N(b)=\sum_\xi \operatorname{arctanh}\exp[-N\operatorname{arsinh}
                            (\sqrt{m(b)^2+\widehat\xi^2}/2)] .                    \tag{10}
\]
This follows by taking the product of the one-dimensional determinant
\(\prod_{n=0}^{t-1}2(\cosh E-\cos(2\pi n/t))=4\sinh^2(tE/2)\) at the two times. At \(b=b_k-V\), \(Nm(b)=e^{V/\alpha}(\log N)^{-\kappa}\to0\), so even the zero spatial mode diverges. By the theorem the limsup in (2) is at least \(6\pi/11\).

It is also **at most** \(6\pi/11\). Fix \(r<\pi\alpha/2\). On \(|z-b|\le r,\ b\ge0\) the phase of m stays strictly inside the right half-plane with a fixed angular margin. The real part of \(\sqrt{m(z)^2+\widehat\xi^2}\) is at least \(c_r(m(b)+|\widehat\xi|)\). Indeed it increases from \(\Re m(z)\) as \(\widehat\xi^2\) increases, and for \(|\widehat\xi|\ge2|m(z)|\) use the real part of the radicand. On this branch \(\Re\operatorname{arsinh} u\ge\operatorname{arsinh}(\Re u)\) by taking real parts of sinh. Arguments stay bounded. Thus at nonzero frequencies (10) is bounded holomorphically in sum by exponential summation over the centered integer modes, using \(N|\widehat\xi|\ge4|n|\) for \(\xi=2\pi n/N\). The zero mode obeys the same uniform bound if \(Nm(b)\ge1\). When \(Nm(b)<1\) add the constant \(\tfrac12\log(Nm(b))\) on this disk. This leaves the zero-mode term uniformly bounded by \(\operatorname{arctanh} e^{-w}=\tfrac12\log\coth(w/2)\), since \(w=N\operatorname{arsinh}(m(z)/2)\) has real part at least \(c_rNm(b)\) and modulus at most \(C_rNm(b)\). This constant does not change any positive-order derivative. Cauchy's bound gives \(A_p\le 2 C'_r r^{1-p}/p\), also on the mesh. Let \(r\uparrow\pi\alpha/2\). This proves equality. In particular the two-loop power cannot be read off just from equality of the factorial rate at the border.

## 5. Verification and controls

The 4D Wilson U(1) result at eight forces **every \(A_p\) infinite** by §2. The same compact-coupling implication holds in dimension five with the common constants \(d=1/16384,\ C=8192\) from XXIII in place of .0172 and 26. Its use there to infer divergence would require an independent trigger failure on all large sides. We make no such claim for interacting 5D SU(2).

On the actual small boxes \(D_4\ge\log(1+w)\) by monotonicity of \(\log Z(t)-\tfrac12\log Z(2t)\) in time at spatial side four, where \(1+w=Z(3)/\sqrt{Z(6)}\). This monotonicity follows by differentiating the log power sum, which is convex. The electric-column bounds in reflected identifications §5 and four vacant bonds therefore already exclude \(D_4\le.01981\) for U(1) from 1.04, 5D SU(2) from 2.03, and 4D SU(2) from 2.48. This last comparison underscores the need for moving volumes.

Run recordside.py and recordgauss.py with python-flint. The first checks (7), the difference identity for finite orders, the conversions from the stated prior small-box bounds and the free spin-wave comparisons of XXIII. The second independently takes odd derivatives in the **four-dimensional** determinant at \(N=8\). It uses \(D_N=\tfrac14\sum_n(-1)^{n_0+1}\log(m^2+\widehat\xi_n^2)\) over all four frequencies. Set \(r_c=\pi\alpha/2,\ b_c=-\alpha\log(2-\sqrt2)/2\). The \(p\)th roots of the single increases divided by \(p!\) between \(b_c\pm r_c\tan(\pi/(2(p-1)))\) are 1.3166585, 1.3386583, 1.4907757, 1.5716615, 1.6294412, 1.6649700 at \(p=12,24,48,96,192,384\). These are finite-volume checks of the normalization. Sharpness in (1)–(2) is proved by the preceding analytic argument.
