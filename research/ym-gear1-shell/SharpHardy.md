# The square-root test LXXXVI. Sharp lattice Hardy inequality for four corners, with a local remainder

We obtain the sharp exterior constant of LV on the **fixed** four-dimensional lattice for the action average, without a small-amplitude limit. There is a local remainder at the sharp constant. No stationarity hypothesis is required for the Hardy inequality. The application in §2 uses stationarity.

## 1. The inequality

Use \(L=8-\mathrm{Adj}_4,\ G=L^{-1}\) on \(\mathbb Z^4\), with the positive Green kernel vanishing at infinity. E is the nearest-neighbor energy with each edge counted once. For a unit coordinate square A (four sites) put \(K=G1_A/4\). For all real or complex tests in the homogeneous Dirichlet completion,
\[
     \boxed{\quad 4\pi^2\sum_x K_x |f_x|^2
                    +\tfrac12\sum_{x\in A}|f_x|^2\le E(f).\quad}              \tag{1}
\]
The coefficient \(4\pi^2\) is optimal even if the second term is dropped. We do not optimize the coefficient of the second term. The four sites matter. This proof gives no point-source version.

Let \(H_x=\tfrac12\sum_{p\sim x}s_p\) with arbitrary nonnegative summable plaquette weights. Work on either vertices or four-cube centers. With \(N^2=\sum H=2\sum s_p\), average (1) with weights \(2s_p\) on the four sites touching p. This yields
\[
                 \boxed{ \quad 4\pi^2 G H+2H\le N^2 L\quad }                 \tag{2}
\]
in form sense. Here \(G H\) on the left is a multiplication potential. The inequality is strict for nonzero H and nonzero f by the strict supersolution below. Taking absolute values proves the covariant version for isometric transports.

## 2. A fixed-scale necessary condition from the quaternionic harmonic section

Consider a nonflat stationary SU(2) Wilson field on the full lattice with \(S=\sum s_p\le12\pi^2/11\), where \(s_p=1-\Re P_p\) uses half trace. Take the harmonic section \(\psi\to1\) in the exterior gauge of LIV §3. In that notation \(h^2=\frac12\sum_{a=\pm1,\ldots,\pm4}|\partial_a\psi|^2\) and
\[
 B=\sum H|\psi|^2,\quad 1-|\psi|^2=2G h^2,\quad
                   E(h)\le D=2B-Y,\qquad Y\ge0 .
\]
The energy bound follows by applying the reverse triangle inequality to the whole oriented array with common transport. The section has finite gradient energy, so \(h\in\ell^2\) is admissible. Apply (2) to h. By symmetry of G,
\[
 \boxed{\quad
  x_*=\frac{B}{N^2}>
     \frac{1+Y/(2\pi^2)+\sum H h^2/(\pi^2 N^2)}{1+N^2/\pi^2}
      \ge\frac{11}{35}.\quad}                                               \tag{3}
\]
In particular the first hypothesis in LV (7) is automatic, with room. One still needs the control of the real-part and angular errors in that test. This is not a proof that all such fields are flat.

## 3. Two positive functions

Work relative to the center of A, in coordinates \(x\in(\mathbb Z+1/2)^2\times\mathbb Z^2\). Write
\[
 r=|x|,\quad t=r^{-2},\quad u_i=t x_i^2,\quad p=u_1+u_2,\quad q=\sum_i u_i^2.
\]
Use two functions F and w. For \(r\ge16\) set
\[
 \begin{split}
 F(x)&=.02538\,t[1+(2q+p-3/2)t-30t^2],\\
 w(x)&=\sqrt t(1-a-2t),\qquad a=.42\,t^{1/8}.
 \end{split}                                                                 \tag{4}
\]
For \(r<16\) use the two integer columns in hg16half.xz divided by \(10^{16}\). These are a discrete Dirichlet construction rounded with strict slack. Only the displayed inequalities below need checking. The ordering is part of the certificate. In doubled coordinates take representatives \(0<x_1'\le x_2'\) odd, \(0\le x_3'\le x_4'\) even, sorted by squared length, breaking ties lexicographically by \((x_2',x_1',x_4',x_3')\). Reflect and permute within the two pairs.

The integer check on 6,439 representatives and their 1,250 exterior neighbors up to symmetry gives positivity and
\[
       L F> 1_A/4,\qquad Lw>(39.47842 F+1_A/2)w.                            \tag{5}
\]
Use the true eight moves with multiplicity. F values in the exterior are rational. For w, enclose \(10^{16}\sqrt t\) and \(10^{16}t^{1/8}\) between an integer and its successor by exact square roots of integers and verify the powers. The tests use lower values at the site and upper values at the neighbors for L, upper values in the product on the right. In particular we check at the exterior neighbors using **their** interior neighbors.

We prove below that at all remaining sites \(L F>0,\ Lw>4\pi^2 K w\). Then \(F\ge K\) everywhere by the maximum principle since both vanish at infinity. Use this comparison first, after establishing \(L F>0\) in §4. Together with (5) we have the strict supersolution for (1). Indeed testing on a finitely supported f gives
\[
 E(f)-\sum (Lw/w)|f|^2
   =\sum_{\{x,y\}}w_x w_y |f_x/w_x-f_y/w_y|^2 .
\]
The result extends by density and Fatou, retaining the extra pointwise positive term. Evaluation is continuous by finiteness of \(G(0)\).

## 4. The exterior kernel calculation

At any point under consideration all neighbors use (4). For \(0\le u\le1\) write
\[
 A_j=(1+t+2\sqrt{tu})^{-j}+(1+t-2\sqrt{tu})^{-j},\qquad
 c_j=2j[2(j+1)u-1],\quad R_j=(A_j-2-c_jt)/t^2 .
\]
In a direction i use \(u=u_i,\ \chi=1_{i\le2},\ z=p-\chi\). With
\[
       b_4=2(q-2u+1),\qquad b_3=4(u-1)+z,\qquad b_2=1/2+\chi ,
\]
the contribution to \(-L F/(.02538t)\) is
\[
      A_1-2 + t\sum_{j=2}^4 b_j(A_j-2)-30t^2(A_3-2).
\]
To see this, write h for the squared radius ratio for a step. The affected summand u in the numerator of p changes by \(h-1\) if \(\chi=1\), and the numerator of q becomes \(q+2u(h-1)+(h-1)^2\), before dividing by \(h^2\). Expanding in powers of \(1/h\) gives these coefficients.

Upon summing over axes, \(\sum c_1=0\), and
\[
 \sum_i (32u_i^2-24u_i+2)=32q-16=-\sum_i\sum_{j=2}^4 b_j c_j .
\]
On \(0\le t\le1/225\), test
\[
  tR_3>-1/4,\qquad
   \frac{R_1-(32u^2-24u+2)}t+\sum_{j=2}^4 b_jR_j<155.                         \tag{6}
\]
At zero these ratios use the continuous extension. This suffices since \(\sum c_3=24\) and \(4\cdot155<30(24-1)\). For (6), take endpoints of \(u^2\le q\le u^2+(1-u)^2\) and z between zero and \((1-2\chi)(1-u)\), using affinity. For integer j use denominator \(((1+t)^2-4tu)^j\), taking only the even binomial terms in the numerator. Clear to power four, cancel the indicated powers of t, subdivide u into eight equal intervals and check the tensor Bernstein coefficients are all strictly positive in the desired sign. These are exact finite polynomials.

## 5. The Hardy weight

Let \(S_j=\sum_i (A_j(t,u_i)-2)\). The bounds used here are
\[
 S_{1/2}\le -t+5t^2,\qquad
 S_{5/8}\ge-15t/16-4t^2,\qquad S_{3/2}\ge3t-20t^2 .
\]
Indeed the paired series
\[
       A_j=2\sum_{n\ge0}\frac{(j)_{2n}}{(2n)!}(4tu)^n(1+t)^{-j-2n}
\]
uses rising factorials. By convexity in u take one 1 and three zeros for the upper bound and four quarters for each lower bound. At \(n=0,1,2\) use the Taylor polynomials in t of the last factor through degrees \(2,2,0\) for the upper and \(3,1,1\) for the lower. The remainders have the correct signs on this interval. For the upper add \(2(4tu)^3/(1-4/225)\), valid since \(j=1/2\). The remaining one-dimensional Bernstein checks are included. Thus
\[
 \frac{Lw}{\sqrt t}= -S_{1/2}+aS_{5/8}+2t S_{3/2}
       \ge t(1-a-2t)+t[a/16+(3-4a-40t)t].
\]
Here \(a\le.21\) and \(3-4a-40t>1.9\). Since \(0<w\le\sqrt t\), this gives
\[
                      Lw/w\ge t[1+a/16+1.9t].
\]
Through \(r=20000<12^4\), use \(a/16\ge.42/(12\cdot16)\) and
\[
        4\pi^2 K\le 39.47842\cdot.02538\,t(1+1.5 t)
                         < t[1+a/16+1.9t] .
\]
Beyond this radius the small excess of .02538 over \(1/(4\pi^2)\) has to be removed. A rough quantitative asymptotic is enough.

## 6. A far-field calculation with explicit error

For \(v\in\mathbb Z^4,\ \rho=|v|\ge19999\) we use
\[
      |G(v)-1/(4\pi^2\rho^2)|\le 19601/\rho^4 .                              \tag{7}
\]
Here are details of a heat proof to specify even the tail constant. Compare the heat kernels at time b of L and the continuum Laplacian, with exponents \(4b\sum\sin^2(\theta_i/2)\) and \(b|\theta|^2\). The second heat kernel integrates over all b to \(1/(4\pi^2\rho^2)\). For \(b\ge1\) scale \(y=\sqrt b\,\theta,\ z=|y|\). In the frequency box of the first kernel let D be the first exponent minus the second. Every convex combination P of the exponents is at least \(.4 z^2\). In a single coordinate the bounds on the derivatives of \(bD\) of orders zero through six are
\[
        z^4/12,\quad z^3/3,\quad z^2,\quad 2z,\quad 2,\quad 2,\quad 2 .
\]
The first derivative of P is bounded by \(2z\) and orders 2 through 6 by 2. These follow by differentiating the cosines and using Taylor remainders. Define \(B_0=1\) and
\[
 B_{j+1}=\sum_{k=0}^j\binom jk B_{j-k}\,2 z^{1_{k=0}} .
\]
Then \(B_j e^{-.4z^2}\) bounds the absolute j-th derivative of \(e^{-P}\). In the heat difference use \(-D\int_0^1 e^{-P}d\lambda\) with P the interpolated exponent, applying the product rule. Outside the box only the Gaussian occurs and \(b\le z^2/9\). For \(m=0,6\) the resulting integral upper bounds after multiplying by b are below .16 and 58000 respectively, with measure \(dy/(2\pi)^4\). The small calculation in heatbound uses
\[
       \int z^{2j}e^{-.4z^2}\frac{dy}{(2\pi)^4}
          =\frac{(j+1)!(5/2)^{j+2}}{16\pi^2},
\]
replacing \(16\pi^2\) by 144 and odd powers by the mean of their two neighbors.

For order six integrate by parts separately on the original two domains first. The periodic boundary terms cancel because v is integral. Use a coordinate with \(|v_i|\ge\rho/2\). Including the Jacobian gives an absolute heat difference bounded by
\[
          \min\{.16 b^{-3},\,64\cdot58000/\rho^6\}.
\]
Split at \(b=\rho^2/285\) to obtain the contribution below \(19600/\rho^4\). For \(0<b<1\) the lattice kernel is bounded by the probability of at least \(\rho\) steps of a Poisson variable of mean 8. Its sixth moment is below \(19999^2\). The continuum kernel is bounded by \((4\pi b)^{-2}e^{-\rho^2/(4b)}<\rho^{-4}\), by the exponential series. Thus the absolute difference of the two nonnegative kernels is at most \(\rho^{-4}\) there, proving (7).

For \(r\ge20000\), averaging (7) at the corners and using \(\rho\ge r-1\) gives
\[
   4\pi^2 r^2 K\le 1+3/r+40\cdot19601\,(r/(r-1))^4/r^2 <1+a/16 .
\]
The last comparison is checked at 20000 with the same lower bound for a used in §5 and then follows by monotonicity after multiplying the excess by \(r^{1/4}\). This proves (1) across the full lattice.

Finally (7) gives \(K\sim1/(4\pi^2 r^2)\). Use \(f=1/r\) outside a fixed core up to radius R, cut off linearly in \(r/R\) on the next annulus up to \(2R\). Its energy is \(2\pi^2\log R+O(1)\) and \(\sum K f^2=\frac12\log R+O(1)\). For both sums the leading radius power before counting sites is \(r^{-4}\), with summable errors \(O(r^{-5})\) by the gradient estimate on each unit cell and Taylor expansion of first differences. The outer cut contributes a bounded amount. This proves sharpness.

## 7. Certificate

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `SharpHardy.md` run

    python3 -E -B -O -W error greenhardy.py

The only data file is hg16half.xz. This check is independent of the semidefinite-program certificates. Only §2 of this paper uses the preceding Yang–Mills results.
