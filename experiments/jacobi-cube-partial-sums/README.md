# Real zeros of the partial sums of Jacobi's cube identity

Jacobi's identity expands the cube of Euler's product as
\[
 F(q)=(q;q)_\infty^3=\prod_{m\ge1}(1-q^m)^3=\sum_{k\ge0}(-1)^k(2k+1)q^{T_k},\qquad T_k=\frac{k(k+1)}2,\qquad |q|<1 .
\]
The problem list of the AIM workshop on stability, hyperbolicity and zero localization of functions, held in December 2011, contains the following conjecture of A. Vishnyakova about its partial sums in the variable \(z=q^{1/2}\). [AimPL: Stability and hyperbolicity, Conjecture 8.1](http://aimpl.org/hyperbolicpoly/8/)

> Let \(p_n(z)=\sum_{k=0}^n(-1)^k(2k+1)z^{k(k+1)}\), where \(n=2,3,4,\ldots\) Each \(p_n\) has no real zeros for even \(n\), and exactly two real zeros for odd \(n\).

The workshop report records that a working group consisting of Vishnyakova, Pemantle, Katkova, Edwards, Craven and Csordas proved the even case during the workshop, partly on the basis of Jacobi's identity. It adds: "When \(n\) is odd, the conjecture appears to be still open." [Brändén, Csordas, Holtz and Tyaglov, workshop report, p. 3](https://web.archive.org/web/2022/https://aimath.org/pastworkshops/hyperbolicpolyrep.pdf#page=3)

Write \(f_n(q)=\sum_{k=0}^n(-1)^k(2k+1)q^{T_k}\), so that \(p_n(z)=f_n(z^2)\).

**Theorem.** Let \(n\ge1\).

1. If \(n\) is even, \(p_n\) has no real zeros.
2. If \(n\) is odd, then \(f_n'<0\) on \((0,1)\), so \(f_n\) decreases strictly on \([0,1]\) from \(1\) to \(-(n+1)\), and \(f_n\) has no zero on \([1,\infty)\). Hence \(f_n\) has a unique positive zero \(q_n\), it lies in \((0,1)\) and is simple, and \(p_n\) has exactly two real zeros \(\pm\zeta_n\), both simple, where \(\zeta_n=\sqrt{q_n}\).
3. For odd \(n\), \(q_n^n\le(2n-1)/(2n+1)\), and \(1/3=q_1<q_3<q_5<\cdots\) with \(q_n\to1\).

The odd case, still open according to the 2011 report, is the new part. We found no later proof of it (see the [prior-art search](prior-work.md) and the [verification record](audit.md)). Section 2 gives a self-contained proof that uses only Jacobi's identity. Section 3 gives a second proof of the zero count from the nonnegativity of the normalized truncations of Jacobi's identity. Guo and Zeng conjectured this nonnegativity, Mao proved it, and He, Ji and Zang gave a combinatorial proof.

## 1. Reduction and the half-line \(q\ge1\)

As \(f_n(0)=1\), the real zeros of \(p_n\) are the numbers \(\pm\sqrt q\) for the positive zeros \(q\) of \(f_n\). Moreover \(p_n'(z)=2zf_n'(z^2)\) with \(z\ne0\) at such a zero. So a simple positive zero of \(f_n\) gives two simple real zeros of \(p_n\).

For \(k\ge1\) and \(q\ge1\) we have \(q^{T_k}\ge q^{T_{k-1}}>0\), hence
\[
 D_k(q)=(2k+1)q^{T_k}-(2k-1)q^{T_{k-1}}\ge 2q^{T_{k-1}}>0 .
\]
For even \(n\), \(f_n=1+D_2+D_4+\cdots+D_n\ge1\). For odd \(n\), \(-f_n=D_1+D_3+\cdots+D_n>0\). So \(f_n\) has no zero on \([1,\infty)\), and \(f_n(1)=(-1)^n(n+1)\).

## 2. An elementary proof on \(0<q<1\)

Fix \(q\in(0,1)\) and put, for \(k\ge0\),
\[
 a_k=(2k+1)q^{T_k},\qquad c_k=T_k\,a_k,\qquad
 r_k=\frac{a_{k+1}}{a_k}=\frac{2k+3}{2k+1}\,q^{k+1},\qquad
 \rho_k=\frac{c_{k+1}}{c_k}=\frac{k+2}{k}\cdot\frac{2k+3}{2k+1}\,q^{k+1}\quad(k\ge1).
\]
Each ratio is a product of positive factors that decrease strictly in \(k\), so \(r_k\) and \(\rho_k\) decrease strictly in \(k\). Also \(a_k\to0\) and \(c_k\to0\).

**Alternating sums.** (i) If \(x_0>x_1>\cdots>0\) is finite or tends to \(0\), then \(\sum_i(-1)^ix_i>0\): group the terms as \((x_0-x_1)+(x_2-x_3)+\cdots\). (ii) If \(0<x_0<x_1<\cdots<x_m\), then \((-1)^m\sum_{i=0}^m(-1)^ix_i>0\): group the terms as \((x_m-x_{m-1})+(x_{m-2}-x_{m-3})+\cdots\).

**A dichotomy.** For \(n\ge1\), either \(r_{n-1}>1\), and then \(a_0<a_1<\cdots<a_n\), or \(r_{n-1}\le1\), and then \(a_n>a_{n+1}>\cdots\to0\). Likewise, for \(n\ge2\), either \(\rho_{n-1}>1\) and \(c_1<\cdots<c_n\), or \(\rho_{n-1}\le1\) and \(c_n>c_{n+1}>\cdots\to0\).

**Jacobi's identity.** On \((0,1)\) every factor of \(F\) is positive, and \(0\le-\log(1-q^m)\le q^m/(1-q)\) is summable in \(m\). So \(\log F\) is finite and \(F>0\). Logarithmic differentiation gives \(F'(q)=-3F(q)\sum_{m\ge1}mq^{m-1}/(1-q^m)<0\). Termwise differentiation of the series gives \(qF'(q)=\sum_{k\ge1}(-1)^kc_k\), and \(qf_n'(q)=\sum_{k=1}^n(-1)^kc_k\).

*Even \(n\).* If \(r_{n-1}>1\), then \(f_n=\sum_{k=0}^n(-1)^ka_k>0\) by (ii) with \(m=n\). Otherwise
\[
 f_n=F-\sum_{k>n}(-1)^ka_k=F+\sum_{i\ge0}(-1)^ia_{n+1+i}>F>0
\]
by (i). With Section 1, \(f_n\) has no positive zero.

*Odd \(n\).* For \(n=1\), \(f_1=1-3q\). For \(n\ge3\), if \(\rho_{n-1}>1\), then \(qf_n'=-\sum_{i=0}^{n-1}(-1)^ic_{i+1}<0\) by (ii) with \(m=n-1\). Otherwise
\[
 qf_n'=qF'-\sum_{k>n}(-1)^kc_k=qF'-\sum_{i\ge0}(-1)^ic_{n+1+i}<qF'<0
\]
by (i). The polynomial \(f_n'\) is therefore negative on \((0,1)\), and by continuity \(f_n'\le0\) at the end points. So \(f_n\) decreases strictly on \([0,1]\) from \(f_n(0)=1\) to \(f_n(1)=-(n+1)\). It has exactly one zero \(q_n\) there, and \(f_n'(q_n)<0\). With Section 1 this proves parts 1 and 2 of the theorem. \(\square\)

**Location of \(q_n\).** Let \(n\) be odd. If \(r_{n-1}(q)>1\), then (ii) with \(m=n\) gives \(f_n(q)<0\). Hence \(r_{n-1}(q_n)\le1\), which is \(q_n^n\le(2n-1)/(2n+1)\). Then \(r_{n+1}(q_n)<r_{n-1}(q_n)\le1\), and
\[
 f_{n+2}(q_n)=f_n(q_n)+a_{n+1}(q_n)-a_{n+2}(q_n)=a_{n+1}(q_n)\bigl(1-r_{n+1}(q_n)\bigr)>0 .
\]
Since \(f_{n+2}\) is decreasing on \([0,1]\), \(q_n<q_{n+2}\). Finally \(f_n(q)\to F(q)>0\) for each fixed \(q\in(0,1)\), so every such \(q\) lies below \(q_n\) for all large odd \(n\). Thus \(q_n\to1\), and \(q_1=1/3\). This proves part 3. \(\square\)

## 3. A second proof through normalized truncations

Let \(t(m)\) be the number of 3-colored partitions of \(m\), so that \(\sum_{m\ge0}t(m)q^m=F(q)^{-1}\), and set \(t(m)=0\) for \(m<0\). For \(|q|<1\),
\[
 \frac{(-1)^nf_n(q)}{F(q)}=(-1)^n+B_n(q),\qquad
 B_n(q)=\sum_{m\ge1}b_n(m)q^m,\qquad
 b_n(m)=(-1)^n\sum_{j=0}^n(-1)^j(2j+1)\,t(m-T_j).
\]
Jacobi's identity gives \(f_n=F-\sum_{k>n}(-1)^k(2k+1)q^{T_k}\), so \(b_n(m)=0\) for \(1\le m<T_{n+1}\) and \(b_n(T_{n+1})=2n+3\). Guo and Zeng conjectured that \(b_n(m)\ge0\) for all \(n,m\ge1\). [Guo and Zeng, Conjecture 6.4](https://arxiv.org/pdf/1205.4340#page=9) Mao proved it by \(q\)-series manipulations [Mao (2015)](https://doi.org/10.1016/j.jcta.2014.10.004). He, Ji and Zang gave a combinatorial proof, and note that their Corollary 1.2 with \(a=-n-1\) and \(b=n\) is this inequality [He, Ji and Zang (2016)](https://doi.org/10.1016/j.ejc.2015.05.014).

Hence \(B_n'(q)\ge(2n+3)T_{n+1}q^{T_{n+1}-1}>0\) on \((0,1)\), and \(B_n(0)=0\). For even \(n\), \(f_n=F\,(1+B_n)>0\) on \([0,1)\). For odd \(n\), \(f_n=F\,(1-B_n)\), where \(1-B_n\) decreases strictly from \(1\). As \(f_n(0)=1\) and \(f_n(1)<0\), \(f_n\) has exactly one zero in \((0,1)\). At this zero the factor \(1-B_n\) vanishes, so \(f_n'=-FB_n'<0\) there. This gives parts 1 and 2 again, except for the monotonicity of \(f_n\) on all of \([0,1]\).

## Remarks

- The argument of Section 3 applies to other truncated theta series. It needs a product that is positive on \((0,1)\) and a sign such that the quotient of the signed truncation by the product has nonnegative coefficients in all positive degrees. Examples are Euler's pentagonal series, by Andrews and Merca, and the Jacobi triple product series with parameters \(R,S\), by Mao and by Yee [Yee (2015)](https://doi.org/10.1016/j.jcta.2014.10.005). On \((0,1)\) such a partial sum has no zero for one parity of the truncation and at most one zero for the other. Yee's theorem concerns the triple product series and does not include the cube identity used here.
- The coefficient inequality of Section 3 also follows from a 2026 theorem of Ding and Sun. Their equation (1.4) defines the normalized Jacobi triple product tails
  \[
   J_k(z,q)=\frac{\sum_{j\ge k}(-1)^{j-k}q^{T_j}(z^{-j}+z^{-j+1}+\cdots+z^{j})}{(zq;q)_\infty(q/z;q)_\infty},
  \]
  and their Theorem 1.2 states that \(J_k\) has nonnegative coefficients for \(k\ge1\). At \(z=1\) the denominator of \(J_{n+1}\) is \((q;q)_\infty^2\), and \(B_n=J_{n+1}(1,q)/(q;q)_\infty\) is a product of two series with nonnegative coefficients. [arXiv:2606.27507](https://arxiv.org/abs/2606.27507)
- Direct double-precision evaluation can give wrong signs for this family. Near \(q=1\) the factor \(F\) is tiny (about \(2\times10^{-18}\) at \(q=0.9\)), and \(f_n\) becomes tiny on part of \((0,1)\) as \(n\) grows. Summing the terms of \(f_n\) in order in double precision on the grid \(q=i/20000\) produced sign changes that do not exist, first at \(n=23\) and then for every \(n\) from \(25\) to \(40\), the largest tested. The cause is cancellation in the alternating sum. The checks in this directory use integer arithmetic only.

## Verification

`verify.py` uses integer arithmetic only. It checks Jacobi's identity to degree 1500 and the coefficient facts of Section 3 for \(n\le40\) to degree 1500. For \(n\le30\) it counts the zeros of \(f_n\) in \((0,1)\) and \((1,\infty)\) by Descartes' rule of signs with bisection and certifies them simple. For odd \(n\le29\) it certifies \(f_n'<0\) on \([0,1]\), and for odd \(n\le27\) it brackets \(q_n\) to check \(q_n<q_{n+2}\) and the bound on \(q_n^n\). It also runs eleven control checks on altered inputs and known polynomials. The [verification record](audit.md) describes an independent verifier, larger runs, deliberate mutations, external reviews and the [prior-art search](prior-work.md).

## References

- AimPL: Stability and hyperbolicity, Section 8, Conjecture 8.1. [Problem list](http://aimpl.org/hyperbolicpoly/8/)
- P. Brändén, G. Csordas, O. Holtz and M. Tyaglov, *Stability, hyperbolicity, and zero localization of functions*, AIM workshop summary, December 2011, p. 3. [Archived copy](https://web.archive.org/web/2022/https://aimath.org/pastworkshops/hyperbolicpolyrep.pdf)
- C. G. J. Jacobi (1829), *Fundamenta nova theoriae functionum ellipticarum*. See also G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter XIX.
- V. J. W. Guo and J. Zeng (2013), *Two truncated identities of Gauss*, J. Combin. Theory Ser. A 120, 700–707, Conjecture 6.4. [Journal article](https://doi.org/10.1016/j.jcta.2012.12.004) · [arXiv:1205.4340](https://arxiv.org/abs/1205.4340)
- R. Mao (2015), *Proofs of two conjectures on truncated series*, J. Combin. Theory Ser. A 130, 15–25. [Journal article](https://doi.org/10.1016/j.jcta.2014.10.004)
- T. Y. He, K. Q. Ji and W. J. T. Zang (2016), *Bilateral truncated Jacobi's identity*, European J. Combin. 51, 255–267, Theorem 1.1 and Corollary 1.2. [Journal article](https://doi.org/10.1016/j.ejc.2015.05.014)
- A. J. Yee (2015), *A truncated Jacobi triple product theorem*, J. Combin. Theory Ser. A 130, 1–14. [Journal article](https://doi.org/10.1016/j.jcta.2014.10.005)
- X. Ding and L. H. Sun (2026), *A combinatorial proof for the positivity of the normalized Jacobi triple product tails*, Theorem 1.2. [arXiv:2606.27507](https://arxiv.org/abs/2606.27507)
- G. E. Andrews and M. Merca (2012), *The truncated pentagonal number theorem*, J. Combin. Theory Ser. A 119, 1639–1643. [Journal article](https://doi.org/10.1016/j.jcta.2012.05.001)
