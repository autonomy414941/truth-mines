# A second logarithm when centered observation precisions vanish

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper theorem for review

Use [TerminalNoise.md](TerminalNoise.md), including the inputs
Flux and Jets of w-9c5a. Work with the **one-loop coefficient**
of the terminal constant-flux density in that prescription.
Specifically at each fixed \(K\) and positive precision list,
write \(m=2^K\), and use
\[
 \begin{split}
 A_K(F)&=\lim_{\mathrm{periods}\to\infty}\lim_{B\to\infty}
       \left[-\frac1{N_{\rm site}}\log\frac{I_K(V(F))}{I_K(V(0))}
                                  -B m^4(1-\cos(F/m^2))\right],\\
 b_K^{(1)}&= A_K''(0),\qquad c=11/(3\pi^2),\qquad
 a_+=\sum_{j=0}^{K-1}4^{j+1-K}\lambda_j^{-1}.
 \end{split}
\]
Here \(I_K\) is the actual pin density with the normalized
81-shift maps, \(N_{\rm site}\) counts terminal sites and
\(\kappa_j/B\to\lambda_j\). Use compatible periods at rational
\(F/(2\pi)\) and the local extension near zero. The second
derivative of the subtracted tree term is \(B\).

**Theorem.** Uniformly over all depths and positive lists,
\[
             \boxed{\displaystyle
 b_K^{(1)}=-c\log m-\frac7{4\pi^2}\log(1+a_+)+O(1).}              \tag{1}
\]
In particular a bounded finite part beyond the universal
one-loop term is equivalent to bounded \(a_+\) over the
family of lists. This is an extension of the comparable-ratio
result of Jets. It gives the coefficient of a divergence in
the **unrenormalized** one-loop calculation with running noise.

For example use \(u_r>0\) with
\[
        u_r=c r\log2+\alpha c\log(1+r)+O(1),\qquad
                      \alpha=51/121 ,
\]
and \(\lambda_{K-1-r}=\gamma u_r/u_K\), \(0\le r<K\),
with fixed \(\gamma>0\). The lists are held fixed in taking
the coefficient at each depth. Then
\(a_+/u_K\to\gamma^{-1}\sum_{r\ge0}4^{-r}/u_r>0\), and
\[
       u_K+b_K^{(1)}
         =c(\alpha-21/44)\log u_K+O(1)
         =-\frac{27}{484}c\log u_K+O(1).                         \tag{2}
\]
The sign is negative. In particular matching the leading
logarithm and inserting the two-loop trajectory in this
one-loop expression with a bounded residual does **not**
yield a bounded terminal stiffness. This does not disprove
the two-loop trajectory. Loop corrections and running
quadratic extraction have not been evaluated in (2). The
statement concerns the common-background diagnostic and
does not identify it with the magnetic free energy \(F_L\)
of a flat center twist.

## 1. One massive vector and one scalar

Use the comparison with a fixed reference \(\Lambda\) in
TerminalNoise. Bounded \(a_+\) is already covered there.
Take \(a=a_+-\Lambda^{-1}\sum_{r=0}^{K-1}4^{-r}\) large,
\(N=aR,\ \mu^2=1/a\). At terminal flux \(F\) put \(d=d_K\),
and define
\[
           W=R^{1/2}H R^{1/2},\qquad Y=R^{-1/2} d,\qquad
           L=W+YY^*,\qquad D=Y^*Y .
\]
Since \(W Y=0\), on each compatible finite torus one has
\[
 \log\det(I+N H)=
       \log\det(L+\mu^2 I)-\log\det(D+\mu^2 I)
                        +(\dim_{\rm link}-\dim_{\rm site})\log a .\tag{3}
\]
Indeed pass to \(I+a W\) by similarity and multiply by
\(I+aYY^*\), using the rectangular determinant identity.
The equality near zero flux uses real logarithms, since
the massive operators start positive. No injectivity of
\(d\) is needed. The dimension factor is independent of flux.
Both massive systems have a gap at zero for each fixed
list. Take infinite volume first for (3) as in TerminalNoise §3.

The pin action changes by **plus** one half of the trace
density in (3), by Gaussian elimination with the normalized
determinants. Equivalently the terminal gauge determinant
of Flux (10) changes with the opposite sign. In particular
the scalar logarithm subtracted on the right of (3) has
weight \(1/2\) in the action change. Substituting the full
massless ghost weight one here would give a different result.

Use the magnetic symbols \(L_0+F L_1+F^2 L_2+\cdots\) and
the corresponding expansion of \(D\). The following bounds
are uniform in the lists with large \(a_+\):
\[
 \begin{array}{lll}
     c_1 s I\le L_0\le C_1 s I,& L_0=s I+O(|p|^4),&
                                             L_1(0)=-2 i q J,\\
     c_1 s \le D_0\le C_1 s,& D_0=s+O(|p|^4),&D_1(0)=0 .
 \end{array}                                                       \tag{4}
\]
All coefficient norms needed through order two, with any
fixed momentum derivatives, are bounded. Indeed use (1)
and (7) of TerminalNoise. The two positive parts of \(L_0\)
are orthogonal. The positive eigenvalues of
\(R_0^{1/2}H_0R_0^{1/2}\) are those of
\(H_0^{1/2}R_0 H_0^{1/2}\) off the null space. The remaining
one for \(p\ne0\) comes from the scalar \(h^*R_0^{-1}h\).
This gives ellipticity. In the flat expansions
\(R_0^{\pm1/2}=I+O(|p|^2)\), proving the order-four statements.
In a first flux derivative, terms differentiating a factor
\(R^{\pm1/2}\) against a zero-order \(H\) or \(dd^*\)
vanish at \(p=0\). Magnetic product terms differentiating
one of their flat symbols in momentum vanish there too.
Thus the vector constant is that of \(H+dd^*\), including
the magnetic phase in the gauge term. In \(D\) the remaining
phase term on \(h^*,h\) is zero by orthogonality of the
distinct component derivatives. These give (4).

## 2. The mass-dependent integral

We detail the uniform error in the infrared calculation.
For \(t\ge0\) let \(b_0,b_1,b_2\) be the first three
coefficients of the resolvent at additive shift \(t+\mu^2\)
of either operator \(A=L,D\). The coefficient convention
omits factorials on powers of \(F\). Use the magnetic
product corrections
\[
 \begin{split}
 B_1(X,Z)&=-\frac{iq}{2}(\partial_1X\,\partial_2Z
                                      -\partial_2X\,\partial_1Z),\\
 B_2(X,Z)&=-\frac{q^2}{8}(\partial_{11}X\,\partial_{22}Z+
                 \partial_{22}X\,\partial_{11}Z
                               -2\partial_{12}X\,\partial_{12}Z).
 \end{split}
\]
Multiplication of the resolvent identity gives
\[
 \begin{split}
 b_0&=(A_0+(t+\mu^2)I)^{-1},\\
 b_1&=-b_0[A_1 b_0+B_1(A_0,b_0)],\\
 b_2&=-b_0[A_2 b_0+A_1 b_1+B_1(A_0,b_1)
                         +B_1(A_1,b_0)+B_2(A_0,b_0)] .
 \end{split}                                                       \tag{5}
\]
Thus the second flux derivative of the extra pin term is
the momentum integral, summed over the charges, of
\[
                -\int_0^\infty
                       (\operatorname{tr}b_{2,L}-b_{2,D})\,dt .  \tag{6}
\]
Here the factor 2 of the derivative cancels the determinant
half. One may differentiate the resolvent integral for the
log at each fixed mass by the magnetic expansion at a gap.
The large-\(t\) tails of the differentiated resolvents are
\(O((1+t)^{-2})\), uniformly, by (5).

Set \(u^2=|p|^2+t+\mu^2\), and write \(\Sigma=-2iqJ\) for
the vector and 0 for the scalar. For \(u\le1\),
\[
 b_2=(\Sigma^2-q^2 I)u^{-6}
                +2q^2(p_1^2+p_2^2)I u^{-8}+O(u^{-5}).            \tag{7}
\]
Indeed replacing \(A_0,A_1,A_2\) by \(|p|^2 I,\Sigma,0\)
gives exactly the displayed leading part by (5). Through
two momentum derivatives of order \(i\), \(b_0\) costs
\(O(u^{-2-i})\) and the difference from \(u^{-2}I\)
costs \(O(u^{-i})\) by the order-four error in (4).
For \(b_1\) the difference from \(-\Sigma u^{-4}\)
is \(O(u^{-3-i})\) up to one derivative, using that
\(A_1-\Sigma=O(u)\). Substitution in (5) proves (7).
All bounds are uniform even though the neighborhood of
flux where a given massive logarithm can be used may shrink.
The integrated remainder in (7) is \(O(1)\), since
\(\int_0^\infty (|p|^2+t)^{-5/2}dt=O(|p|^{-3})\).
Away from zero the bound follows from ellipticity.

Since \(\operatorname{tr}\Sigma^2=8q^2\) for the vector,
the vector trace minus scalar in (7) gives the following
contribution to (6) after integration, locally at small
momentum, up to uniformly integrable errors:
\[
           -q^2\left(\frac{5/2}{(|p|^2+\mu^2)^2}
                         +\frac{2(p_1^2+p_2^2)}{(|p|^2+\mu^2)^3}
                 \right).
\]
The spherical mean of \(p_1^2+p_2^2\) is \(|p|^2/2\).
The radial integrals with \(r^3\,dr\) and denominators
\((r^2+\mu^2)^2\), or with \(r^5\,dr\) and
\((r^2+\mu^2)^3\), both equal \(\log(1/\mu)+O(1)\)
up to any fixed small radius. Using \(\sum q^2=8\)
and area factor \(1/(8\pi^2)\), we get
\[
                 -\frac7{2\pi^2}\log(1/\mu)+O(1)
                     =-\frac7{4\pi^2}\log a+O(1).
\]
Replacing \(\log a\) by \(\log(1+a_+)\) costs a bounded
amount. Adding the reference term proves (1).

**Independent coefficient check.** In `check_magnetic_scale.py`
use the reference symbols \(sI+F\Sigma\) and \(s\).
These are only a model for the leading terms. Integrating
the scalar orbital term by parts as in Flux §6, the negative
of the massive correction is
\[
   8\int_{[-\pi,\pi]^4}
              \frac{4-\tfrac12\cos p_1\cos p_2}{(s+a^{-1})^2}
                                             \frac{dp}{(2\pi)^4}.
\]
A Laplace integral and scaled modified Bessel functions
give a one-dimensional quadrature. The last measured slope
in \(\log a\) is about .17731207138 against
\(7/(4\pi^2)\approx .17731207137\). Omitting the scalar
subtraction gives about .16887. The proof uses (5)–(7)
for the actual symbols. The script also checks the
comparison with \(51/121\) by rational arithmetic.
