# The center-twist profile at the noise length

30 December 2026 · w-8b4e · Cell 2 · Paper theorem for review

Use [FlatTwist.md](FlatTwist.md). For terminal cubes of side
\(l\), compare the central periodic pin to the flat pin of
one twist. Denote the ordinary minus twisted Gaussian log
density by \(G\). Set \(x=l/\sqrt a\) and assume \(a\ge1\).
The actual \(G_{\rm true}\) is only compared to the partition
ratio in (1) of that paper. The following **Gaussian**
crossover applies to the full centered quadratic, uniformly
over the precision lists and depths there:
\[
 \boxed{\begin{split}
   G &= \mathcal G(x)+O(l^{-2}),\\
   \mathcal G(x)&=\frac{3}{8\pi^2}
          \sum_{\substack{w\in\mathbb Z^4\\
                        (w_1,w_2)\notin(2\mathbb Z)^2}}
                  \int_0^\infty t^{-3}
                       e^{-x^2 t-|w|^2/(4t)}\,dt .
 \end{split}}                                                       \tag{1}
\]
The error is absolute, without a relative estimate as
\(x\to\infty\). The strictly decreasing positive function has
\[
 \begin{split}
        \mathcal G(x)&=-9\log x+C_{\rm tw}+O(x^2)
                                                  &&(x\downarrow0),\\
        \mathcal G(x)&\sim (12/\pi^2)x^2 K_2(x)
                                                  &&(x\to\infty),
 \end{split}                                                       \tag{2}
\]
where \(K_2\) is the modified Bessel function. In particular
the transition in this Gaussian calculation is at \(l\)
of order \(\sqrt a\), not at a fixed number of terminal
lattice units as \(a\to\infty\).

## 1. Uniform comparison with a scalar symbol

Use (2)–(3) of FlatTwist, and write \(d=1/a\).
We sum \(\Psi\) on the three shifted momentum lists and
subtract its sum on three unshifted lists, with a factor
\(1/2\). The reference error is \(O(l^4 e^{-c l})\).
The following reduction has error \(O(l^{-2})\) in this
**unnormalized** difference of sums:
\[
                   \Psi(p)\ \rightsquigarrow\
                              3\log(d+s(p)).                       \tag{3}
\]
The constant \(3\log a\) cancels. Indeed write
\(\det(I+a H_0 R_0)=1+\sum_{j=1}^3 a^j e_j(p)\) in one list.
The rank and the quadratic expansion of the three eigenvalues
give
\[
             e_j(p)=\binom3j s(p)^j+O(|p|^{2j+2}) .
\]
These are uniformly analytic coefficients as sums of minors.
In particular the error after \(k\) momentum derivatives
is \(O_k(|p|^{2j+2-k})\) within a fixed small radius, also
for larger \(k\) by bounded derivatives. Divide the polynomial
by \((1+a s)^3\). On an annulus \(|p|\asymp r\ll1\), differentiating
a scaled denominator \(1/(d+s)^3\) costs at most \(C_k r^{-k}\)
in addition to \((d+r^2)^{-3}\), since \(s\asymp r^2\).
Each numerator error \(d^{3-j}O(r^{2j+2})\) is bounded
by \(C r^2(d+r^2)^3\), with the corresponding derivative
bounds. Taking the log of the ratio gives an error
\(O_k(r^{2-k})\). On the complement of the small ball
all derivatives are uniformly bounded by the real ellipticity
and the analytic coefficient bounds.

A smooth dyadic partition thus bounds the absolute Fourier
coefficients of this error at \(n\ne0\) by
\[
                  C_N\sum_{r\ {\rm dyadic}\le1}
                         r^6(1+r|n|)^{-N}\le C |n|^{-6}
\]
with \(N>6\), as in MagneticPin §2. The sums in the difference
keep only \(n\in l\mathbb Z^4\) with a common volume factor
\(l^4\), and the zero coefficient cancels. Summability of
the sixth powers proves (3).

## 2. Replacing the dispersion by a heat integral

For the scalar symbol in (3), the same argument permits
the further replacement
\[
             \log(d+s(p)) \ \rightsquigarrow\
       -\int_1^\infty e^{-dt}\sum_{j\in\mathbb Z^4}
                      e^{-t|p+2\pi j|^2}\,\frac{dt}{t}.            \tag{4}
\]
Indeed near zero \(\log(d+s)-\log(d+|p|^2)\) has the
same \(O_k(r^{2-k})\) bounds by \(s-|p|^2=O(|p|^4)\).
The difference between \(\log(d+|p|^2)\) and the central
integral on the right is uniformly smooth by the removable
singularity of
\(\log v+\int_1^\infty e^{-tv}\,dt/t\) at \(v=0\).
The other images and all terms away from zero have uniform
smooth bounds. Thus the error in the trace difference is
again \(O(l^{-2})\).

The Fourier coefficient of (4) at \(n\) is
\[
              -\frac1{16\pi^2}
                   \int_1^\infty t^{-3}e^{-dt-|n|^2/(4t)}\,dt .
\]
At \(n=lw\), summing the three phase differences in (3)
of FlatTwist gives zero if \(w_1,w_2\) are both even,
and \(-4\) otherwise. With the factor \(3/2\) of the
scalar comparison and the trace volume \(l^4\), set
\(t=l^2 u\) to obtain (1), initially with lower limit
\(l^{-2}\). Extending it to zero costs \(O(e^{-c l^2})\)
by the nonzero winding factor.

## 3. The endpoint laws

For \(t\ge1\), Poisson summation gives
\[
             \sum_{w\ \mathrm{as\ in}\ (1)}e^{-|w|^2/(4t)}
               = (4\pi t)^2\left(\tfrac34+O(e^{-c t})\right).
\]
The removed sublattice has covolume four. Subtract this
leading term for \(t\ge1\) in (1); the remaining integral
has a finite constant limit with error \(O(x^2)\).
The removed part of the integral contributes
\((9/2)\int_1^\infty t^{-1} e^{-x^2t}\,dt\), proving the
first expansion in (2). At large \(x\), a term of length
\(r=|w|\) has integral \(8 x^2 K_2(r x)/r^2\). Four
unit vectors contribute. The remaining lengths start at
\(\sqrt2\) and give exponentially smaller terms by
\(K_2(z)\sim\sqrt{\pi/(2z)}e^{-z}\) and the polynomial
shell count. This proves the second expansion. Strict
decrease follows term by term.

**Diagnostics.** `check_twist_profile.py` evaluates (1)
with direct short-time windings and subtraction of the
Poisson asymptote in the dual sum. It gives
\(C_{\rm tw}\simeq7.0407187\) and a large-\(x\) leading-term
ratio about 1.00000013 at \(x=40\). Comparisons with direct
lattice momentum sums at \(x=.12,.75,2,6\) through \(l=48\)
give bounded \(l^2\)-scaled errors. A separate centered
test uses the exact reference covariance at depth one and
a positive mixture of white and once-transferred excess
covariances in the scalar-comparison step. It checks the
effect of a nonscalar shape. These are diagnostics of the
symbol estimates. Only the proof uses their uniformity in
arbitrary depth.
