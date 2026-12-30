# A shrinking stability interval for the Abelian pinned history

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper theorem for review

This is a **classical** obstruction for the full centered
81-shift observations of homogeneous Wilson links. Use
[TerminalNoise.md](TerminalNoise.md) and the operators
\(W,Y,L,D\) of [MagneticLog.md](MagneticLog.md). At depths
\(K\) take arbitrary lists \(0<\lambda_j\le\Lambda\), with
fixed \(\Lambda<\infty\), and put
\[
          a=\sum_{j<K}4^{j+1-K}(\lambda_j^{-1}-\Lambda^{-1}).
\]
Use terminal 12-flux \(F\) in quaternion radians on compatible
periodic tori. The background is the exact stationary history
at flux \(4^{j-K}F\) on each grid. The terminal field stays
fixed in the test of stability.

**Theorem.** As \(a\to\infty\), for every fixed \(\delta>0\)
one has the following statements for sufficiently large \(a\).

* At \(2a|F|\le1-\delta\) the Hessian of the pinned history
  is positive definite modulo internal gauge transformations.
* At \(2a|F|\ge1+\delta\) and sufficiently small \(|F|\)
  it has a negative mode on all sufficiently large compatible
  tori. Here the upper bound on \(|F|\) may depend on
  \(\delta,\Lambda\). It suffices in particular to take
  \(F\to0\) through quantized fluxes in this range, and the
  sides sufficiently large for each flux.

In the second case the history is not even a local minimum.
For instance a schedule with \(a\asymp B\) has a quadratic
stability interval of order \(1/B\) in **terminal** flux.
This concerns the actual classical quadratic form, with
the normalization as in the coefficient calculation.
It gives no instability of the Wilson probability measure
itself and says nothing direct about the presence of a
center twist. The first part asserts local stability only,
not global minimality through the indicated interval.

## 1. Reduction to a magnetic spectral edge

All the extra covariance increments are nonnegative. By
TerminalNoise (4)–(7) and the common small-flux interval
of the reference, the negative and zero indices in question
are those of \(I+aW\). Indeed the terminal matrix of the
modified noise map \(B_1\) is \(B_1 B_1^*=aR>0\), so polar
decomposition identifies (4) there with \(I+aW\) plus
an identity on the kernel of \(B_1\). The nonzero negative
spectrum of \(W\) equals that of \(L=W+YY^*\), including
multiplicity, because \(W Y=0\). The condition for instability
is thus an eigenvalue of \(L\) below \(-1/a\). We have
uniformly as \(|F|\to0\)
\[
            \inf\operatorname{spec} L
                       \ge -2|F|-C|F|^{3/2},                      \tag{1}
\]
and for \(F\ne0\) on sufficiently large compatible tori,
\[
            \inf\operatorname{spec} L
                       \le -2|F|+C|F|^{3/2}.                      \tag{2}
\]
These prove the theorem. A real symmetric form has the
same lowest eigenvalue upon complexification. In particular
a charged trial vector suffices.

We give the estimates since discarding the spin term,
replacing the flux by a momentum, or using only a
nonuniform \(O_F(1)\) error would change this test.

## 2. A uniform low-energy estimate

Fix charge \(q\in\{0,2,-2\}\), let \(t=q F\), and write
\({\rm Op}(A)=\sum_x A_x T_x\) for a magnetic symbol.
Use
\[
       D_\nu=T_{\hat\nu}-I,\qquad
       S=\sum_\nu D_\nu^*D_\nu={\rm Op}(s),\qquad
       \Sigma=-2 i q J .
\]
The \(D_\nu\) here are differences, unrelated to the
scalar operator \(D\) of MagneticLog. We work on one
charge at a time, with the vector part understood. Use
(4) of MagneticLog, in particular the uniform expansion
\[
           L={\rm Op}(L_0)+F\,{\rm Op}(L_1)+O(F^2)                \tag{3}
\]
in operator norm. All estimates in this section apply also
to periodizations since the shifts remain unitary with
the same multiplication rule.

For symbols with bounded sums of coefficient norms times
\(1+|x|\), magnetic multiplication differs from the ordinary
symbol product by \(O(|F|)\) in operator norm, by the
phase rule. We may use this for the two symbols
\[
                  B=sL_0^{-1},\qquad A=(L_0/s)^{1/2}
\]
defined by continuity at \(p=0\). Both are \(I+O(|p|^2)\)
there, with derivative bounds \(O_i(|p|^{2-i})\) for the
remainders. This follows by ellipticity and differentiating
the quotient and the bounded positive matrix functions
on the real torus. To check absolute summability with one
moment, localize the remainder on smooth dyadic annuli
of radius \(r\) near zero. Each coefficient is bounded
by \(C_N r^6(1+r|x|)^{-N}\), by scaling and integration
by parts. The sum with one moment is \(O(r)\) for \(N>5\),
summable over the annuli. Contributions away from the
origin are smooth with uniform bounds.

Consequently
\[
 \begin{split}
      L&={\rm Op}(A)^* S\,{\rm Op}(A)+O(|F|),\\
      S I&={\rm Op}(B)L+O(|F|).
 \end{split}                                                       \tag{4}
\]
Here the products on the right are magnetic operator products
and the errors are operator norm errors. This use of the
first moment avoids division by a massless magnetic operator.
Every normalized eigenvector \(u\) of negative eigenvalue
therefore satisfies \(\|S u\|\le C|F|\). In particular
\(\sum_\nu\|D_\nu u\|^2\le C|F|\).

For any normalized \(u\) with \(\|S u\|\le C|F|\),
\[
          \langle u,L u\rangle
                =\langle u,(S I+F\Sigma)u\rangle+O(|F|^{3/2}).   \tag{5}
\]
First, a smooth symbol uniformly exponentially decreasing
in position, with value zero at \(p=0\), has norm on \(u\)
at most \(C\sqrt{|F|}\). Write it as a sum of coefficients
against \(T_x-I\). The latter on \(u\) costs at most
\(C|x|\sqrt{|F|}+C|F||x|^2\) by telescoping along coordinate
paths and comparing the magnetic phases. This controls the
error from \(L_1-\Sigma\).

Next \(L_0-sI\) vanishes to fourth order. Write its symbol
as a finite sum
\[
                   \bar h_j\bar h_i\, Z_{ijkl}\, h_k h_l
\]
with uniformly exponentially decreasing coefficients of
the \(Z\)'s. One may divide a symbol vanishing at zero by
the list of \(h_i\)'s by successively setting coordinates
to zero and taking the telescoping differences divided
by \(h_i\). Each analytic quotient is bounded on a smaller
strip, and each round loses at most one order of vanishing.
Use \(\bar h_j=-e^{-ip_j}h_j\) on the real torus to obtain
the displayed choice of factors. Replacing this ordinary
product by the magnetic operators in the displayed order
has error \(F\,{\rm Op}(Z')+O(F^2)\) with \(Z'(0)=0\).
Expand the phase of a product to first order. Only two
factors receive a momentum derivative at that order,
so at least two vanishing factors remain. Second-order
remainders use absolute coefficient moments. The error
thus costs \(O(|F|^{3/2})\) on the given vector.

The principal products are estimated by two second differences,
one on either side. Indeed
\[
 \sum_{i,j}\|D_i D_j u\|^2
     =\|S u\|^2+\sum_j\langle D_j u,[S,D_j]u\rangle
                                          \le C |F|^{3/2}
\]
since the commutators have operator norm \(O(|F|)\).
This proves (5). There is no assertion that a general
magnetic fourth-order symbol commutes with \(S\).

## 3. Orbital energy and the spin splitting

Let \(P_i=(T_{\hat i}-T_{-\hat i})/(2i)\), with imaginary
unit in the denominator. The scalar inequality
\(|\sin p|^2\le 2-2\cos p\) on one unitary gives
\(\|P_i u\|\le\|D_i u\|\). The exact commutator is
\[
        [P_1,P_2]=-\tfrac i2\sin(t/2)
               \sum_{\sigma,\tau=\pm1} T_{\sigma\hat 1+\tau\hat 2}.
\]
On a negative eigenvector as above, the expectation of
each of these four shifts differs from one by
\(O(\sqrt{|F|})\). The commutator bound therefore gives
\[
              \langle u,S u\rangle
                   \ge |\langle u,[P_1,P_2]u\rangle|
                            \ge |t|-O(|F|^{3/2}).
\]
The least eigenvalue of \(F\Sigma\) is \(-2|t|\).
By (5) this proves (1) on the two charged components
and also on the neutral one, where \(t=0\).

For (2) take \(|q|=2\), a unit spin eigenvector at
\(-2|t|\), and a normalized scalar function with profile
\[
             g_t(x)=\exp(-|t|(x_1^2+x_2^2)/4)
\]
in the first two directions. Use the symmetric gauge
near its center. Take the function constant in the other
two directions, as those periods are untwisted and their
background links are one. We need
\[
              \|Sg_t\|\le C|t|\|g_t\|,\qquad
              \frac{\langle g_t,Sg_t\rangle}{\|g_t\|^2}
                                   = |t|+O(|t|^{3/2}).           \tag{6}
\]
On the infinite plane divide each forward and backward
shift by \(g_t(x)\). For directions 1 and 2 their sums are
\[
  2 e^{-|t|/4}\cosh((|t|x_1+i t x_2)/2),\qquad
  2 e^{-|t|/4}\cosh((|t|x_2-i t x_1)/2).
\]
The two quadratic terms cancel exactly, because the
arguments agree up to multiplication by a signed imaginary
unit. Thus \(S g_t=|t|g_t+O(|t|^2\|g_t\|)\) in norm.
Indeed the fourth-order errors are bounded pointwise by
\(C |t|^4 |x|^4 e^{C|t||x|} g_t(x)\), of the stated norm
by the Gaussian sums, comparing with unit squares or
summing rings of width \(1/\sqrt{|t|}\). Truncation to
a box of radius \(1/|t|\) has exponentially small relative
cost, including its image under \(S\), and fits on all
sufficiently large tori for each flux. Translate the local
gauge into such a box off the seams. This proves (6)
without a claim on magnetic translations of a constant
trial state. Applying (5) to this trial vector proves (2).

## 4. Consequence for the pin prescription

In the unstable range, at any fixed list and sufficiently
large compatible periods there is a direction strictly
decreasing the constrained action from the stationary
history, by the negative second derivative. Hence the
fixed-volume inner large-\(B\) limit in the definition
of \(A_K(F)\) in MagneticLog, with the tree subtraction
there, is \(-\infty\) for those fixed fluxes and periods.
Indeed the action per site at the stationary history
is exactly \(m^4(1-\cos(F/m^2))\); at zero flux the
minimum action is zero. Compactness and the Laplace
principle apply. The normalized Bessel factors after
the penalty is extracted are bounded above and below
by powers of \(1+B\) at fixed volume, using the positive
ratios and \(0\le |M|\le1\), also for small \(|M|\).
The decrease need not be uniform in volume for this
order of limits. At each finite depth there is still a
possibly much smaller neighborhood of zero on which
the coefficient used in MagneticLog is defined.

**Checks.** Use `check_pin_modes.py`, `check_magnetic_scale.py` and
`check_flux_noise.py`. They test the magnetic product,
commutator and second-difference formulas, the localized
trial state and a constant-state failure, the edge in a
lattice oscillator through size 512, the failure when spin
is omitted, and the full finite charged test in TerminalNoise.
The oscillator isolates the leading symbols. The error
bound (5) for the other terms is analytic.
