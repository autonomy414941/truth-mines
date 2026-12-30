# Integer multiplicities obstruct a bounded critical strip in a fixed spectrum

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Put \(c=11/(3\pi^2),\ \kappa=2/c,\ h_*=\pi/(2\kappa)\).
For complex coupling \(z\), the map
\[
               w=\exp(\kappa(X-z))
\]
takes \(|\Im z|<h_*\) bijectively onto \(\Re w>0\). A right cap
\(\Re z<X-C\) leaves \(|w|>e^{\kappa C}\). This note gives an
obstruction even on that **exterior** right half-plane. It is
sensitive to the arithmetic of trace multiplicities.

Let \(H\ge0\) have a simple neutral level at zero, with
\(\operatorname{Tr}e^{-tH}<\infty\) for all \(t>0\). Split the
spectrum by an involution commuting with \(H\). Define
\[
    Z(w)=\operatorname{Tr}e^{-wH},\qquad
    O(w)=\operatorname{Tr}_{\rm odd}e^{-wH},\qquad
    Q=O/Z,\qquad A(w)=Z(w)^2/Z(2w).
\]
All traces on the right are genuine sums, with **integer**
multiplicities. The quotient conventions allow removable zeros.

**Theorem.** For any fixed \(R\ge0\), write
\(U_R=\{\Re w>0,\ |w|>R\}\).

1. If \(Q\) is holomorphic and bounded on \(U_R\), it is a finite
   sum of decaying real exponentials with integer coefficients.
   In particular \(Q(0+)\) exists and is an integer. If \(Q\)
   also omits \(1/2\) there, the odd space is zero.
2. If \(A\) is holomorphic and bounded on \(U_R\), the entire
   space is the one-dimensional vacuum.
3. For the actual finite-spatial-volume SU(2) Wilson transfer at
   every fixed positive coupling, with \(H=-\log(T/\|T\|)\) on
   the invariant space, **neither** quotient can be holomorphic
   and bounded on \(U_R\). For \(Q\) this follows from the
   limiting value \(1/2\) in [WindingShift.md](WindingShift.md).
   Here \(w\) is complex time. The assertion concerns the exact
   homogeneous model in that variable. It makes no identification
   of complex time with complex Wilson coupling.

Consequently a bounded twist probability and nonvanishing of the
two traces on a critical coupling channel cannot be justified by
a nontrivial fixed-spectrum limit of this specific form. A real
matching on a nonempty interval in the limiting channel already
suffices for the obstruction, as detailed in Section 4. See also
[FixedModes.md](FixedModes.md) for a fixed local sheet application
that deals with more than one rate of approach.

## 1. Integer coefficients and imaginary translations

The arguments apply to any quotient \(f=N/D\) of two absolutely
convergent Dirichlet series on the open right half-plane, with
discrete nonnegative frequencies, integer coefficients and
denominator constant term one. Discrete here means locally finite
in every bounded frequency interval. The indicated trace series
have this property by the trace assumption. Products also do.
Expand the reciprocal in a sufficiently far right half-plane,
where the sum of absolute nonconstant terms of \(D\) is \(<1\).
This gives there
\[
                        f(w)=\sum_\lambda a_\lambda e^{-\lambda w},
                         \qquad a_\lambda\in\mathbb Z .            \tag{1}
\]
Regrouping is legitimate by absolute convergence. Each finite
range involves finitely many products since the positive
frequencies have a positive minimum, unless both series are
constant.

Suppose \(|f|\le M\) on \(U_R\) after removals. There are real
\(s_j\to+\infty\) such that the translates by \(i s_j\) of
\(N,D\) converge to \(N,D\) locally uniformly throughout the
right half-plane. For instance, select a subsequence of positive
integer times along which all countably many phases converge,
using compactness on each finite list and a diagonal argument.
Take differences of pairs far enough apart. Each phase now
converges to one. Absolute convergence on every smaller half-plane
controls all tails.

At points where \(D\ne0\), the convergence of quotients gives
\(|f|\le M\) everywhere in the half-plane. Every singularity
is therefore removable. On compact subsets the translates of
the extended quotient converge locally uniformly even through
these removals by the maximum principle on small circles avoiding
denominator zeros. If \(f\) omits a value on \(U_R\), Hurwitz
shows it omits that value throughout, unless it is constant at
that value.

For \(x>0\) and a frequency in (1), take the vertical mean
\[
     \lim_{T\to\infty}\frac{1}{2T}
       \int_{-T}^{T} f(x+i y)e^{i\lambda y}\,dy
             = a_\lambda e^{-\lambda x}.                          \tag{2}
\]
This is immediate initially at large \(x\). Integrate
\(f(w)e^{\lambda w}\) around a rectangle between the two
abscissas. The horizontal sides contribute \(O_{\lambda,x}(1)\)
at fixed abscissas before division by \(T\), proving (2).
For a finite choice of frequencies subtract the corresponding
trigonometric sum from \(f(x+iy)\) and integrate its squared
absolute value. Orthogonality in the mean gives
\[
 \sum_{\lambda\ {\rm chosen}} |a_\lambda|^2 e^{-2\lambda x}
 \le \liminf_{T\to\infty}\frac{1}{2T}\int_{-T}^T |f(x+iy)|^2dy
 \le M^2 .                                                         \tag{3}
\]
Send \(x\downarrow0\) for the finite list. There are at most
\(\lfloor M^2\rfloor\) nonzero coefficients. Thus (1) is a
finite exponential polynomial, equal to the extension by
uniqueness. This proves the first assertion about \(Q\), including
its integer value at zero since its constant term vanishes.

There is a useful dichotomy even without the assumed bound.
If the quotient has a genuine pole, arbitrarily distant positive
imaginary translates of any sufficiently small disk around it
contain a pole. Otherwise a subsequence would be holomorphic
on that disk, yet bounded uniformly on its boundary and converging
off the denominator zeros to a function with a pole. If the
quotient is holomorphic throughout the half-plane, it is bounded
on each closed vertical band to the right of zero. For if a
sequence there had divergent values, pass to limiting real parts
and a subsequence on which the translates of the two series
converge as before, now with arbitrary limiting phases. The
limiting denominator is not identically zero since its constant
term is one. A small circle around the limiting real part and
the maximum principle contradict divergence. Thus (2) and the
first inequality of (3) still hold. For an infinite integer
expansion the lower mean square then tends to infinity as
\(x\downarrow0\). This is an alternative to a pole, and explains
why a result about boundedness alone cannot locate a Fisher zero.

## 2. A leading-coefficient test on the right half-plane

For use here and in FixedModes, suppose
\[
        P(w)=a_0+\sum_{j=1}^m a_j e^{-\lambda_j w},\qquad
        0<\lambda_1<\cdots<\lambda_m,\qquad a_0 a_m\ne0 .
\]
If \(P\) has no zeros on the right half-plane, then
\[
                         |a_m|\le |a_0|.                           \tag{4}
\]
If equality holds, the infimum of \(|P(iy)|\) over \(y>Y\)
is zero for any real \(Y\).

Choose rationally independent real numbers \(b_1,\ldots,b_d\)
and integer vectors \(v_j\) with \(\lambda_j=v_j\cdot b\),
clearing denominators in a rational basis of the frequencies.
By Kronecker's density theorem the joint phase orbit
\((-y b_l\bmod 2\pi)_l\) is dense in its torus, also after
deleting any initial segment of the positive ray. By limits of
translates and Hurwitz, for every \(x>0\) and torus point
\(\theta\),
\[
               a_0+\sum_j a_j e^{-\lambda_j x+i v_j\cdot\theta}
                            \ne0 .
\]
The constant term excludes an identically zero limit.
Choose an integer vector \(k\) such that
\(0<v_1\cdot k<\cdots<v_m\cdot k\), by rational approximation
to \(b\) and clearing denominators. Then
\[
              P_x(u)=a_0+\sum_j a_j e^{-\lambda_j x} u^{v_j\cdot k}
\]
has no unit-circle zero. For large \(x\) it has no zero inside
the circle, hence the same is true at every \(x>0\) by the
argument principle. The product of root moduli is at least
one, giving \(|a_m|e^{-\lambda_m x}\le |a_0|\). Let \(x\)
decrease to zero. If equality holds in (4), the limiting
polynomial \(P_0\) has every root of modulus one, by continuity
and the product. The torus approximation gives arbitrarily
small values on the imaginary ray as claimed. They can be taken
nonzero by isolatedness.

Apply (4) to \(1-2Q\) under the omission hypothesis. Its constant
term is one and its last coefficient would have magnitude at
least two. Hence \(Q=0\) and no odd eigenvector exists.

## 3. The ordinary trace and sharpness tests

By Section 1, bounded holomorphy of \(A\) on \(U_R\) gives a
finite exponential polynomial. For \(t>0\), \(Z(2t)\le Z(t)\)
implies \(A(t)\ge Z(t)\), so the space is finite dimensional
by \(t\downarrow0\). Now \(Z\) is entire. Any nonconstant
finite exponential polynomial with positive frequencies and
nonzero constant term has a zero somewhere in the plane.
Otherwise its entire logarithm has real part bounded above
by \(C(1+|w|)\), hence is affine by Borel–Carathéodory and
Cauchy. The nonzero finite limit at \(+\infty\) forces a
constant. The identity
\(Z(w)^2=A(w)Z(2w)\) holds on the whole plane by continuation.
A zero would force another at half its location, and so on
down to zero where \(Z(0)>0\). Only the vacuum remains.

Here are tests showing the roles of the hypotheses.

* For one vacuum and one odd level at energy one,
  \(Q(w)=1/(1+e^w)\). This is bounded on every closed sector
  \(|\arg w|\le\theta<\pi/2\), by using \(|\Im w|\le\pi/2\)
  or \(\Re w\ge\pi/(2\tan\theta)\). Near
  \(i(2k+1)\pi\) it is unbounded in the open half-plane.
  This gives a sharp half-angle and, in the stated exponential
  coordinate, a sharp half-height. Its vertical mean square
  at \(x\) is \(1/(e^{2x}-1)\).
* A triple ground level permits
  \(Z=3+2v+v^2,\ O=2v+v^2,\ v=e^{-w}\). Now \(Q\) is bounded
  and omits \(1/2\) in the open half-plane. Indeed
  \(3+2v+v^2\) has both roots at modulus \(\sqrt3\), and
  \(3-2v-v^2\) vanishes only at \(1,-3\).
  This is the fractional normalization in
  [CriticalSheet.md](CriticalSheet.md). There it can coexist with
  a simple top at each finite size because the relative weights
  change with size. It is not the trace of a fixed simple-vacuum
  spectrum in the limit.
* With one level of each integer energy starting at zero and
  just energy one odd, \(Z=(1-v)^{-1}\) and \(Q=v-v^2\)
  is bounded. Its limit at \(0+\) is zero. It reaches \(1/2\)
  at \(v=(1\pm i)/2\), so the twisted trace vanishes.
  Positivity on the real axis cannot replace omission.

## 4. What this says about the Wilson critical channel

Suppose a family of functions of the coupling is holomorphic
and uniformly bounded for
\[
 B<\Re z<X_L-C,\qquad |\Im z|<h_*,\qquad X_L\longrightarrow\infty .
\]
After \(z=X_L-\log(w)/\kappa\) the domains exhaust \(U_R\),
\(R=e^{\kappa C}\), on every compact subset. A locally convergent
subsequence exists by Montel, with any fixed omitted value
preserved by Hurwitz up to the constant exception.
Take \(X_L=c\log L+\alpha c\log\log L\) with
\(\alpha=51/121\), or a one-loop location.

If the real limiting twist probability agrees on an interval
with \(O(w)/Z(w)\) from a **single** simple-vacuum spectrum and
the two complex partition functions never vanish, the limit
must vanish. Indeed identity on the interval implies identity
after multiplying by \(Z\) throughout \(U_R\). The limit cannot
be identically \(1/2\), by the large-real-\(w\) limit of the
trace ratio. Apply parts 1 and 2 as appropriate for the twist
and ordinary quotient. The same conclusion for a noninteger
\(Q(0+)\) needs only the bounded analytic probability. For the
ordinary quotient the critical width associated to a time
variable \(\exp((X_L-z)/c)\) is **twice** this height.

This argument requires an exact limiting representation with
gaps linear in \(w\) and integer multiplicities, or the fixed
finite-volume complex-time setup. The Wilson operator depends
on coupling and spatial size. Varying the physical box can
also vary its levels. No constancy of the physical operator in
this coordinate follows from positivity of the transfer at
individual real couplings. Thus this result rules out a
particular proof or failure mechanism without assuming a
continuum identification or settling the complex-coupling strip.

Run `OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_rigidity.py`
and `python3 -E -B -O -W error check_boundary.py`.
The tests use NumPy and mpmath, including integer division on
two irrationally related frequencies, a projected-polynomial
root, vertical means, the three examples and an ordinary trace
with large values arbitrarily far along the imaginary direction.
See also the kinetic checks in WindingShift.
