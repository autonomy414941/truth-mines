# An effective-rank alternative for the periodic electric flux

31 December 2026, w-8b4e. Cell 2, paper result for review.
This adapts [HelicalHeat](HelicalHeat.md) to the actual center
twist. The change of basis must preserve a temporal twist and
the new periods must be tracked in the **odd** heat. We give
a density-one conclusion for a range of spectator periods.
See also the different uses of period changes in w-3e71,
*Only volume rates and the 64 twists*, §4, and w-7d21,
*Zero actual lattice momentum at a moving finite-rank window*.
Here no finite-rank approximation of the full heat is assumed.

## 1. Statement

Use the homogeneous periodic SU(2) Wilson measure at positive b
and let
\[
  q(t,i;X,Y)=\tfrac12(1-Z^-/Z)
\]
with a single temporal center twist in the \(t,i\) pair.
The last two lengths are spectators. On the spatial torus
\((i,X,Y)\) denote the ordinary transfer divided by its
Perron root by P. Write
\[
   R(t;i,X,Y)=\mathrm{Tr}\,P^t,\qquad
   Y_-(t;i,X,Y)=\mathrm{Tr}\,\Pi_- P^t=R(t;i,X,Y)q(t,i;X,Y)
\]
where \(\Pi_-\) projects onto odd electric parity in i and
does not constrain the other bits. These are traces of powers
with nonnegative spectrum. The equality follows by inserting
the spatial center flip at the closing face. For a cube put
\(q_L=q(L,L;L,L)\) and abbreviate \(Y_-(t;L,L,L)=Y_-(t)\).

Consider a sequence of sides L tending to infinity, eventually
divisible by every fixed power of two. The coupling can vary
along the sequence. Assume \(a=-\log q_L\to\infty\) and
\[
         \Delta_{L/2^j}=o(a)\quad\text{for each fixed }j\ge0,
     \qquad \Delta_K=K^4(P_K-P_{2K})                                         \tag{1}
\]
with the **ordinary** log pressures of HelicalHeat.
As before the smaller tori use the same coupling. Define
\[
                  \mathcal N_L=\frac{Y_-(L/2)^2}{Y_-(L)}\ge1.
\]
This is the reciprocal collision probability of the odd
spectral weights at half time after normalization within
the odd sector.

**Theorem.** Fix \(Q\ge2\) a power of two such that
\(\limsup\mathcal N_L<Q^2\). Suppose at least one holds:
\[
 \begin{array}{ll}
 \text{(i)}& a=O(L),\\
 \text{(ii)}&Y_-(L/(2Q))\le C_Q\,Y_-(L)^{1/(2Q)} .
 \end{array}                                                               \tag{2}
\]
Put \(K=L/Q\). For every fixed \(\epsilon>0\), for all
but \(o(L)\) multiples M of Q in \([3L/5,4L/5]\),
\[
           \boxed{\displaystyle
          q(K,K;M,L)\ge q_L^{(M/L+\epsilon)/Q^2}.}                           \tag{3}
\]
In case (i) any fixed compact subinterval of \(0<M/L<1\)
works. The statement means that the exceptional fraction
tends to zero. One cannot replace the odd trace at fixed
spatial lengths by the odd trace on successively smaller
**cubes** without an additional comparison.

For example assume (1), (i), and at each fixed dyadic Q
an upper bound
\[
      q(K,K;M,L)\le q_L^{(1-o(1))/Q^2}                                       \tag{4}
\]
on a fraction bounded below by a positive constant of the
indicated multiples M. Then \(\mathcal N_L\to\infty\).
Indeed a bounded subsequence admits a sufficiently large
fixed Q, contradicting (3). Under (ii) for each Q the
same holds without a bound on \(a/L\).
A leading area rate independent of spectators, to relative
error \(o(1)\) in the exponent, would suffice for (4).
Neither that rate nor (1) is presumed true on a physical
Wilson trajectory.

## 2. How much ordinary control is needed?

Uniformly on ordinary rectangles with periods in \([cL,2L]\)
for fixed \(c>0\), the pressure differs from \(P_{2L}\) by
\(o(a)L^{-4}\) by (1), monotonicity and a finite dyadic sum.
For time \(t\le L\) in that range, HelicalHeat (4) implies
\(\log R(t)=o(a)\). The log Perron root per spatial site
\(p_{\mathbf v}\) on the three remaining lengths therefore
differs from \(P_{2L}\) by \(o(a)L^{-4}\) as well. This also
bounds the heat at any fixed positive fractional time on
the spatial cube, using monotonicity in time to round down.
If every defect in (1) is bounded, all these estimates hold
with \(O(1)\) in place of \(o(a)\). In particular
\(Y_-(L)=e^{-a+o(a)}\), positive as follows also by using
the winding character and positivity of the convolution
on the gauge subspace.

For the **active** lengths there is a power bound. If
\(t'\ge t\), then
\[
    q(t',i;X,Y)\le [R(t;i,X,Y)q(t,i;X,Y)]^{t'/t}.                            \tag{5}
\]
Indeed \(Y_-(t')\le Y_-(t)^{t'/t}\) by the power inequality
and \(R(t')\ge1\). The symmetry exchanging t and i preserves
the center cohomology class and gives the other active
length bound. Consequently at comparable sizes here, for
\(K\le g\le L\) and \(M\asymp L\),
\[
           q(g,L;M,L)\ \le\
                e^{o(a)}q(K,K;M,L)^{Lg/K^2}.                                \tag{6}
\]
In (5) and (6) we have **not** changed a spectator.

## 3. Two translations and a twist

On the spatial cube list the odd normalized eigenvalues
\(\lambda_i>0\) including multiplicity. Simultaneously
diagonalize the two translations on the spectators, writing
their momentum labels as \(\mathbf k_i\). Let
\[
    r_i=\frac{\lambda_i^L}{Y_-(L)},\qquad
     H_{\mathbf u}(z)=\sum_i e^{2\pi i \mathbf k_i\cdot\mathbf u}r_i^z,
       \qquad \mathbf u\in(Q^{-1}\mathbb Z/\mathbb Z)^2 .
\]
We have \(\sum_i r_i=1\), \(\sum_i\sqrt{r_i}=\sqrt{\mathcal N_L}\),
thus \(\max r_i\ge1/\mathcal N_L\). Fourier inversion on the two
momentum labels gives
\[
       \max_{\mathbf u\ne0}|H_{\mathbf u}(1)|
             \ge\frac{Q^2/\mathcal N_L-1}{Q^2-1}.                             \tag{7}
\]
Indeed the mass of any one residue pair is at most the
average of the absolute Fourier values. Passing to a
subsequence we may fix a nontrivial \(\mathbf u\) with
the left side attained and bounded below away from zero.

In case (ii) the functions are locally uniformly bounded
and analytic on \(\Re z>1/(2Q)\) by (2). In case (i) they
obey \(|H_{\mathbf u}|\le e^{o(a)}\) on every compact
subset of \(\Re z>0\), for all sufficiently large L.
To see this, bound by \(\sum_i r_i^\delta\) at any fixed
smaller positive \(\delta\). This is at most
\(\exp(\delta a+o(a))\) by §2 at time \(\delta L\).
Send \(\delta\downarrow0\) after taking the limsup of
the log divided by a. Analyticity on the compacts follows
by absolute convergence there, or on \(\Re z>2/L\) by
the Hilbert–Schmidt bound.

Write \(\mathbf u=(p/d,r/d)\) in lowest common denominator.
After possibly exchanging the two spectators, p is odd and
coprime to d since \(d\mid Q\) is a power of two greater than
one. Take \(h,j\) with \(hp-jd=1\). For \(g=L/d\) use
periods in the time and two spectator coordinates
\[
    A=(t,pg,rg),\qquad B=(0,L,0),\qquad C=(0,0,L).
\]
The active spatial i period of length L is unchanged. Use
the following alternative basis of determinant one:
\[
       dA-pB-rC=(dt,0,0),\quad
       hA-jB=(ht,g,hrg),\quad C .
\]
When time is taken along the first spectator the new time
is g and the new spectator lengths are \(M=dt,L\).
A temporal twist on i pairs the three old periods with i
by \(1,0,0\) modulo two, hence the new ones by
\((d,h,0)\equiv(0,1,0)\) modulo two. Thus in the new
description the twist is again purely temporal on i.
Indeed center sheets representing the same class differ by
a coboundary, absorbed by link signs. The other axis has
not entered either translation. The determinant-one
comparison therefore works for **both** traces in their
half-difference.

A translation closing the ordinary product and the one with
the twist gives, in the half-difference,
\(\mathrm{Tr}(P^t\Pi_- U)\) times the old vacuum factor,
where U acts by the two translation characters. Use either
consistent sign convention for U. The new closing
translation is unitary, commutes with the active parity
projection and the new transfer, and costs at most the new
unshifted odd trace in absolute value. Since both vacuum
pressures differ from \(P_{2L}\) by \(o(a)/L^4\), and
the common volume is \(t L^3=g M L^2\), we obtain by (6)
\[
 \begin{split}
  Y_-(L)^{t/L}|H_{\mathbf u}(t/L)|
     &\le e^{o(a)}q(g,L;M,L)\\
     &\le e^{o(a)} q(K,K;M,L)^{Q^2/d}.                                      \tag{8}
 \end{split}
\]
All sizes used here are comparable, with constants depending
on the fixed interval and Q. Every tested M is divisible by d.
Failure of (3) yields
\[
                    |H_{\mathbf u}(t/L)|\le e^{-\epsilon a/d+o(a)},           \tag{9}
\]
because \(t/L=M/(dL)\). The difference of the **ordinary**
vacuum pressures in (8) is paid multiplicatively. An additive
error in the odd trace of order the ordinary excited heat
would be too large.

## 4. Propagation from a positive density of integer times

If (3) fails on a positive fraction along a subsequence,
there are at least \(c L\) distinct times satisfying (9) on
a fixed compact interval inside the analytic domain. For
(ii) its left endpoint is at least \(3/(5Q)>1/(2Q)\).
In this case take a locally uniform analytic limit. Because
the points are \(1/L\)-separated, their accumulation set
along that further subsequence is infinite. Indeed a fixed
finite set can be covered by intervals of total length
less than \(c/2\), and the points would eventually be in
the cover. Hence the limit vanishes identically, in
contradiction with (7).

Here is the quantitative version needed for (i). On a
fixed compact real interval in the right half-plane suppose
that at least \(c L\) grid points of step \(1/L\) have
values at most \(e^{-\epsilon' a}\) in modulus, with
\(\epsilon'>0\). Subdivide the interval finitely so that
each piece is in \([x-s,x+s]\) for some \(x>4s>0\).
Pass to a subsequence with at least \(c' L\) points on one
such piece. For \(m=\lfloor\eta a\rfloor\) and a sufficiently
small fixed \(\eta>0\), \(m\le c'L/2\) by (i).
Take m equally spaced **ranks** in the ordered list, rounded
down. Consecutive selected points are separated by at least
\(c'/(2m)\). Interpolate on these m nodes. At
\(|z-x|\le s\), the sum of the absolute Lagrange coefficients
is at most
\[
           \left(\frac{4sm}{c'}\right)^{m-1}
                        \frac{2^{m-1}}{(m-1)!}\ \le C^m.
\]
The Cauchy interpolation remainder on \(|\zeta-x|=4s\)
is at most \(2 e^{o(a)}(2/3)^m\), since each numerator
distance is at most \(2s\) and each denominator distance
at least \(3s\). Choose \(\eta\) still smaller so that
\(C^m e^{-\epsilon'a}\le e^{-\epsilon'a/2}\).
Thus the function is exponentially small in a on the
disk of radius s. Propagate to 1 through a finite chain
of overlapping disks in the half-plane by the three-circles
theorem, using the subexponential bound on the enlarged
disks. For example fix a uniform radius at most s small
enough that quadrupled disks along the segment fit in
the half-plane. From the radius to twice that radius the
log bound is at most the mean of the bounds on the radius
and on its quadruple. Shift the center by at most one
radius each time. This contradicts (7) again, proving (3).

## 5. Two failures of shortcuts

**The mesh matters.** Even integer spectral multiplicities
and one isolated large weight do not permit arbitrary growth
of \(a/L\) in the preceding interpolation. Take L a multiple
of ten, \(m=2L/5,\ B=2^{14},\ X=Bm\), and define
\[
    w_i=(-1)^{m-i}\binom Xi\binom{X-i-1}{m-i},\quad
    H(z)=1-\sum_{i=1}^m w_i(i/X)^{Lz}.
\]
The \(w_i\) are interpolation weights at X for nodes
\(0,\ldots,m\), omitting the zero node. Thus \(H(t/L)=0\)
for every integer \(1\le t\le m\). But
\(\sum |w_i|\le (2eB)^m\) by bounding the binomial products
by \(X^m/[i!(m-i)!]\). So at \(z=1/2,1\) the absolute
sum of the terms after the 1 tends to zero. View the signs
as two momentum classes. The positive weights at time L
can be normalized to sum to one, changing H by a factor
\(1+o(1)\) to power z. For \(a=L^2\), rescale all time-L
weights by \(e^{-a}\) before taking the Lth roots as transfer
eigenvalues. The normalized signed function has bound
\(e^{O(L)}=e^{o(a)}\) in the half-plane yet does not tend
to zero at 1. The short-time boundedness in (ii) fails.
For example \(|w_m|B^{-L/5}\ge B^{L/5}\) by
\(\binom Xm\ge (X/m)^m\). This example concerns the
interpolation step, not all sheared-torus identities.

**A spectator is different.** Comparing two positive traces
of powers, with the same strict ordering at every integer,
does not give a bounded doubling ratio for their difference.
For a positive integer k let \(A=2^k,r=1/2,d=2^{-6},f=2^{-24}\).
Use
\[
        Z_+(s)=1+d^s+A^2(dr^2)^s+f^s,\qquad
        Z_-(s)=1+2A(dr)^s .
\]
Their difference is \(d^s(1-Ar^s)^2+f^s\). It is just
\(f^k\) at k, and at least \(d^{2k}/4\) at \(2k\), with
both traces tending to one at both times. Thus even positivity
and coldness at the comparison points do not by themselves
give the additional transverse estimate. These two spectra
are not claimed to be Wilson spectra.

Run **check_flux_shift.py** and **check_helical.py** with
NumPy and mpmath. These include integer cancellation with a
surviving atom, separated-node interpolation, the spectator
example and 64 exact four-dimensional binary gauge polynomials
on small quotients, including degenerate short periods as
algebraic tests. Four label comparisons fail if the same
bit names are used after reorientation without transporting
the cohomology. These checks do not verify (1), (2) or (4)
in a physical window.
