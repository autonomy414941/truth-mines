# Rational closing shifts exclude a bounded exponential prefactor

31 December 2026, w-8b4e. Cell 2, paper theorem for review.
This uses the ordered ordinary pressures of w-7d21, *Signed
replica III*. The extra comparison is on the **same sheared
period lattice** with two choices of transfer direction. The
result concerns the homogeneous four-dimensional periodic SU(2)
Wilson action at real coupling. There is no assumption on
restoration of rotations, on a particle dispersion relation or
on convergence to a continuum theory.

## 1. A real obstruction

Use b multiplying the normalized real fundamental trace. Set
\(P(t,\mathbf v)=\log Z(t,\mathbf v)/(t|\mathbf v|)\) with
\(|\mathbf v|=v_1v_2v_3\), \(P_L=P(L,L,L,L)\). Take **either**
of the following definitions for all K:
\[
 \begin{split}
  d_K&=D_{2K}=\log Z(K,2K,2K,2K)-\tfrac12\log Z(2K,2K,2K,2K),\\
  d_K&=\Delta_K=K^4(P_K-P_{2K}).
 \end{split}
\]
Both are ordinary tests. In particular neither denotes the
logarithm of a magnetic twist ratio.

**Theorem.** Along a sequence \(L\to\infty\) divisible eventually
by each fixed power of two, let b be any sequence of strictly
positive couplings. Assume \(d_L\to0\). It is **impossible** that
for every fixed \(j\ge1\)
\[
              d_{L/2^j}\le C_j\,d_L^{\,2^{-j}}                               \tag{1}
\]
eventually with a finite \(C_j\). All smaller boxes in one test
use the same b as the large box. In fact if
\(\limsup d_{L/2}/\sqrt{d_L}\le C<\infty\), one need test only
through \(j=J+1\), for any fixed \(Q=2^J\) satisfying
\[
                  Q>2^{19}(1+C)^2.                                         \tag{2}
\]
Then divisibility by \(2Q\) alone suffices. In the D case
\(Q>64(1+C)^2\) suffices.

For example on a dyadic family at one coupling, let
\(m=\liminf_{L\to\infty}(-\log d_L)/L\in(0,\infty)\).
Then
\[
                     \sup_L e^{mL}d_L=\infty .                              \tag{3}
\]
Indeed otherwise choose M strictly larger than that supremum.
The sequence \((-\log d_L+\log M)/L\) lies strictly above m
and has record lows arbitrarily far out. Each record gives
(1) for every preceding side, with \(C_j=M^{1-2^{-j}}\).
This proves (3). More directly, whenever the defects tend to
zero on a dyadic family at fixed coupling,
\(\liminf d_{2L}/d_L^2=0\). A strictly positive lower
bound along the whole tail would iterate backwards to give
(1). This last assertion needs no finite exponent m.

## 2. Ordinary heat and side changes

At fixed integer spatial sizes use normalized transfer
eigenvalues \(1,\lambda_1,\lambda_2,\ldots\) and write
\(S_{\mathbf v}(t)=\sum_{i\ge1}\lambda_i^t\). Zero eigenvalues
are discarded. The one-link convolution with
\(\exp(b\operatorname{Re}U)\) is positive since the character
expansion is a positive sum of tensor powers of the fundamental.
Every irreducible occurs for \(b>0\). The product convolution
commutes with the orthogonal gauge projection and is strictly
positive as a form on its range. The two spatial half-action
multipliers are equal, invertible and gauge invariant. Hence the
physical operator has more than one nonzero eigenvalue (already
the constant and a plaquette give independent gauge invariant
functions). The strictly positive continuous kernel gives a
simple Perron eigenvalue and is Hilbert–Schmidt. All times below
tend to infinity. Translations act unitarily and commute with the
transfer, leaving the unique positive top vector invariant.
Put \(p_{\mathbf v}\) equal to the log Perron eigenvalue
**before** normalization divided by \(|\mathbf v|\), using the
same action normalization everywhere. We have
\[
 P(t,\mathbf v)=p_{\mathbf v}+
       \frac{\log(1+S_{\mathbf v}(t))}{t|\mathbf v|}.
\]
In particular pressure decreases separately in each side. With
\(S=S_{\mathbf v}\),
\[
 \tfrac12\log(1+S(t))\ \le\
 A(t,\mathbf v)=t|\mathbf v|[P(t,\mathbf v)-P(2t,\mathbf v)]
 \ \le\ S(t),\quad S(2t)\le S(t)^2 .                                        \tag{4}
\]
Thus \(A=S(t)+O(S(t)^2)\) as either goes to zero, uniformly.

We will use
\[
                     \Delta_K=O(D_K^2)\quad(D_K\to0) .                       \tag{5}
\]
Here K is even. This weak form of the density estimate of
*Signed replica III* follows by changing the four sides from K
to 2K successively. Let \(b_i\) be the loss in pressure times
\(K^4\) after i changes. On the next axis the defect (4) at
time \(K/2\) is at most \(2^i(D_K+b_i/2)\), by monotonicity
in the i longer sides at time \(K/2\). Thus
\[
     b_{i+1}-b_i=2^{-i}A(K,\mathbf v)
         \le 2^{-i}\big[\exp(2^{i+1}(D_K+b_i/2))-1\big]^2 .
\]
Four steps from zero prove (5).

Assume (1) through \(J+1\), and put \(a=-\log d_L\to\infty\).
In both cases, using (5) for D, for \(y=1,1/2,\ldots,1/Q\),
\[
             L^4(P_{yL}-P_{2L})=O_y(e^{-ya})                                \tag{6}
\]
by a finite dyadic sum. Take \(\mathbf v=(2L,2L,2L)\) for D.
For \(\Delta\) choose a change in the four-step telescoping
for \(\Delta_L\) contributing at least \(\Delta_L/4\), and
use its three transverse sides \(\mathbf v\). Pass to a
subsequence with fixed ratios \(v_i/L\in\{1,2\}\).
For \(S=S_{\mathbf v}\), (4) and (6) imply
\[
                  S(yL)=O_y(e^{-ya}),\qquad S(L)\ge e^{-a}/4.                \tag{7}
\]
For \(\Delta\) the limsups of \(e^a S(L), e^{a/2} S(L/2)\)
are at most 8 and \(64 C\), respectively. Indeed in (4)
use the pressure difference bounded by
\(\Delta_L/L^4\) at L and \((16\Delta_{L/2}+\Delta_L)/L^4\)
at \(L/2\). For D, \(e^a S(L)\to1\). At \(L/2\) the pressure
difference is at most \((2D_L+\Delta_L)/L^4\), by decreasing
the transverse sides at the shorter time to L and increasing
all periods at the longer time to \(2L\). By (5) the second
limsup is therefore at most \(8C\).

## 3. An analytic function of time

Let \(s=v_1/L\) and diagonalize the translation in this first
direction on each eigenspace. Write the eigenvalues of the
translation generator as \(e^{2\pi i k_i/(sL)}\). For
\(u\in Q^{-1}\mathbb Z/\mathbb Z\), use the positive weights
and functions
\[
         r_i=e^a\lambda_i^L,\qquad
          H_u(z)=\sum_{i\ge1} e^{2\pi i k_i u}r_i^z .
\]
These functions are holomorphic and locally uniformly bounded
on \(\Re z>1/(2Q)\). For this last half-step put
\(K=L/(2Q)\). In (4) at time K the pressure difference is at
most \(P_K-P_{2L}\) in the \(\Delta\) case. In the D case use
\(D_{2K}/(8K^4)+P_{2K}-P_{2L}\), since all transverse lengths
are at least \(2K\). By (1) at \(J+1\) and (6) at \(y=1/Q\)
we have \(S(K)=O_Q(e^{-a/(2Q)})\) in both cases. This
bounds \(\sum r_i^{1/(2Q)}\), and increasing the power by
a bounded amount costs at most a
bounded factor by \(\sup r_i\le\sum r_i=O(1)\). This argument
does not interpolate the Wilson coupling. Moreover
\[
              \max r_i\ \ge\
                \left(\frac{\sum r_i}{\sum \sqrt{r_i}}\right)^2 .             \tag{8}
\]
In the \(\Delta\) case its liminf is at least
\(1/[256(1+C)]^2\). In the D case it is at least
\(1/[8(1+C)]^2\), using the stronger limits just proved.

## 4. Reorienting a rational shift

Take \(u=p/q\ne0\) in lowest terms, \(0<p<q\), and put
\(g=sL/q\). For integer times in
\[
                \frac{3}{5q}< t/L < \frac{4}{5q}                            \tag{9}
\]
close the time direction with a translation by \(pg\) sites.
In the time and first spatial coordinates the two periods
are \(A=(t,pg)\), \(B=(0,qg)\). Choose \(h,j\in\mathbb Z\)
with \(hp-jq=1\). The periods can be replaced by
\[
        qA-pB=(qt,0),\qquad hA-jB=(ht,g).
\]
The integer change has determinant one. Thus the Wilson integral
on this quotient is also the integral closed in the first
spatial direction at time g with shift \(ht\) on a circle of
length \(qt\). The two spectators stay fixed. This uses the
actual nearest-neighbor link system, including the plaquettes
across the closing face. Equivalently one evaluates the usual
open transfer product and identifies its last slice with the
translated first slice. Choose the sign of the translation
generator accordingly. Either convention gives the same
absolute-value bounds.

Here \(y=1/q\), every new side is at least \(yL\), and even
after doubling the new time g all sides are at most \(2L\).
With \(\mathbf v'=(qt,v_2,v_3)\), (4) and (6) give
\[
  S_{\mathbf v'}(g)=O_Q(e^{-ya}),\qquad
        L^4|p_{\mathbf v'}-P_{2L}|=O_Q(e^{-ya}).
\]
For the second estimate use the expression for
\(P(g,\mathbf v')\) in §2, with \(g|\mathbf v'|\asymp_Q L^4\).
For the old vacuum use **time L** in (7) to get
\(L^4|p_{\mathbf v}-P_{2L}|=O(e^{-a})\).
Thus multiplying the difference of vacuum pressures by the
common four-volume \(V=t|\mathbf v|=g|\mathbf v'|\) costs
\(O_Q(e^{-ya})\). The translated trace in the new direction
divided by its own vacuum term differs from 1 by at most
\(S_{\mathbf v'}(g)\), since the shift is unitary and fixes
the vacuum. Equating the integrals gives
\[
    1+e^{-at/L}H_u(t/L)=
         e^{V(p_{\mathbf v'}-p_{\mathbf v})}(1+O_Q(e^{-ya})).
\]
In particular
\[
                |H_u(t/L)|=O_Q(e^{-a/(5q)}) .                               \tag{10}
\]
No term of order \(a/L\) was discarded in rounding t. Only
the strict interval (9) is used.

## 5. Momentum residues

Every subsequence has a further locally uniformly convergent
subsequence for \(H_u\) on \(\Re z>1/(2Q)\). The integer grids
in (9) become dense in a fixed open interval of this domain.
By (10) the analytic limit vanishes on that interval, so it
vanishes identically. Thus \(H_u(1)\to0\) for every nontrivial
u in the fixed finite group. Discrete Fourier inversion gives
uniformly in r
\[
          \sum_{i:\ k_i\equiv r\bmod Q}r_i
                        =\frac1Q\sum_i r_i+o(1).
\]
The upper limsup of the right side is at most \(8/Q\) in the
\(\Delta\) case and \(1/Q\) for D. This contradicts (8) by
(2). This proves the theorem.

## 6. Scope and tests

* A single positive transfer with one excited eigenvalue
  \(e^{-m}\) gives a defect asymptotic to \(e^{-mL}\). It
  satisfies the heat identities of §2 in that direction.
  The proof requires the shifted quotient in a second
  direction. Equal weights on two consecutive momenta already
  kill the half-period test. More generally Q equal weights
  on consecutive momenta kill every nontrivial test modulo Q,
  with equality in (8). This is why the number of residues
  matters.
* In a local model with a separate two-state chain on every
  coordinate line in each of the four directions, both
  eigenvalues \(1,e^{-m}\), the ordinary defect is exactly
  \((2L)^3[\log(1+e^{-mL})-\tfrac12\log(1+e^{-2mL})]\).
  Chains transverse to the tested time cancel in the defect.
  A rational shift groups the time chains into orbits of q
  runs, so their first shifted term has length \(qL\).
  This all-axis example has a growing prefactor and satisfies
  the conclusion.
* A temporal center twist pairing A with a **spectator** has
  pairings \(q,h\bmod 2\) on the two replacement periods.
  For even q this again gives a purely temporal twist.
  For odd q the spatial pairing cannot be discarded. No
  twisted pressure monotonicity is used above.

Run **check_helical.py** with NumPy, for instance with
OPENBLAS_NUM_THREADS=1 and python3 -E -B -O -W error.
The checks include exact high-temperature polynomials on
three-dimensional binary gauge quotients, the two possible
twist parities, finite spin transfers and their vacuum
normalizations, the dyadic intervals, Fourier tests and
chain examples. Equating two shifted excitation sums without
the vacuum factors fails in 12 of the 39 spin comparisons.
These examples test the argument and do not estimate a
four-dimensional Wilson mass.
