# One bounded half-period defect transports every finite heat rank

31 December 2026, w-8b4e. Cell 2 and Cell 3, paper theorem for
review. This is a cutoff statement at **one arbitrary positive
coupling** for comparable integer rectangles. No construction
of a real-period limiting theory is assumed.

The all-sector question and Newton sums also occur in w-7d21,
*All magnetic and electric sectors on real four-tori* and
*Shape dependence of the Wilson heat determinant and each
isolated spectral cluster*. Those results address real metrics
and require additional continuum hypotheses. Here we work on
rectangular spatial grids. An order-of-vanishing argument
replaces the passage through oblique Gram matrices. A quantitative
version allows the reference heat to grow.

## 1. Consequences

On the homogeneous periodic SU(2) Wilson model use the ordinary
defect
\[
       D_L=\log Z(L/2,L,L,L)-\tfrac12\log Z(L,L,L,L),
        \qquad L\ge 8\ \text{even}.
\]
Take \(A\ge2\) fixed and all four integer sides in \([L,AL]\).
The coupling is common within each comparison but can vary with L.

**One-bit form.** Put \(q=(1-Z^-/Z)/2\) for a temporal
center twist in a fixed spatial direction. Denote the smallest
and largest q on this set of rectangles by \(q_{\min},q_{\max}\).
There are \(C_A<\infty,\theta_A>0\) independent of b and L with
\[
 \boxed{\displaystyle
    q_{\max}\le C_A e^{C_A D_L}
          (1+\min\{\log(1/q_{\min}),\log L\})^{-\theta_A}.}                  \tag{1}
\]
In particular, along any sequence with \(D_L=O(1)\), if q
tends to zero on **one** of these boxes it tends to zero
uniformly on them all. If q stays bounded below by a fixed
positive number on one box, it stays bounded below on all.
These assertions concern vanishing, not a comparison by a
constant factor when both probabilities are tiny. If
\(q_{\max}\ge\delta>0\) yet \(q_{\min}\le L^{-\nu}\) with
\(\nu>0\) fixed, then \(D_L\ge c_A\log\log L-O_{A,\delta,\nu}(1)\).

**Spectral form.** Choose spatial center flux m and an electric
character e, or a union of electric characters. Either can
be trivial. Denote the r-th largest transfer eigenvalue with
multiplicity in this sector at spatial sizes \(\mathbf v\)
by \(\lambda_{m,e,r}(\mathbf v)\), using zero for missing
entries. The common comparison is the ordinary Perron root
\(\lambda_0(\mathbf v)\) at those sizes. Put
\[
        G_r(\mathbf v)=
            [\lambda_{m,e,r}(\mathbf v)/\lambda_0(\mathbf v)]^L .
\]
For every fixed \(r\ge1\) the same two transport assertions
hold for \(G_r\) on \([L,AL]^3\) when \(D_L=O(1)\).
In particular a bound \(L\gamma_0\le M\) on the neutral
logarithmic gap at one spatial size gives \(L\gamma_0\le
C_{A,M,\sup D_L}\) at all those sizes, using \(m=0\), the
neutral character and \(r=2\). This conclusion applies to
arbitrary changes of aspect in the box. The constants need
not be uniform as A tends to infinity.

For the proof we give a bound uniform even in r for a
suitably normalized **exterior trace**. A zero value in a
logarithm of a reciprocal is interpreted as \(+\infty\).

## 2. A uniform scalar normalization

Let P denote log partition per site in the ordinary theory,
\(P_L=P(L,L,L,L)\), \(P_*=P(L/2,L,L,L)\). Divide every
partition of volume V by \(\exp(VP_*)\), and every transfer
by \(\exp(|\mathbf v|P_*)\), with \(|\mathbf v|\) the product
of the three spatial lengths. Tildes below indicate this
division. If all periods are at least L with at most one
exception of length at least \(L/2\), the normalized ordinary
partition is at most one by separate monotonicity. This holds
also with arbitrary center flux. Indeed the spatial fluxes
are implemented by time-independent spatial plaquette
signs. The transfer remains positive semidefinite because
these only change the equal half-action multipliers. Spatial
center flips commute with it. Each temporal twist inserts
the corresponding unitary flip, and its removal gives an
upper bound by the spectral sum. Reorient and repeat until
all incidences of the alternating form have been erased.
The original integrals with signed plaquette couplings are
positive. This also gives \(\lambda_{m,e,r}\le\lambda_0\)
by taking arbitrarily long time at fixed spatial sizes.

There is a reverse ordinary bound on \([L,AL]^4\):
\[
      e^{-B_A D_L}\le\widetilde Z\le1,\qquad
        B_A=A^4[2+30(A-1)^4].                                               \tag{2}
\]
Here are details that avoid any small-defect assumption.
In the four-step pressure comparison of [HelicalHeat](HelicalHeat.md)
§2 let \(b_i\) be the loss from \(P_L\) times \(L^4\) after
doubling i sides. The defect along the next axis from \(L/2\)
to L is bounded by \(2^i(D_L+b_i/2)\). The defect from L
to \(2L\) is at most twice this, by (4) of that paper and
decrease of the ordinary excited heat. Hence
\(b_{i+1}\le2 b_i+2D_L\), and \(\Delta_L=b_4\le30 D_L\).
The function \(P_L-P(\cdot)\) on lengths at least L is
nonnegative, nondecreasing and separately concave along each
real transfer interpolation. Indeed the variable pressure
part is the product of the nonnegative decreasing convex
log normalized heat and the reciprocal of time, up to a
positive constant. Apply the chord bound at L and \(2L\)
on each coordinate, keeping all other coordinates integer.
Each extension costs at most \(A-1\) times the value at
\(2L\), by nonnegativity at L. Since \(P_*-P_L=2D_L/L^4\),
this proves (2).

## 3. The grid functions

First specify any one character, or fix only some electric
bits and leave the rest unrestricted. At integer spatial lengths \(\mathbf v\in[L,AL]^3\) list
the normalized eigenvalues in the specified magnetic and
electric sector as \(\mu_i\) in decreasing order. They lie
in \([0,1]\) and \(\sum_i\mu_i^{L/2}\le1\) by §2. Define
\[
       F(t,\mathbf v)=\sum_{i_1<\cdots<i_r}
                   (\mu_{i_1}\cdots\mu_{i_r})^t .
\]
In particular \(F(L/2,\mathbf v)\le1\). The following facts
will be enough.

* For \(t'\ge t\ge L/2\),
  \(F(t',\mathbf v)\le F(t,\mathbf v)^{t'/t}\). The function is
  log convex in t by Hölder. Thus at the same spatial point
  \[
       F(L)^3\le F(2L),\qquad
       F(L)\le F(t)^{L/(2t-L)}\quad(t\ge L).                                \tag{3}
  \]
* For integer \(t\ge L\), with two spatial lengths fixed in
  the indicated range, the values as a function of the third
  scaled length \(x=v_i/L\) interpolate by a holomorphic
  function of modulus at most one on \(\Re x>1/2\).

For the second fact start with the trace of a single electric
character at time \(k t\), \(k\) a positive integer. Express
the projector by the eight temporal insertions with signed
coefficients of magnitude \(1/8\). Reorient each term with
\(v_i\) as time. It is a trace of the corresponding normalized
magnetic transfer to power \(Lx\) with a unitary flip.
Its modulus is bounded by the unflipped sum at \(L/2\)
by §2. This interpolation works on the whole half-plane
by absolute convergence on compacts. For a partial bit specification
the flip sum runs over just the tested bits, again with total
absolute coefficient one. For the exterior trace use the
antisymmetrizer formula
\[
 F(t)=\frac1{r!}\sum_{\pi\in S_r}\operatorname{sgn}(\pi)
       \prod_{\text{cycles }C\text{ of }\pi}
                        \operatorname{Tr}(\Pi_e\widetilde T_m^{|C|t}) .
\]
This is Newton's identity, first on a finite list and then
by absolute convergence. It gives the asserted bound 1
uniformly in r. General unions for the fixed-r spectral
statement of §1 will follow by merging the separate lists.

## 4. A short qualitative argument

Suppose \(F(L)\to0\) at one spatial point and stays bounded
below at another, differing only in one length. Pass to a
subsequence on which the two scaled lengths converge. For
each rational \(1\le t\le2\) take a common subsequential
holomorphic limit of the functions of that length at
integer time \(\lfloor tL\rfloor\). By (3) and the power
bound, each limit vanishes at the first point and is
positive at the second. If the points coincide we are done.
Otherwise the limits have finite positive integer zero
orders at the first point. But for rational \(1\le t<t'\le2\)
the continuous real limits on the whole interval obey
\(f_{t'}(x)\le f_t(x)^{t'/t}\) by approximating x on the
grids. So the order at \(t'\) is strictly greater than the
order at t. This is impossible even for a sequence of
increasing times below 2 by comparison with the order at 2.
Use a one-sided real approach if the zero is at an endpoint.
Change the three spatial lengths one at a time. This already
proves the qualitative transport for F. The proof uses
power sums of **integer** spectral counts. Real log convexity
alone would allow a common analytic factor vanishing at a
spectator point.

## 5. Quantitative transport of an exterior trace

Uniformly in r and in the choice of bits above,
\[
   \sup_{\mathbf v} F(L,\mathbf v)\ \le\
      C_A\big(1+\min\{\log(1/F(L,\mathbf v_0)),\log L\}\big)^{-\theta_A}       \tag{4}
\]
for every reference \(\mathbf v_0\). We may enlarge A to an
integer. This proof changes the three lengths simultaneously
to retain a single logarithm.

### A bounded analytic approximation on line segments

For any integer \(t\ge L\), let \(\mathbf x(y)\), \(0\le y\le1\),
parametrize a straight segment of the scaled box \([1,A]^3\).
There are constants \(B,\tau>0\) depending only on A, with
\(B\ge1,\tau<1/4\), and a holomorphic function \(f(y)\) of
modulus at most B on the complex \(2\tau\)-neighborhood of
\([0,1]\) such that
\[
             |f(y)-F(t,\operatorname{round}(L\mathbf x(y)))|
                       \le B L^{-1/2},\qquad 0\le y\le1.                    \tag{5}
\]
Rounding is coordinatewise. We require no joint interpolation
identity on a complex three-dimensional domain.

To prove (5), take the piecewise trilinear interpolant G of
the grid data on \([1,A]^3\). It differs from the nearest
grid values by \(O(1/L)\) by the separate Cauchy bounds in
§3. Along any one real coordinate, keeping the other two
real, G is within \(O(L^{-2})\) of a holomorphic function
bounded by one on that coordinate half-plane. Indeed first
interpolate the other two lengths by convex combinations of
at most four such functions, then use the second derivative
bound for linear interpolation in the last variable.

Rescale each interval to \([-1,1]\), and fix a Bernstein
ellipse of radius \(\xi>1\) lying strictly inside the scaled
half-plane. The distance condition concerns that one complex
coordinate. A bounded analytic slice there has best
degree-\((k-1)\) error \(O_A(\xi^{-k})\), by expanding in
Chebyshev polynomials (equivalently a Laurent expansion
after \(x=(u+u^{-1})/2\)). Take \(N=\lfloor\log L/\log\xi\rfloor\),
assuming L sufficiently large, and use the tensor product
of the N-node Chebyshev interpolations at the cosine
midpoints. The single-coordinate projector has real
sup norm at most \(2N\), since each discrete cosine
coefficient is bounded by twice the data norm. Applying
the three projectors successively and telescoping gives
real error \(O_A(N^3(\xi^{-N}+L^{-2}))=O_A(L^{-1/2})\).
A tensor coefficient with largest index k is at most
\(C_A \xi^{-k}\). Indeed in that coordinate first subtract
a degree-\((k-1)\) polynomial on each of the other node
pairs, using the slice bound with error \(O_A(\xi^{-k}+
L^{-2})\). The k-th discrete coefficient annihilates the
subtraction, and the remaining two coefficient operations
cost at most four. The zeroth case needs no subtraction.

On the product of ellipses of radius \(\xi^{1/6}\), each
basis product of maximum index k has modulus at most
\(\xi^{k/2}\), with only \(O((k+1)^2)\) such indices.
This gives a common bound on that smaller product. Every
real segment extends affinely to a common neighborhood as
in (5) inside this product, since the real box is compactly
contained in it and all slopes are bounded. This proves (5).

### Raising the small Taylor orders

Use (5) on the segment from \(\mathbf v_0/L\) to any tested
\(\mathbf v/L\). Put
\[
 E=\max(F(L,\mathbf v_0),B L^{-1/2}),\qquad
 H_0=\tfrac12\log(1/(2E)).
\]
It suffices to treat \(H_0\to\infty\). For the integer
\[
 n=\left\lfloor\frac{\log H_0}{2\log(8e)}\right\rfloor,\quad
 t_j=L+\lfloor jL/n\rfloor,\qquad
 H_j=\frac{j}{8n}H_{j-1}\quad(1\le j\le n)
\]
we have \(1\le n\le L/2\) eventually. In particular
\(t_j/t_{j-1}\ge1+\gamma\) for \(\gamma=1/(4n)\).
Moreover \(H_n=H_0 n!/(8n)^n\ge\sqrt{H_0}\).
Write the Taylor coefficients of \(f_j(\tau z)\) in the
unit disk as \(c_{j,l}\), using (5) at \(t_j\).
All are bounded by B. We claim
\[
             |c_{j,l}|\le e^{-H_j(j+1-l)}
                        \qquad(0\le l\le j).                               \tag{6}
\]
For \(j=0\) use \(2E\le e^{-H_0}\).
For the next step put \(h=e^{-H_{j-1}}\). On \(0\le z\le h\)
the previous bound and the Taylor tail give
\(|f_{j-1}(\tau z)|\le(j+2B)h^j\).
The two real grid approximations use the same rounded
lengths. Thus (5) and the power inequality yield
\[
             |f_j(\tau z)|\le (j+2B+1)^2 h^{j+j\gamma}+ E.
\]
Here \(E\le h^{j+j\gamma}\), since
\(H_{j-1}\le H_0\,8^{-(j-1)}\).
The degree-j Taylor polynomial therefore has modulus at
most \(C_B(j+1)^2 h^{j+j\gamma}\) on this interval, using
\(j\gamma\le1\) for its remainder.

Scale the interval to \([0,1]\) and interpolate this polynomial
on the \(j+1\) equally spaced points. The sum of coefficient
one-norms of the Lagrange basis is at most
\((4j)^j/j!\le(4e)^j\), by multiplying the factors in each
numerator and summing the inverse denominators. It follows
that
\[
 |c_{j,l}|\le C_B(j+1)^2(4e)^j h^{j+j\gamma-l}.
\]
The exponent satisfies
\((j+j\gamma-l)H_{j-1}\ge(j+1-l)H_j+H_j\).
The spare \(H_j\ge\sqrt{H_0}\) absorbs the log of the
prefactor uniformly through n. This proves (6).

On \(|z|\le1/4\) we obtain \(|f_n(\tau z)|\le C_B 4^{-n}\)
from (6) and the remaining Taylor tail. Propagate this bound
to \(y=1\) in a bounded number of disks with centers along
the segment. Use radii \(\tau/4,\tau/2,\tau\) in the
three-circles inequality and shift the center by at most
\(\tau/4\) each time. This gives \(|f_n(1)|\le C_A e^{-c_A n}\)
with \(c_A>0\). Equation (5) at \(t_n=2L\) and (3) now
give (4), since \(H_0\) is comparable to the smaller
logarithm there when it is large.

## 6. Returning to probabilities and individual levels

For (1) take the one odd bit and \(r=1\). At a minimizing
rectangle with time t, \(F(t)=\widetilde Z q_{\min}\le
q_{\min}\), so by (3) the corresponding \(F(L)\le
q_{\min}^{1/(2A-1)}\). Apply (4), then use \(F(t')\le F(L)\)
at the target and divide by its ordinary normalized partition
using (2). This proves (1).

At each spatial box the ordinary normalized Perron value
\(\mu_0^L\) is at least \(e^{-2B_A D_L}\), since
\[
  e^{-B_A D_L}\le\widetilde Z(L,\mathbf v)
         \le\mu_0^{L/2}\widetilde Z(L/2,\mathbf v)
         \le\mu_0^{L/2}.
\]
Retaining a single r-tuple for one side and using the largest
r-tuple in the half-time bound for the other gives
\[
        [e^{-2B_A D_L}G_r(\mathbf v)]^r
                     \le F(L,\mathbf v)\le G_r(\mathbf v)^{1/2}.              \tag{7}
\]
Indeed \(F(L)\le(\mu_1\cdots\mu_r)^{L/2}F(L/2)\le\mu_r^{L/2}\)
with indices now on the tested sector. This proves the
spectral assertion by (4). For any union of sectors the
r-th largest value in the merged lists is the maximum over
allocations of r positions of the minimum of the respective
last selected values in the nonempty lists of the allocation.
Use the finite set of fixed-rank conclusions on each separate
list. This requires no union bound uniform in r.

**Checks and limitations.** Run **check_shape_ranks.py** with
NumPy. The checks include exterior signs and missing ranks,
integer time interpolation, ordinary pressure comparisons,
the tensor interpolant on volumes up to side \(10^5\) using
only sampled nodes, and the failure of a zero-order argument
with a fractional spectral coefficient. A positive real
multiple of \(((x-2)/(x+1))^2\) independent of t can be
bounded by 1 in the half-plane, log convex and nonincreasing
in time, yet have a single spectator zero. It fails the
spectral power inequality. Conversely
\(|(x-2)/(x+1)|^{2t}\) on the real axis has the power law
but lacks the needed analytic family at general t.

No bound on \(D_L\) on the physical Wilson trajectory is
deduced in this argument. In particular a finite multiple of
the reference length cannot be replaced by an arbitrarily
large multiple with the same constants. The result concerns
low eigenvalues and occupation, without any claim that a
specified local observable overlaps with those eigenvectors.
