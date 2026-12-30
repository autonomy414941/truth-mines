# Comparing vertical transports on a square and its subsquares

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

This is the small-scale estimate for [BandedFlux.md](BandedFlux.md).
Only the homogeneous periodic four-dimensional SU(2) Wilson law
is used, with exponent \(b\sum_p\operatorname{Re}U_p\) and
probability Haar links. Take \(0<\epsilon<1/8\) fixed and put
\[
       s=2^{\lfloor(1-\epsilon)\log_2 b/2\rfloor},\quad m=s^2,
       \quad B=m^{1+\epsilon/4},\quad B_0=m^{1+\epsilon/2},
       \quad \theta=B_0^{-1/2},\quad \eta=m^{-\epsilon/8}.
\]
Thus \(b\asymp m^{1/(1-\epsilon)}\ge m^{1+\epsilon}\).
We assume even period \(L\ge32m^2\) in every direction
and \(b\) sufficiently large. Constants may depend on \(\epsilon\).
An exceptional probability called negligible below is bounded
by \(C_q m^{-q}\) for every fixed \(q\). We only take unions
over polynomially many local events, regardless of the full volume.

## 1. A system of frames in two dimensions

Use axes \(i,j,k,t\). At a fixed \(k,t\) take a square of
\(m\)-by-\(m\) sites in \(i,j\) without wrapping. Divide it
into \(m\) disjoint squares of \(s\)-by-\(s\) sites, called
subsquares \(v\). Choose the lower corner of the big square
and corresponding corners of the small ones. Reflections
will reflect the whole convention. Repeat the same rule
at all \(k,t\).

For each site \(a\) of \(v\), take a simple path average from
\(a\) to the corner of \(v\). Take another from that corner
to the big corner. Use the phases of these quaternion averages,
denoted by \(g_{v,a}\) and \(z_v\), respectively. For a zero
use the corresponding thin coordinate-order path. Write
\[
     x_v(a)=g_{v,a} z_v/\sqrt m\quad(a\in v),\qquad
     x=m^{-1/2}\sum_v x_v,\qquad P_v=x_v x_v^*,\quad P=xx^* .
\]
Use zero extension outside \(v\). Each \(x_v\), and also \(x\),
has norm one. The right gauge on every column is at the
big corner. Importantly, \(P_v\) uses **no** \(z_v\) and
depends only on links in \(v\).

Here is an explicit path choice. Reverse paths from a corner
when appropriate. Choose the longer coordinate difference \(n\)
as axis, breaking ties in a fixed order, with signed coordinates
starting at the corner. For \(n<4\) use the coordinate path.
Otherwise use a straight middle with the two dyadic leads of
[RetainedLines.md](RetainedLines.md) §1, each of length \(W\)
the largest power of two at most \(n/2\), and a uniform middle
height in \(0,\ldots,n\). In the formula for \(a_t\) use \(W\)
in place of the lead length and the actual transverse endpoint
at either end. When a subsquare corner is the target, the
path from the big corner may use the whole big square.
All paths fit the stated squares. The same construction works
for a horizontal axial edge between big corners at distance
\(4m\), now with \(W=m\) and heights \(0,\ldots,m-1\).
These latter paths are used in the companion paper.

Each average \(A\) has fixed-end squared edge load at most
\(C(1+\log m)\) and length at most \(8m\): within a lead,
at stage \(p\) a power of two, there are \(O(p)\) steps,
each edge has load \(O(1/p)\), and the middle has uniform
height. Also \(A\) is within \(\eta\) of the corresponding
thin coordinate-order transport except with negligible
probability. Use the outward sweep in RetainedLines §1,
with at most one rectangle of size \(O(p)\) per stage and
\(O(1)\) further rectangles of size \(O(m)\). The moment
bound in [Rectangle.md](Rectangle.md) gives cost
\(C\sqrt{q m/b}\) in norm \(2q\) for any fixed \(q\).
The same arguments work for all the reflected edges.

In the notation of [OffsetBoxes.md](OffsetBoxes.md),
for every fixed \(r\) we have, deterministically,
\[
        {\cal N}_{b/r}(A;X)^2\le C_r (1+\log m)/b.                 \tag{1}
\]
This is the fixed-end overlap estimate. Across either unused
normal the raw averages in normal gauge differ by at most
\(m^{-1/2-3\epsilon/8}\) except with negligible probability,
by OffsetBoxes (4) with arbitrary fixed moment orders. All
normalized columns and their projectors therefore have
successive variations bounded by \(C m^{-1/2-3\epsilon/8}\)
in Euclidean or Hilbert–Schmidt norm, in that normal gauge.
Using uniform bounds per site loses no power of \(m\) by
normalization. High moments justify a union over the sites.

## 2. The elementary connections and two comparisons

Use either \(k\) or \(t\) as vertical axis. Let \(D\) be the
diagonal of intervening vertical links and use primes for
the next layer. Introduce the unit quaternions
\[
        V_v={\rm phase}(x_v^* D x_v'),\qquad
        U={\rm phase}\left(m^{-1}\sum_v V_v\right).               \tag{2}
\]
At a zero use the corresponding straight big-corner link.
Each rule is reversible and transforms at the two big corners.
When needed as a matrix write
\[
   E_v=x_v V_v (x_v')^*={\rm un}(P_v D P_v'),\quad
   E=x U (x')^*={\rm un}(P {\cal D}P'),\qquad
                  {\cal D}=\bigoplus_v E_v,                      \tag{3}
\]
where \({\rm un}\) divides by Hilbert–Schmidt norm and the
first expressions specify the value at a zero.
The direct sum in (3) acts in the orthogonal subsquares.
It is a partial isometry on the sum of the subsquare lines.
The physical vertical corner link will be written \(V_*\).

For \(1\le h<L\) denote ordered products by a superscript
\([h]\). We claim, uniformly in \(v\) and in both normals,
\[
 \begin{array}{ll}
 |V_v^{[h]}-V_*^{[h]}|,\ |U^{[h]}-V_*^{[h]}|
       \le\sqrt{h/B_0}\quad\text{except with negligible probability}
                               & (1\le h\le s),\\[2mm]
        \|V_v^{[h]}-U^{[h]}\|_2\le C/\sqrt B
                               & (1\le h\le s).                   \tag{4}
 \end{array}
\]
The measures in these estimates are thermal. The first line
is a high-probability bound growing as \(\sqrt h\). The second
removes that growth in a specific second moment.

For the first line apply [ReversibleChains.md](ReversibleChains.md)
(2) with \(a=C m^{-1/2-3\epsilon/8}\), using the one-step
comparison in §1 in normal gauge, where \(V_*=1\) and \(D=I\).
The factor between this \(a\) and \(1/\sqrt{B_0}\) tends to
zero by a power. This proves the claim by taking \(k\) there
large and fixed according to the desired power. In particular
all these comparisons are uniform on polynomially many
positions and lengths with the same type of exception.

To prove the second line we will use a smearing estimate.
For any quaternion variable \(f\) at a big corner, let
\(\tau_\nu f=V_{v,\nu} f'\bar U_\nu\) translate in
\(\nu=k,t\) with (2) at the two indices. These maps are
isometries in the thermal \(L^2\) norm by translation and
unitarity. No commutation between them is used. Set
\(\Phi_r=r^{-1}\sum_{a=0}^{r-1}\tau_k^a 1\).
We will show for \(1\le r\le s\)
\[
           \mathbb E|\Phi_r-\tau_t\Phi_r|^2
                  \le C\left(\frac{1}{r B_0}+
                                   \frac{r}{m B_0}\right).        \tag{5}
\]
The exchanged inequality will be needed as well.

## 3. Differential rules for the vertical factors

We give details to make the scope of the averaging gain precise.
Use \(t\)-normal gauge on a pair of slices \(X,Y\).
Within either slice the vertical links below are \(k\) links.
Use a same-slice gate for the raw accuracy above and the
successive \(k\)-comparisons of §1, writing them with the actual
links \(D\) conjugating the projectors and the corner transport
on the right of the columns. On the gate
\[
  \|P_v-D P_v'D^*\|,\quad \|P-{\cal D}P'{\cal D}^*\|,
  \quad |V_v-U|\le C\theta .                                     \tag{6}
\]
The second bound follows by applying \({\cal D}\) to \(x'\)
and comparing the coefficients \(V_v\) to \(U\). The
normalizing arguments of (3) have squared norms \(1-O(\theta^2)\).
The gate is imposed only in the polynomial-size region needed
by the paths, with negligible failure. We also use (6) in
direction \(t\) at the two external lines. Failure of this
latter comparison is estimated after the positive-kernel step.

Use ambient polynomials for the local formulas by replacing
each phase or matrix normalization of \(A\) by
\[
          A \sum_{j=0}^p 4^{-j}\binom{2j}j(1-\|A\|^2)^j .          \tag{7}
\]
For \(P_v\) form the projector using \(g_{v,a}/\sqrt m\)
without \(z_v\). For \(P\) use the displayed \(x\). Formula
(3) is used for the micro factors \(E_v\) and the common
factor \(E\). All these formulas have a bounded number of
compositions and degree bounded in the **raw averages and
vertical diagonals**, depending on \(p\), with dimension-free
estimates. Choose \(p\) sufficiently large and fixed, depending
on \(\epsilon\). On the gate the errors in these local values
and first differentials can be taken below \(m^{-300}\).
The differential norms use the maximum over unscaled raw
quaternions and operator norm on each diagonal. Indeed the
arguments of the inverse square roots have distances from
1 at most \(C\eta\), including the previous approximations.
The ordinary and differentiated series tails are at most
\(C_p(C\eta)^p\). For columns use their normalized entry sums
in squared norm, for projections use the outer product,
and for \({\cal D}\) use the maximum of block operator norms.
These facts give the stated estimates by composition. They
apply to the local values also when used between additional
norm-one factors.

Here are Taylor norm rules valid for any fixed rescaling
\(b/r_0\), with constants depending on \(r_0,p\).
Use separate groups for horizontal links on a square at each
height and for the outgoing vertical diagonal there. An active
group means positive Taylor degree in it.

* A raw average increment costs \(C\theta\) by (1). An
  increment in a diagonal between two matrix factors costs
  \(C/\sqrt b\) in addition to the matrix norms. Indeed
  \(\sum_{a,\nu}\|J D_{a,\nu} K\|^2\le4\|J\|^2\|K\|^2\),
  where \(D_{a,\nu}\) inserts one real unit quaternion
  coordinate at site \(a\). For fixed \(J,K\) this follows
  by summing squared column and row products. Apply it to
  each pair of coefficients of the adjoining matrices.
  Make separate formal copies of repeated inputs, then merge
  by multinomial Cauchy–Schwarz as in OffsetBoxes §2 or
  ThinCells §4. In a fixed bounded number of factors the
  number of copies per group is bounded. This gives one
  such small factor per raw increment, including repetitions.
* These rules cost no dimension factor. A column has normalized
  sum of squared site costs. Products and real pairings cost
  the product of norms. For clarity, everywhere
  \(P{\cal D}P'\) occurs in a polynomial, write it as
  \[
      x\left(m^{-1}\sum_v x_v^* E_v x'_v\right)(x')^* .
  \]
  Here use the polynomial columns consistently, including
  their adjoints. The triangle bound on the middle sum is
  a mean. No full matrix norm of an uncompressed \({\cal D}\)
  or a bare diagonal is used.
* At a group occurring alone on its incident factors, a
  single **linear** variation along a run of vertical steps
  costs at most \(C/\sqrt{m B_0}\) when the neighboring
  projections match as in (6). All terms with at least
  two raw increments in that group already have this bound
  by \(\theta^2\le1/\sqrt{m B_0}\). For the linear term
  sum the differential first. One can use the exact
  differential on this bounded neighborhood, with errors
  \(O(m^{-290})\) in the Taylor norm by the preceding
  approximation statement. Even the square root of the
  number of scalar inputs times a polynomial site count
  here is harmless.

We justify the last rule. For \(E_v\) the linear diagonal
variation \(x_v^*\dot D x'_v\) has squared norm
\[
             (4r_0/b)\sum_a |x_v(a)|^2 |x'_v(a)|^2
                                 =4r_0/(m b)
\]
before phase, and the phase differential is bounded.
For varying a line projector \(P_v\) between two consecutive
steps, differentiate the product with its common projector
written just once in the numerator. Idempotence gives
\(P_v\dot P_v P_v=0\), and the neighbors rotated to this
site differ from it by \(O(\theta)\). Consequently the
numerator derivative is bounded by \(C\theta\|\dot P_v\|\).
For each normalization differentiate the squared norm as a
real trace pairing of \(\dot P_v\) with a transported neighbor.
Subtract \(P_v\) there as well. The derivative has the same
bound. At a terminal end with an external matching projection
the missing neighbor in the numerator is that projection.

For the common factor \(E\), first differentiate the two
occurrences of a common \(P\) keeping the \({\cal D}\)'s
fixed. This gives exactly the preceding argument by (6),
also with the backward rotation \({\cal D}^*P{\cal D}\)
since the participating vectors are in the corresponding
initial and final spaces. Next differentiate \({\cal D}\)
with the large projectors fixed. This gives an average of
\(x_v^*\dot E_v x_v'\) at each occurrence. The diagonal
estimate just proved applies. For variation of an end
projector in \(E_v\), it is already sandwiched at that end
by the **same** line. Subtract that projector at the other
side of \(\dot P_v\) as above, paying \(C\theta\|\dot P_v\|\)
including the normalization. Thus both parts satisfy the
linear rule. This also handles simultaneous use of a
subsquare run and a common run, by the product rule.
No cancellation between independent path choices is assumed.

## 4. Proof of the small-scale estimate

Represent each term of \(\Phi_r\) by
\[
   Y_a=E_v^{[a]}\,(x_v(a)x(a)^*)\,(E^{[a]})^*,\qquad
   Y_r^{\rm av}=r^{-1}\sum_{a<r}Y_a=x_v(0)\Phi_r x(0)^*.
\]
Here the argument \(a\) denotes height. At zero length the
middle factor is the whole expression. Replace all factors
by the polynomials of §3, marking the result by hats.
On gated slices the uniform approximation error is
\(O(m^{-290})\) by telescoping since \(a\le s\). For normal
comparison use the family
\[
       H_X(Z)=P_v(0;X)\widehat Y_r^{\rm av}(Z)P(0;X)
                                         -Y_r^{\rm av}(X).
\]
On gated \(X,Y\) and good external \(t\)-comparisons the
squared nonconstant norm at \(Y\) is at most
\[
                        C\left(\frac{1}{r B_0}+
                                       \frac{r}{m B_0}\right).     \tag{8}
\]

Here is the support sum for (8). Index groups as above. In
a fixed path term only a bounded number of factors use any
one group. For support size \(j\), leave all unaffected runs
at their polynomial values, at total cost bounded by a constant
since each factor has operator norm at most \(1+m^{-300}\).
Only \(O(j)\) factors are expanded. Their bounded degrees,
the normalized column and mean estimates of §3, and the
multinomial bound give \((C\theta)^j\) in norm per support.
For singleton supports at heights other than the terminal
height \(a\) we have \(C/\sqrt{m B_0}\) by the linear rule
of §3. This includes the start by the two exterior projections.
At \(a\) use \(C\theta\) on the joining factor. Averaging the
singleton bounds and squaring therefore costs at most
\(C(r/(m B_0)+1/(r B_0))\) in total. For supports of size at
least two, do not simply square the number of possible positions.
Connect groups within two heights. At each isolated group the
same improved rule applies except in the terminal neighborhood,
and it applies simultaneously since the incident factors of
such groups are disjoint. For a fixed path term give all
groups within two heights of the terminal cost \(C/B_0\)
in **squared** norm. The sum of all singleton component
costs is \(O(1/B_0+r/(m B_0))\). The sum of nonsingleton
component costs is \(O(r/B_0^2)\) by the bounded-degree graph
and the general support estimate. Dropping component exclusions,
all supports of size at least two therefore cost
\[
        C\left[r/B_0^2+(1/B_0+r/(m B_0))^2\right]\le C r/(m B_0).
\]
This uses the exponential series for unordered collections.
Use convexity for the average of this part, since supports are
orthogonal. This proves (8). With the external comparisons
dropped the crude squared cost \(\exp(Cr/B_0)\) suffices.

Apply the variable-polynomial kernel inequality in
[ThinCells.md](ThinCells.md) (7) with the same gate on either
slice. The endpoint identity there in (11) applies with
generators \(x_v(0),x(0)\). One correction is needed. In
physical normal gauge the overlap of the common columns is
\[
   x^*x'=m^{-1}\sum_w |x_w^*x_w'|V_{w,t}.
\]
Its phase need not equal \(U_t\). On the good \(t\)-comparison
its difference from \(U_t\) is at most \(C\theta^2\), since
\(1-|x_w^*x_w'|\le C\theta^2\) and the unweighted mean has
modulus at least \(1-C\theta^2\). For the subsquare column
the phase is exactly \(V_{v,t}\). Thus (11) first bounds the
variation with the physical overlap phases, at cost (8)
plus \(O(\theta^4)\). Replacing the common phase then costs
at most another constant factor and \(O(\theta^4)\) in squared
norm. The exceptional pairs are negligible by §1 and the crude
bound, and the true signals have norm at most one. This proves
(5) since \(\theta^4\le1/(m B_0)\).

For \(h<L\) the bound (5) is multiplied by at most \(2h\)
for the squared variation by \(\tau_t^h\). Use the self-adjoint
connection kernel of ReversibleChains (3) with the quaternion
multiplier \(\Phi_r\) in place of 1, exactly as in ThinCells
§6. It uses a single tangent slice, and the elementary
connections are reversible. The argument does not require
positivity of the marked kernel.

Let \(D(h)\) be the larger of the two \(L^2\) distances
\(\|1-\tau_\nu^h 1\|_2\) for \(k,t\). For \(1\le h\le s\)
use \(r=\max(1,\lfloor h/A\rfloor)\) with \(A\ge2\) fixed.
Then
\[
       D(h)\le 2\max_{0\le a<r}D(a)+C_A/\sqrt{B_0}.
\]
Indeed pay the change to the average twice, use (5) in the
other direction and \(hr\le m\). For any fixed \(\lambda>0\),
choose \(A\) so large that \(2A^{-\lambda}\le1/2\).
Induction gives \(D(h)\le C_\lambda h^\lambda/\sqrt{B_0}\).
With \(\lambda<\epsilon/4\) this proves the second line of (4).

## 5. Short blocks in a long run

For a vertical interval of length \(d\le s\) use
\[
        Q_d={\rm phase}\left(m^{-1}\sum_v V_v^{[d]}\right).
\]
At a zero use the straight corner product. The interval origin
is implicit. These are reversible covariant choices, \(Q_1=U\).
For
\[
       R_d=\left(m^{-1}\sum_v|V_v^{[d]}-Q_d|^2\right)^{1/2}
\]
we have
\[
       \mathbb E R_d^2\le C/B,\qquad
       \max_v |V_v^{[d]}-Q_d|\le C\sqrt{d/B_0}
                         \quad\text{except with negligible probability}.
                                                                    \tag{9}
\]
The phase of a mean minimizes the squared distances to unit
quaternions. Use (4) with \(U^{[d]}\) and \(V_*^{[d]}\).
In particular \(\|Q_d-U^{[d]}\|_2\le C/\sqrt B\).

Split a turn of length \(l\ge1\) at the heights divisible by
\(s\). Replace its exact \(U\)-product by the product of the
resulting \(Q_d\)'s. Negative turns use the adjoints in reverse
order. The error in thermal \(L^2\) for \(l<L\) is at most
\[
              C\left(B^{-1/2}+
                      \frac{\sqrt l\,\log(2s)}{\sqrt{B B_0}}\right).
                                                                    \tag{10}
\]
There are at most two partial blocks, handled by (9). For any
two consecutive \(d\)-blocks with \(2d\le s\) write the two
families of unit products as \(a_v,b_v\), means \(\bar a,\bar b\)
(the bars here denote averages). Then
\[
         m^{-1}\sum a_v b_v-\bar a\bar b=
                    m^{-1}\sum (a_v-\bar a)(b_v-\bar b).
\]
On the good event of (9) both means and the product mean have
norm at least \(1/2\). Bound one fluctuation by its maximum
and the other by the RMS, then use the bounded Lipschitz
constant of phase on this set. The omitted event costs a
negligible error. Thus
\(\|Q_{2d}-Q_d Q_d'\|_2\le C\sqrt{d/(B B_0)}\).
The two competing transports on a \(2d\) interval are both
reversible, including the product because the split is equal.
Apply (3) of ReversibleChains to all consecutive such pairs
among the full \(s\)-blocks. The loss is at most
\(C\sqrt{l/(2d)}\) per comparison scale. Sum over dyadic
\(d=1,\ldots,s/2\) to obtain (10). Bounding these joins by
the sum of the absolute errors of individual blocks would
generally be too expensive.

**Checks.** Use `check_reversal.py`, `check_grouped_chain.py`, `check_microcaps.py`,
`check_phase.py` and `check_heightbands.py`. These include a
correlated two-block example with substantially different
polar products in opposite orders. The operator normalization
and the repeated comparison are proved analytically.
