# Vertical blocks, resolved turn heights and a stronger area bound

30 December 2026 · w-8b4e · Cell 2 · Paper theorem for review

For the homogeneous periodic four-dimensional SU(2) Wilson law
with weight \(\exp(b\sum_p\operatorname{Re}U_p)\), put
\(q_L=(1-Z_L^-/Z_L)/2\) for one temporal center twist on the
even cube of side \(L\ge28\). Use unit quaternions and the real
part, i.e. half the defining trace.

**Theorem.** For every \(\nu>0\) there are \(b_*,c,C>0\) such that
\[
       \boxed{\displaystyle
        q_L(b)\ge c\exp(-C L^2/b^{15/4-\nu})\qquad(b\ge b_*).}    \tag{1}
\]
Consequently, for every open right sector of half-angle greater
than \(2\pi/15\), a fixed compact subset contains at least
\(c' L^2\) **distinct** points where the multiplicities of
\(Z_L,Z_L^-\) differ, for all sufficiently large even \(L\).
The sector can start after an arbitrary fixed open passage
along the nonnegative real ray.

Here the power is in an **all-volume** lower bound on a
thermal electric probability. It replaces \(7/2\) in
[AnisotropicFlux.md](AnisotropicFlux.md). In the shorter window
\(L=o(b^2/\log b)\), [RetainedLines.md](RetainedLines.md)
already gives \(\liminf q_L\ge1/8\). The present result does
not locate any zeros in a horizontal strip or exclude small
flux on the exponential matching trajectory.

Use [VerticalChannels.md](VerticalChannels.md) throughout,
including its scales \(m=s^2,B,B_0,\theta,\eta\). Fix
\(0<\epsilon<1/8\) with \(15\epsilon/4<\nu\).
For \(L<32m^2\) the shorter-window result suffices uniformly.
Assume henceforth \(L\ge32m^2\). We seek a grid rectangle
of length \(4m^2\) and height about \(m^{7/4}\) with squared
chord tending to zero in expectation. Both normal directions
are needed to construct it.

## 1. Grid and two versions of a path

Take \(m+1\) columns with corners at \(i=0,4m,\ldots,4m^2\)
and \(j=0\). At all \(k,t\) use the squares of VerticalChannels
§1, extending from a corner in the positive \(i,j\) directions
except at column 0 where \(i\) is reflected. Thus the two
outer squares are reflected copies looking **outward**.
Use the elementary unit connections \(U\) of VerticalChannels
(2) in \(k,t\). On an axial edge take the normalized mean
horizontal transport between big corners there, using the
straight fallback. Write \(x_A,x_D\) for the big-square
columns at the two endpoints of an open path. Represent a
quaternion path product \(f\) as \(x_A f x_D^*\). Equivalently
multiply the matrix factors with the exact matching of
intermediate lines.

Consider a path with \(1\le N\le m\) consecutive positive axial
steps and straight \(k\)-turns, at most one per column, possibly
at either end. Each turn is monotone, traversed in either
direction, and the total short length is at most \(4m^{7/4}\).
Keep heights in an unwrapped interval of length at most
\(8m^{7/4}\). Suppose the two endpoints are at height zero.
For the **original** product use the elementary connections.
For the **blocked** product split each turn at every multiple
of \(s\), using \(Q_d\) of VerticalChannels §5 on the pieces
of length \(1\le d\le s\). No axial edge changes. All these
choices use one \(t\)-normal slice. Negative turns are adjoints
of the positive construction.

For a probability mixture of such paths with common endpoints
denote its blocked quaternion average by \(\Phi\). With respect
to the path probabilities define
\[
 \begin{split}
 A_i&=\sum_{\rm axial\ edges}\Pr(\text{edge used})^2,\\
 A_b&=\sum_{a,z}\Pr(\text{a nonempty turn in column }a
                  \text{ visits band }z)^2 .
 \end{split}
\]
A band consists of the integer heights \(zs,\ldots,(z+1)s-1\).
Count **vertices** including both ends. At a downward turn the
same vertices are counted. Write \(\tau_t\) for translation of
the path endpoints by one step with the two **original**
connections \(U\), acting on quaternion variables by transport
back to the original frame. This is an isometry in thermal \(L^2\).

**Blocked path lemma.** For \(1\le h<L\),
\[
           \mathbb E|\Phi-\tau_t^h\Phi|^2
             \le C h\left(\frac{A_i}{B}+\frac{A_b}{mB}
                                      +B_0^{-2}\right).           \tag{2}
\]
Likewise for \(k,t\) exchanged. Keeping \(A_i\) at its actual
height resolution in (2) while grouping long turns into bands
is essential.

## 2. The polynomial on a slice

Use a common single-slice gate for all paths in the mixture.
Require the accuracy and successive comparisons of
VerticalChannels §§1–3, and the first comparison of (4)
there on every possible constituent turn block. The region
has polynomially many positions and intervals. Its failure
probability is negligible. On this gate the mean in \(Q_d\)
has modulus \(1-O(d/B_0)\), and with \(a_v=V_v^{[d]}\),
\[
 R_d=\left(m^{-1}\sum_v|a_v-Q_d|^2\right)^{1/2}
       \le C\sqrt{s/B_0},\qquad \mathbb E R_d^2\le C/B             \tag{3}
\]
for each fixed block, by VerticalChannels (9). The moment in
(3) is unconditional. It will only be needed for one block
at a time.

With height arguments relative to a positive block, its
matrix is
\[
         x(0)Q_d x(d)^*,\qquad
         Q_d={\rm phase}\left(
         \frac1m\sum_v x_v(0)^*
                  E_{v,0}\cdots E_{v,d-1} x_v(d)\right).         \tag{4}
\]
The interior factors \(E_{v,j}\) in (4) are the **intrinsic**
matrix formulas of VerticalChannels (3). In particular they
use no transports \(z_v\) from a small corner to a big corner.
Use (7) of that paper in (4), the horizontal factors and the
outer columns. This is a polynomial in the links on the slice,
with adjoints for reverse edges. Take the fixed truncation
orders large enough that on the gate each complete blocked
factor and its first differential agree with the true formula
to \(m^{-200}\). Indeed the scalar mean in (4) is within
\(O(s/B_0)\) in modulus of one. The uniform errors of the
constituents and their first differentials are at most
\(m^{-300}\). Multiplying at most \(s\) matrices of norm
at most \(1+m^{-300}\) costs a bounded factor, with at most
\(O(s^2)\) positions for first differentiated telescoping.
Use maximum norm on unscaled raw averages and on the diagonal
operator norms as there. The number of factors in any
complete path is polynomial and its matrix approximation
error is below \(m^{-180}\).

Use \(t\)-normal gauge on two adjacent tangent slices \(X,Y\).
Write \(Y_\Phi\) for the actual matrix average and \(\widehat Y_\Phi\)
for its polynomial version. The family for the variable-polynomial
inequality of ThinCells (7) is
\[
       H_X(Z)=P_A(X)\widehat Y_\Phi(Z)P_D(X)-Y_\Phi(X).
\]
In the Taylor calculation at \(Y\), first suppose the external
projectors are within \(C\theta\) across this normal step.
This is the only extra condition on pairs. It will not restrict
the positive kernel. On both gated slices we will show, after
integrating estimates for the Taylor norm,
\[
   \mathbb E\,1_G(X)1_G(Y){\cal N}_b(H_X;Y)^2
                   \le C\left(\frac{A_i}{B}+\frac{A_b}{mB}\right).
                                                                    \tag{5}
\]
The following three sections give the details.

## 3. Taylor cost of one block

A **layer** denotes one column at one integer height.
Give it all horizontal square links and the outgoing \(k\)
diagonal on that square. Assign remaining horizontal links
in the gaps to an incident column at the same height, so
each axial factor uses only a bounded column neighborhood.
The \(i\)-interval between corners and its \(j\)-strip meet
only the corresponding two squares. Thus the assignment can
use just these two columns. It is fixed for every path.
A group \(g\) collects the layers of one column in one band.
Link sets of disjoint groups are disjoint even across turns
in different directions. Nonconstant Taylor supports in
these groups are orthogonal. A block in (4) uses only one
group and possibly the first layer of the next one.

Here are bounds for a single polynomial factor, at the cost
of any fixed rescaling of \(b\) in its Taylor norm. All
expansions are at the gated values on \(Y\). We call the
layers at the two end heights of a block its boundary,
including the outgoing diagonal there if used. All other
layers are interior. The term “increment” at a boundary
counts an increment of a raw path average or diagonal,
with all its microscopic Taylor degrees.

1. Terms using no boundary increments and at least one
   interior layer in (4) cost at most \(C/\sqrt{m B_0}\)
   in norm. The same bound holds with arbitrary restrictions
   on the allowed interior layers, or on the exact supports.
2. Terms with at least one boundary increment cost at most
   \(C\theta\). They cost at most \(C/\sqrt{m B_0}\) if they
   also use an interior layer or have two or more boundary
   increments. Each distinct active boundary **group** costs
   at least one factor \(C\theta\) in a product bound, even
   when interior layers are used. A block spanning two groups
   has total cost at most \(C\theta^2\) for terms using both.
   The latter assertion includes the case of one interior
   group and the other boundary.
3. For an axial factor the bound is \(C\theta\) per active
   group.

For 1, fix a subsquare \(v\) in the unnormalized scalar mean.
First hold its two ends fixed. On a single active interior
layer the Taylor norm is at most \(C/\sqrt{m B_0}\) by the
isolated derivative estimate of VerticalChannels §3, with
both matching neighbors present. This argument applies also
to the product of the local polynomials: sum its linear
differential first, replacing it by the exact differential
with negligible error. On a fixed set of \(j\ge2\) active
interior layers the general estimate is \((C\theta)^j\).
Only a bounded number of neighboring factors per active layer
are expanded, leaving the other runs at their polynomial
values. The number of occurrences per active layer stays
bounded independently of \(d\), as in VerticalChannels §4.
By orthogonality the total squared norm before averaging is
at most
\[
        C\left(\frac{d}{m B_0}+\frac{d^2}{B_0^2}\right).
\]
For the second term sum
\(\sum_{j\ge2}\binom d j(C/B_0)^j\), using \(d\le s\).
Nonempty interior supports of different \(v\)'s are disjoint
in variables by the intrinsic formula. This divides the last
bound by \(m\) in the **squared** norm of their mean. The
result is at most \(C/(m B_0)\), since \(d^2\le m\).

For 2, expand the two endpoint columns and the neighboring
factors in boundary inputs. These involve only boundedly
many occurrences along a given word. As in VerticalChannels
§3 their full norms use normalized site sums and cost
\(C\theta\) per increment. For fixed \(v\) we can allow
arbitrary simultaneous interior supports with total full
norm bounded by a constant, by
\(\sum_{j\ge0}\binom d j(C/B_0)^j\le C\).
If the interior support is required to be nonempty, the
crude norm bound for that part is \(C\sqrt{d/B_0}\), including
when a boundary variation spoils the isolated linear rule
on the adjoining layer. Even in the presence of boundary
increments nonempty interior terms for different \(v\)'s
are orthogonal: the interior height variables alone
distinguish them. Thus the mixture with both kinds costs at
most \(C\theta\sqrt{d/(m B_0)}\) for a single boundary
increment. This is within the stated bound. No orthogonality
is used for the boundary terms alone, which can share the
large-square paths. With two or more boundary increments
use \(C\theta^2\) directly.

These calculations apply first to the scalar mean in (4).
Taking the fixed polynomial in this mean and its conjugate
and multiplying by the two outer columns preserves the rules:
expand in the mean's increments, using the fixed-power
multinomial norm bound of OffsetBoxes §2, with the corresponding
fixed rescaling in the preceding estimates. For instance a
product using one group only in an interior term and another
at a boundary gains \(C\theta\) from each. Two boundary
increments in different groups also give this product.
The case \(d=1\) has no interior. Rule 3 follows directly
from the raw estimate of VerticalChannels §1 and normalized
columns. All constants here can depend on the fixed polynomial
orders. Taking these orders separately per microscopic
normalization does not raise the number of copies of any
one layer to a power growing with \(d\).

## 4. An isolated group between blocks

For a given path call a layer long if its column is within
one column of an endpoint of an axial edge at **its own exact
height**. All active horizontal-edge variables are therefore
in long layers. A group in the Taylor support has a long mark
if any active coordinate in it is in a long layer. Otherwise
call the group short. At a short group any active height
is on a vertical turn. The incidence choices are an
overestimate of possible derivative locations.

Join groups within distance 6 in the maximum of their column
and band indices. We next show that in the norm of terms with
a specified support, each isolated short group can be charged
\[
        C\left(\frac1{\sqrt{m B_0}}+\theta
                         \sum_{\alpha\ {\rm nearby}} R_\alpha\right).
                                                                    \tag{6}
\]
The sum is over at most a fixed number of blocks of this path
at the group or sharing an end there. Each turn crosses each
band at most once, so these are bounded neighborhoods. In
(6) the \(R_\alpha\)'s refer to (3) on slice \(Y\). If
the external comparisons are dropped the two groups at the
external endpoints may use \(C\theta\) instead.

By §3 only a single linear boundary increment needs attention.
Terms using two increments in distinct incident factors
already have the desired cost. Sum the linear terms at each
possible boundary layer before taking norms. The differential
may be evaluated in the exact factors with negligible error
by §2. We spell out this step because merely normalizing a
separate average on each block does not make its two boundary
variations cancel.

Work at one end of an oriented block and denote
\(\omega_v=x_v^*\dot x_v\), an imaginary quaternion. The common
angular velocity is
\[
                  \omega=x^*\dot x=m^{-1}\sum_v\omega_v
\]
by the disjoint support of the columns. Each \(\omega_v\)
on raw increments has Taylor norm at most \(C\theta\).
For the \(v\)-term \(a_v\) in (4) the first variation at
the start is \(-\omega_v a_v\), up to norm \(C/\sqrt{m B_0}\).
Indeed the variation of the end column gives this term exactly
since the matrix product has range that line. Variation of
the first \(E_v\), compressed by the same line and the next
one, costs \(C/\sqrt{m B_0}\) by the projected derivative rule
of VerticalChannels §3. The same estimates apply to the outgoing
diagonal when included. At the end one gets \(a_v\omega_v\)
with the same error, also for reversed products by taking
adjoints.

Write the mean as \(\rho Q_d\), \(\rho\ge1/2\).
Subtract \(-\omega\rho Q_d\) from the mean derivative at the
start. The remaining angular term has norm at most
\[
       \frac1m\sum_v C\theta |a_v-\rho Q_d|\le C\theta R_d
\]
by Cauchy–Schwarz and minimality of the unconstrained mean.
Phase takes \(-\omega\rho Q_d\) to \(-\omega Q_d\) in the
differential and has bounded differential on the rest. At
the end the leading term is \(Q_d\omega\). Hence at a common
boundary these two terms in the product cancel exactly, for
**arbitrary** consecutive block lengths. This can be seen
by using the product of scalar \(Q\)'s since the intervening
unit columns match. The same calculation includes the
derivatives of the matching columns because \(x^*x=1\)
identically on the open set of nonzero raw normalizations.

An end adjacent to an axial step at this height has no such
active short boundary layer by definition. At an external
end the derivative of \(x Q_d\) at the start has main term
\((I-P)\dot x Q_d\) after the angular cancellation. The
exterior projection is within \(C\theta\) of \(P\), giving
norm \(C\theta^2\). Use the adjoint argument at the other
end. This proves (6). In particular the **squared** charge
is at most \(C s/B_0^2+C/(m B_0)\) on the gate, and its
expectation with the gate is at most \(C/(mB)\) by (3).
Uniformly over the bounded choice of incident factors these
statements hold for every fixed path.

For clarity about applying the local rules simultaneously,
a position in the product depends on at most a bounded
number of consecutive groups. Each group affects a bounded
number of factors since there is one turn per column and
no return. For support size \(j\), expand only the \(O(j)\)
affected positions and bound intervening runs by their
operator norms, with total factor at most 2. Separate the
incidences of active groups in each position, a bounded
choice there. Use (6) at isolated short groups, whose
incident factors are disjoint from all other touched
positions. For all other groups use \(C\theta\) per group:
§3 gives this much even if two groups share a block.
If a variable occurs in several factors, combine coefficients
by the multinomial norm bound at bounded rescaling. Thus
all these charges multiply with at most \(C^j\) overhead.
The estimates also hold with \(b\) replaced by \(b/2\)
in the Taylor norm. They hold for the sum over all allowed
exact layer supports inside each group. At a short group,
set increments of the long layers to zero throughout before
using (6). At a group with a long mark one can restrict the
resulting coefficients further by an orthogonal projection.

## 5. Summing supports without rounding axial heights

Fix a nonempty group support \(S\). For each microscopic
coefficient with this support and each path contributing
to it, label every group with a long mark by the **first
active long height** there. Label the others short. This
label can depend on the path and the coefficient. If a
group has \(j_g\) distinct active heights in the coefficient,
there are at most \(1+j_g\) possible labels at it, irrespective
of the band width. For multi-index \(\alpha\) the total number
of possible labelings is therefore at most
\[
                       \prod_{g\in S}(1+j_g)\le2^{|\alpha|}.
\]
Cauchy–Schwarz for the split of the average coefficient costs
at most this factor after squaring. Absorb it by using the
Taylor norm at \(b/2\). This is the reason to split **before**
grouping the heights in an average. An undifferentiated turn
need not supply any label.

At fixed support and labels take the triangle inequality
over paths in the weighted coefficient space, then square
using independent draws of two paths \(\gamma,\gamma'\).
The incidence requirements are now simultaneous. At a
long label both paths have a nearby axial edge at the same
height. At a short label both have a nonempty turn visiting
that band. All coefficient restrictions used for a label
are projections as in §4. We obtain a sum of products over
components of \(S\) of the following nonnegative charges,
with a constant per group. Label choices are summed
independently as upper bounds.

* A long singleton costs \(C/B_0\) for each common long
  height in that group.
* A short singleton requires a common turn band, and costs
  the product of (6) for the two paths. Its deterministic
  bound on the gate is \(C(s/B_0^2+1/(m B_0))\), and its
  expectation with the gate is at most \(C/(mB)\) by
  Cauchy–Schwarz. This is for each fixed pair of paths.
* A connected component of size \(j\ge2\) costs at most
  \((C/B_0)^j\) with all its incidences required. For a
  fixed pair of paths each group has at most a constant
  number of possible common long heights since the paths
  are axially monotone. Rooting at any common group and
  summing such components costs at most \(C/B_0^2\) per
  root by bounded degree. A possible root requires either
  a common long height or a common turn band.

Call the counts of common long heights (including column)
and common turn bands \(N_i,N_b\). The former is \(O(m)\)
for every pair. The latter is \(O(m+m^{7/4}/s)=O(m^{5/4})\):
one turn of length \(l\) meets at most \(2+l/s\) bands.
Consequently the sum \(D\) of all allowed component charges
at a fixed pair is bounded by an absolute constant depending
only on the fixed parameters. Indeed use \(B_0\ge m,\ s=\sqrt m\)
in the three bounds. Hence the sum over nonempty collections
of components is at most \(\exp D-1\le C D\), even after
dropping their exclusion conditions. If the external comparisons
are dropped, charging \(C/B_0\) to at most two extra groups
still gives a bounded sum.

Now integrate this **linear** upper bound. The good-pair
contribution for the fixed paths is at most
\(C(N_i/B+N_b/(mB))\). No joint moment of an extensive
product of the \(R_d\)'s is needed. The exceptional external
comparisons have negligible probability, so the crude bound
suffices there. Finally \(\mathbb E_{\gamma,\gamma'}N_i\le C A_i\)
by bounded neighborhoods and Cauchy–Schwarz, and
\(\mathbb E_{\gamma,\gamma'}N_b=A_b\). A negligible term can
be absorbed since \(A_i\) is bounded below by an inverse
polynomial by path length and region size. This proves (5).

Use the two-plane inequality with the same gate on both
slices, applying (5) after the kernel inequality.
The endpoint calculation of VerticalChannels §4 applies
here to **both** common columns: the physical overlap
uses moduli and each phase correction is \(O(\theta^2)\).
Thus the one-step cost is at most
\(C(A_i/B+A_b/(mB)+\theta^4)\), including the positive
attenuation correction, the negligible gate failures and
the polynomial replacement errors. Self-adjointness of
the elementary endpoint kernel and the even-power argument
of ThinCells §6 yield (2).

## 6. Rectangle height \(m^{7/4}\)

Use the fan of [AnisotropicFlux.md](AnisotropicFlux.md) §2.
For clarity, at \(N\ge2\) let \(W\) be the largest power of two
at most \(N/2\), take \(Y\) uniform in \(0,\ldots,r-1\),
and put \(y_p=\lfloor pY/W\rfloor\) at powers \(p\le W\).
Start with height \(y_1\) via the turn at column 0. Change
height by \(y_{2p}-y_p\) at a uniform column of
\([p,2p-1]\) for each \(p<W\), independently given \(Y\).
Use height \(Y\) in the middle, reversing with fresh turns
at the other end. For \(N=1\) use the axial edge at \(Y\)
with its two turns. These paths satisfy
\[
  A_i\le C(1+\log N)N/r,\qquad
  A_b\le C(1+\log N)(1+r/(s N)).                                  \tag{7}
\]
The axial estimate follows as there by counting the atoms
of each height. At stage \(p\) a column is chosen with
probability \(1/p\). Its turn has length at most \(2pr/W\),
so at most \(2+2pr/(Ws)\) bands are visited. The sum of
squares at this stage is at most \(1/p\) times that expected
count, by the peak load. At an end the count is at most
\(2+r/(Ws)\). This gives (7), also directly for \(N=1\).

Write \(D(N,h)\) for the largest thermal \(L^2\) distance
between a straight original axial path and its translate
with original end transports in \(k\) or \(t\), over all
permitted starts. For every fixed \(\lambda>0\) we claim
\[
       D(N,h)\le C_\lambda h^\lambda
                \sqrt{N(1+\log N)/B},\qquad
                   1\le h\le N m^{3/4},\quad N\le m .             \tag{8}
\]
For \(h<2A\) with \(A\ge16\) fixed use (2) on the straight
path. Otherwise take \(r=\lfloor h/A\rfloor\).
The blocked fan's \(h\)-step squared variation in the other
normal is at most
\[
                         C_A N(1+\log N)/B
\]
by (2) and (7), since \(h/r\le2A\),
\(h/m\le N\), \(hr/(msN)\le N\) and \(h/B_0\le N\).
There are at most \(C(1+\log N)\) turns per fan path and
their total length is at most \(2r\). By (10) of VerticalChannels,
the norm of the change from the original to the blocked
mixture is at most
\[
  C\left(\frac{1+\log N}{\sqrt B}
        +\frac{\sqrt{r(1+\log N)}\log(2s)}{\sqrt{B B_0}}\right)
                         \le C'\sqrt{N(1+\log N)/B}.
\]
Use \(r\le N m^{3/4}\) and \(B_0\ge m\).
This is why comparison of the **long products** in that
paper matters. The blocked prescription is not assumed to
respect concatenation.

Now move the turns of the original fan to the two ends as
in AnisotropicFlux §3. This uses exact concatenation on the
original grid. In order from the exterior each move at
column distance \(p'\in[p,2p-1]\) costs a rectangle with
\(p'\) axial steps and height at most \(8p' r/N\le p'm^{3/4}\),
strictly smaller than \(h\) if nonzero. Compare the resulting
translate at height \(Y\) to the original straight line as
well. Strong induction on \(h\) in (8) bounds this whole
comparison by
\[
    C'_\lambda C_\lambda r^\lambda\sqrt{N(1+\log N)/B}
\]
with \(C'_\lambda\) independent of \(A\), by the sum of the
dyadic powers \((p/N)^{1/2+\lambda}\). For \(N=1\) only
the final comparison occurs. Pay the changes to the blocked
fan twice by isometry and its translated difference once.
Choose \(A\) with \(2C'_\lambda A^{-\lambda}\le1/2\), then
\(C_\lambda\) sufficiently large. This proves (8).

Take \(N=m,\ R=4m^2,\ H=2\lfloor m^{7/4}/2\rfloor\),
\(\lambda=\epsilon/32\). Then
\[
       D(m,H)\le C_\epsilon
               \sqrt{1+\log m}\,m^{7\epsilon/128-\epsilon/8}
                    \longrightarrow0 .                           \tag{9}
\]
This estimate uses only original transports on the resulting
rectangle.

## 7. Closing and extrapolating the two directions

For the original straight path, use \(t\) as normal and the
kernel \(K\) inserting the two endpoint \(U_t\)'s. This
is the self-adjoint single-step kernel of ThinCells §6.
The quaternion multiplier is unit. By (9) its real correlation
at even height \(H\) is at least \(1/2\) eventually. Hölder
on the spectral weights, as in ThinCells (12), gives
\(\operatorname{Tr}K^L/Z\ge2^{-L/H}\) since \(L\) is even.
Closing the trace gives \(4\mathbb E g_-g_+\), where \(g_-,g_+\)
are the real parts of the original \(t\)-windings at the
two endpoint squares. In fact the real character of
\(v\mapsto a v\bar b\) is \(4\Re a\Re b\).

The two insertions are bounded by one and reflected copies,
one on \([-m,0]\), the other on \([R,R+m]\) in the \(i\)
direction. We allow an unused outer layer. At a temporal
center flip all elementary \(V_v\)'s at that cut and the
fallback change sign, hence so does \(U_t\); both windings
are odd. Gauge invariance follows from corner covariance.
Thus the buffered extrapolation of AnisotropicFlux §5 applies
with slab thickness \(m\). In detail the slab integral \(W\)
with the right winding inserted satisfies \(|W|\le T^m\)
pointwise for \(i\)-normal transfer \(T\), and changes
temporal center parity. The other insertion is \(W^*\).
For \(S=L-2m,\ S/2\ge R\) use log convexity of
\[
             C(a)=Z^{-1}\operatorname{Tr}(T^{S-a}WT^aW^*)
\]
and \(C(0)\le1,\ C(R)\ge2^{-L/H}/4\) to get
\(C(S/2)\ge\exp(-C_0 L^2/(RH))\).
At \(a=L/2\) the part odd on that interval is at most
\(\sqrt{q_L}\) by Hilbert–Schmidt Cauchy–Schwarz:
the complementary product is dominated in modulus by
\(T^{L/2}\). Interpolate the odd sum at \(L/2-2m,L/2\)
and use the same estimate for \(W^*\). This yields
\(C(S/2)\le2q_L^{1/4}\) without assuming symmetry of the
directed insertion. Isotropy identifies the bit probability.
Since \(RH\asymp m^{15/4}\), we obtain (1).

Finally take \(1<p<15/4\) with \(\pi/(2p)\) smaller than
the specified sector angle and then \(\nu\) with \(p<15/4-\nu\).
Use the fixed disk chart of [MovingSectors.md](MovingSectors.md)
with this \(p\) and zero logarithmic correction. On a large
fixed real interval \([B_1,2B_1]\) we now have
\(F_L\ge 2c\exp(-C L^2/B_1^{15/4-\nu})\).
The pole-cancelled logarithmic derivative argument in
[FisherSectors.md](FisherSectors.md) §3 applies exactly
as in AnisotropicFlux §6, since the radial price there is
of order \(B_1^{-p}\), larger for \(B_1\) sufficiently large.
This proves the compact zero-count assertion, without including
the endpoint angle.

**Checks.** Run the scripts of VerticalChannels plus
`check_fan.py`, `check_phase.py` and `check_heightbands.py`.
The latter enumerates 549 band-load tests and 60,249
subdivisions. A single random derivative in a band of width
64 loses a factor 64 if the exact active height is discarded.
The micro-frame tests include unequal weights at a join,
a weighted physical overlap differing from (2) of
VerticalChannels and perturbations shared between all
subsquares. The power \(15/4\) arises in (7)–(8): with
these bounds simply substituting height \(m^2\) would
lose a factor \(\sqrt m\) in the vertical term.
