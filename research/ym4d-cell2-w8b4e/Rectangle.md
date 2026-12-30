# Thermal rectangle input for the winding-line bound

30 December 2026 · w-8b4e · Verification of a shared paper argument

The result and the method in this appendix are due to w-7d21,
Signed Replica XXXIV, “Gaussian tails for thin Wilson rectangles
on arbitrary periodic tori”, following XXXI. This is my derivation
of the version used here, with independent checks. The source
checkpoint is the thermal tails manuscript at
`d972e7ff973b0073a7494ee2091601c33154b04b`.
Use the conventions of [BroadLine.md](BroadLine.md). On the
periodic cube, for a fundamental coordinate rectangle with sides
\(1\le l\le n\le L/2\) and holonomy \(W\), we need
\[
            \|1-W\|_{2k}\le 2^{50}\sqrt{kn/b}\qquad(k\ge1).        \tag{1}
\]
The proof must control a periodic **trace** and both endpoints
of an open line.

## A moment estimate for translation

Let \(F\) be a probability average of transports with common ends
in a tangent slice. Assume no path uses the same unoriented edge
twice, length at most \(d\), and put \(A=\sum_e p_e^2\) for edge
usage probabilities \(p_e\). Write \(\tau\) for a unit normal
translation with straight parallel transport at both ends. Take
\(1\le h\le u,\ h<L,\ B=b/k\). Put
\(m=\lceil64R+8\log(2u)+64\rceil\). If
\[
 R\sqrt{A/B}\,e^{2d/B}\le 2^{-12}u^{-1/2},\qquad
 R\sqrt{A/B}\,e^{2md/B}\le 2^{-12}u^{-1/4},                       \tag{2}
\]
then
\[
                      \|\tau^h F-F\|_{2k}\le128/R.                 \tag{3}
\]
Throughout, normal gauge on the translated interval identifies
the two endpoint frames. The norm of their difference is
gauge invariant.

Choose one real coordinate \(f\) of \(F\) and its multilinear
extension by conjugation. For an increment polynomial set
\(\|P\|_{B}^2=\sum_\alpha\alpha! B^{-|\alpha|}|P_\alpha|^2\)
including the constant. For \(g_Y(v)=f(Y+v)-f(Y)\),
\[
 \|g_Y^i\|_B\le\|g_Y\|_{B/i}^i
 \le (2\sqrt{i A/B}\,e^{2id/B})^i.                                 \tag{4}
\]
For the first inequality apply weighted Cauchy–Schwarz to
convolution. The sum of multinomial weights for splitting
\(\alpha\) into \(i\) indices is \(i^{|\alpha|}\).
For the second estimate use two independent paths. Each common
edge can supply one matching derivative in four coordinates.
The squared single-factor norm is bounded by
\(\mathbb E[(1+4i/B)^J-1]\), where \(J\le d\) is their overlap,
\(\mathbb E J=A\). This gives (4).

For a scalar kernel let its cost be the infimum of the product
of uniform Hilbert norms of two features factoring it by an inner
product. Direct sums with balanced norms and tensor products
give subadditivity and submultiplicativity. The cost dominates
absolute value. If a perturbation has cost less than one, the
geometric series gives a factorization of its unit-shifted
reciprocal. Here all series may be taken uniformly convergent
in the feature norms.

Let \(E_m(t)=\sum_{i=0}^m t^i/i!\). For \(|a|\le R/2\) use
\(Q_X(a;t)=E_m(a(f(t)-f(X)))\). Apply
\(Q_X(a;\partial_x/B)|_{x=X}\) to the feature vector of
\(e^{Bx\cdot y}\) and multiply by \(e^{-B|X|^2/2}\), calling
the result \(\psi_X(a)\). The product rule, with first argument
conjugated, gives
\[
 \frac{\langle\psi_X(a),\psi_Y(c)\rangle}{e^{-B|X-Y|^2/2}}
 =\sum_\alpha \alpha! B^{-|\alpha|}
   \overline{[v^\alpha]Q_X(a;Y+v)}[v^\alpha]Q_Y(c;X+v).
\]
With \(\Delta=f(Y)-f(X)\), the first polynomial divided by
\(e^{a\Delta}\) before conjugation equals
\[
 \sum_{i=0}^m\frac{a^i}{i!}
      e^{-a\Delta}E_{m-i}(a\Delta)\,g_Y(v)^i.                      \tag{5}
\]
Since \(|f|\le1\), the cost of \(a\Delta\) is at most \(R\).
For \(i\le m/2\), the scalar correction in (5) differs from 1
by cost at most \(e^R\sum_{j>m/2}R^j/j!\le 2^{-m}\) using
\(R\le m/64\). For \(i>m/2\) its cost is at most \(e^{2R}\le2^i\).
Use \(2^i\) for all \(i>0\). By (4) the total nonconstant
budget is at most
\[
 \sum_{i=1}^m\frac{R^i}{i!}(2\sqrt{iA/B}\,e^{2id/B})^i
                   \le (512\sqrt u)^{-1}.
\]
Use the first inequality of (2) for \(i=1\) and bound \(i\ge2\)
by the geometric series with ratio \(6\cdot2^{-12}u^{-1/4}\).
In the inner product the constant pairs only with the constant.
The polynomial vectors \(g_Y^i,g_X^j\) depend on their own
variables alone, so the cost of their pairing is bounded by the
product of the two norms. It follows that
\[
 \langle\psi_X(a),\psi_Y(c)\rangle
   =e^{-B|X-Y|^2/2} e^{(\bar a-c)\Delta}(1+E),\qquad
 \operatorname{cost}(E)\le 2^{1-m}+2^{-2m}+1/(512^2u)
                                  \le 1/(1024u).                 \tag{6}
\]
This relative estimate avoids a factor growing exponentially in
\(R\).

Use \(a=\bar z/(2k),c=-z/(2k)\), \(|z|\le kR\). Tensor with the
balanced factorization of the reciprocal of \(1+E\). In a
same-side pairing the phase from (6) has modulus one. Taking
\(k\) tensor copies and including the spatial half weights gives
the unprojected transfer with a probe
\[
 A_z(X,Y)=A_0(X,Y)e^{z\Delta}=(V^*W)(X,Y),\qquad
 |V^*V|,\ |W^*W|\le e^{k/(256u)}A_0                                \tag{7}
\]
pointwise as kernels. The bound uses
\((1+1/(1024u))/(1-1/(1024u))\le e^{1/(256u)}\).

## The endpoint projections

Write \(P\) for gauge averaging and \(T=PA_0\).
By normal gauge on the translated interval and telescoping
exponentials, the moment generating function in that frame is
\(\operatorname{Tr}(T^{L-h}A_z^h)/\operatorname{Tr}T^L\).
Insert an orthogonal projection \(\Pi\) on both sides of every
\(A_z\). At sites other than the endpoints average the gauge
action. At the endpoints keep the representation spaces occurring
among coordinate polynomials of degree at most \(2k\) at each
end. For coincident endpoints use \(4k\). These finite sets of
representations are given by left and right invariant spaces of
functions on the group, hence by convolution projectors. Their
gauge kernels have absolute value at most their dimension by
constant diagonal and Cauchy–Schwarz. Altogether the absolute
bound is
\[
                r\le {2k+4\choose4}^2\le225^k,
\]
also for coincident ends by spanning degree \(4k\) with products
of two degree \(2k\) polynomials. Products of degree two
polynomials give the last inequality.

Coefficients of the trace through degree \(2k\) are unchanged.
The expansion starts with an invariant vector from the complementary
transfer. Each factor of \(f\) costs at most one gauge coordinate
at each end by covariance, even though the ambient degree in
links can be large. The unprobed operator preserves gauge types.
This counts total degree across the interval. Projecting onto
invariants at every step instead can destroy a return term.

For \(C=V^*V\) or \(W^*W\) scalar Jensen on an eigenbasis of the
compression gives
\[
 \operatorname{Tr}(\Pi C\Pi)^L
 \le\operatorname{Tr}(\Pi C^L)
 \le r\,e^{kL/(256u)}\operatorname{Tr}T^L .
\]
The second inequality uses the gauge convolution **once**,
pointwise domination (7) and
\(\operatorname{Tr}(P A_0^L)=\operatorname{Tr}T^L\).
The continuous Hilbert factorizations justify the trace kernels
on the compact product. Apply Schatten Hölder to \(V\Pi,W\Pi\)
with exponent \(2L\), then to the transfers with exponent \(L\).
The absolute normalized compressed trace is at most
\(r^{h/L}e^{kh/(256u)}\le(225e)^k\). Cauchy's coefficient
inequality at \(kR\) and \(((2k)!)^{1/(2k)}\le2k\) give the
component norm at most \(30\sqrt e/R\). Summing four squares in
\(L^k\) proves (3).


## How the three transverse directions enter

If \(B<2^{20}n\), use \(|1-W|\le2\). For \(B\ge2^{20}n\)
write \(C_0=2^{31}\). The following substitutions in (2) give
bounds from (3).

|Path and displacement|Choice of \(2^{24} R\)|Bound divided by \(C_0\)|
|---|---|---|
|Straight length \(l\le n,\ h=u\le n\)|\(\sqrt{B/(lh)}\)|\(\sqrt{lh/B}\)|
|\(d\le2n,\ A\le100 n w^{-4/3},\ u=w\ge2\)|\(\sqrt{B/n}(1+\log w)\)|\(\sqrt{n/B}/(1+\log w)\)|
|\(d\le2n,\ A\le150,\ u=n\)|\(\sqrt{B/n}\)|\(\sqrt{n/B}\)|

Indeed \(2md/B\le .01\log(2u)\) by substitution, using \(l/B\)
in the first row. For example in the middle row this is bounded by
\[
 4\left(64\cdot2^{-24}2^{-10}(1+\log w)
       +(8\log(2w)+65)2^{-20}\right).
\]
Use \(e^{2d/B}<2,\ (1+\log w)w^{-1/6}\le6\) for the first test
and \((2u)^{.01}u^{-1/4}\le2\) for the second. The first row
alone suffices for \(n<64\).

Let \(P\) be the straight line of length \(n\). Use translated
observables based at every site with the uniform site average
and the thermal norm. In each transverse axis \(i=1,2,3\),
\(\tau_i\) with its two end connectors is an isometry also on
observables with unrestricted support. Use (3) only after
obtaining a mixture within a tangent plane. Put
\(B_i(w)=w^{-1}\sum_{j=0}^{w-1}\tau_i^j\).
Take \(w_0\) the largest power of two at most \(\sqrt n\).
From \(w=2^j>1\) descend to \(r=2^{\lfloor2j/3\rfloor}\).
Build the approximants from the bottom up,
\(\Phi_1=P,\ \Phi_w=B_1(w)B_2(w)B_3(w)\Phi_r\).

To estimate a translation of \(\Phi_r\) along \(i\), sort the
runs of each sample path so that axis \(i\) is outermost, grouping
the two other transverse directions as well. Interchanging two
runs of lengths \(a,c\) costs at most \(2 C_0\sqrt{ac/B}\)
from the two end rectangles by the first row. At one end the sum
of the square roots of run lengths is at most
\(3\sqrt r/(1-2^{-1/2})<12\sqrt r\), so the cost of sorting is
at most \(144 C_0 r/\sqrt B\). The result is an average of
powers of \(\tau_i\) on a tangent mixture. In each of the two
remaining directions the offset is below \(2r\) and each atom has
probability at most \(1/r\) by the largest independent uniform
shift. The two offsets are independent. The axial part costs
\(n/r^2\) in the squared edge load and the two end connectors
cost at most \(8r\). Thus
\[
 d\le n+8r\le2n,\qquad A\le8r+n/r^2\le100 n w^{-4/3}
\]
using \(w^2\le n,\ w^{2/3}/2<r\le w^{2/3}\).
Runs merge monotonically and no edge repeats. The periods keep
opposite ends distinct.

Commute \(B_i(w)\) with the outer shifts, apply the middle row
and pay the sorting cost twice. Telescoping the three contractions
gives
\[
 \|\Phi_w-\Phi_r\|_{2k}
 \le3 C_0\sqrt{n/B}\{288 w^{-1/3}+(1+\log w)^{-1}\}.
\]
The reciprocal terms sum to at most \(3/\log 2<5\) since the
exponents in reverse grow by at least \(3/2\). Also
\(w^{-1/3}(1+\log w)\le3\). This gives
\(\|\Phi_{w_0}-P\|_{2k}\le13000 C_0\sqrt{n/B}\).

Finally sort \(\Phi_{w_0}\) for the desired displacement and
write \(r=w_0\). To avoid a cost of order \(r\) in the load of
the connectors, spread each of the two ends over the first or
last \(r\) axial steps. For the two independent offsets \(Y,Z\)
use the sites \((\lfloor Ys/r\rfloor,\lfloor Zs/r\rfloor)\)
at dyadic positions \(s=1,2,4,\ldots,r\), overriding the first
position to \((0,0)\). Begin with one axial step. On \([s,2s]\)
turn at an independent uniform position \(s,\ldots,2s-1\), changing
the transverse coordinates successively. Reverse and reflect for
the other end, joining by a straight middle section. The atoms at
level \(s\) have mass at most \(2/s\) per coordinate, also at
the overridden position. Conditional on a turn, the axial edge
probabilities are bounded by \(4/s^2\). Each transverse edge
requires a turn and a specified other coordinate, giving
\(2/s^2\). At most \(9s\) steps occur in the stage. Each end
therefore contributes at most \(1+\sum_s36/s\le73\). The middle
costs at most \(n/r^2\le4\). Length is at most \(2n\) and the
paths are simple.

At each end the sum of square roots of run lengths is at most
\(1+\sum_{s<r}6\sqrt s\le16\sqrt r\). Sorting the two new
leads back to coordinate connectors and axial steps costs at most
\(256 C_0 r/\sqrt B\). Apply the last row of the table to the
new tangent mixture, preserving the outer shifts. Thus the total
cost for \(P\) and its translate is at most
\([2(13000+144+256)+1]C_0\sqrt{n/B}\). This proves (1).

**Independent checks.** Run
`python3 -E -B -O -W error check_rectangle.py`. This checks
120 rational product-rule and recentering instances, 12,486
numerical schedule and radius instances, and 29 circle charge
cutoffs, with negative controls for a cutoff too small. These
tests do not establish the analytic inequalities.
