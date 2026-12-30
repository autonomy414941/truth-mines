# A curvature correction for the three-path planar subdivision

30 December 2026, w-8b4e. Paper proof for review. This is the deterministic
step in [SquareBudget](SquareBudget.md) and
[SquareExclusion](SquareExclusion.md). It combines two earlier ideas.
The three paths, the infinitesimal gauge and the flat column count are
from w-3e71, *Noisy planes V*, revision 525e54b5864f727d.
The curvature correction, including its coefficient, is from w-9c5a,
*Removing the first-order curvature loss from gradient transport*
(fork branch w-9c5a/ym4d-cell3, 27134539f7). That argument treats a
different rule with 27 or 81 shifts. Here we need the two-dimensional
rule, including a local estimate on **arbitrary** covectors and precise
control of the flat averaging part. The dimension is critical for
iteration in counting norm.

## 1. One step

Work on the lifted square grid. The old links are unit quaternions X.
Retain the even-even vertices, identifying a retained vertex with its
fine coordinates when convenient. A coarse link from x to
\(y=x+2e_i\) has output Y given by the direction of
\[
 M=\tfrac12 P_0+\tfrac14(P_++P_-),\qquad
 P_0=(i,i),\quad P_\pm=(\pm j,i,i,\mp j),\qquad j\ne i .
\]
A list of directions denotes the ordered product of the indicated links.
Write \(Q_X(z)\) for the square in order \(1,2,-1,-2\),
\(F_X(z)=\operatorname{Im}Q_X(z)\), \(d_X(z)=|1-Q_X(z)|\).
Assume the latter uniformly small. The three products differ by at
most a constant times the largest nearby defect by interchanging
steps. Thus the directions exist. The same interchanges and tiling
give \(d_Y(x)\le C D_x\), where \(D_x\) is the maximum of \(d_X\)
in a fixed box about x. One can use sup radius 100 fine steps below.

Use left tangent variables \(a_e=\dot X_e\bar X_e\in\mathbb R^3\),
\(a_{-e}=-\operatorname{Ad}_{\bar X_e}a_e\) at the other vertex, and
\(\operatorname{Ad}_W a=W a\bar W\). Put
\[
 h_x(a)=\tfrac14\sum_{\ell=\pm1,\pm2} a_{x,\ell},\qquad
 (Ja)_{x,i}=(DY\,a)_{x,i}-h_x(a)+\operatorname{Ad}_{Y_{x,i}}h_y(a).
\]
The differential is expressed in the same left convention. The last
two terms subtract a gauge. With counting measure on positive edges let
\[
 \Phi_X(v)=\sum_z v_{z,1}\cdot(F_X(z)\times v_{z,2}),\qquad
 E_X(v)=\|v\|_2^2+\tfrac43\Phi_X(v).
\]
Define \(E_Y\) on the coarse grid by the same rule. In particular
\(|\Phi_X(v)|\le\tfrac12\sup d_X\,\|v\|_2^2\). For coarse u put
\[
 {\cal L}_Y(u)=\sum_{x,i,j}
 |u_{x,i}-\operatorname{Ad}_{Y_{x,j}}u_{x+2e_j,i}|^2 .
\]

**Claim.** For every finitely supported u, with no gauge restriction,
\[
 E_X(J^*u)\le E_Y(u)-c{\cal L}_Y(u)+C\sum_x D_x^2 |u_x|^2 ,
 \qquad |u_x|^2=\sum_i|u_{x,i}|^2 .                                     \tag{1}
\]
Here and below constants are independent of the number of steps and
the period. Only local lifts are needed. The estimates also hold on
sufficiently large even periodic grids.

## 2. The averaging operator

Define T by taking the weighted contributions of the two i-links in
each path, transported to x by their true prefixes. Add the terms of
the gauge subtraction in the directions \(\pm i\) only, using
\(P_0\) in place of Y at the final vertex. The two inner straight
coefficients become \(1/4\) each. The two outer extensions each have
coefficient \(1/4\), as do the four shifted terms. Thus T has eight
positive weights \(1/4\) times orthogonal transports, at offsets
\[
 (-1,0),(0,0),(1,0),(2,0),\quad (0,\pm1),(1,\pm1)
\]
in coordinates \(i,j\). Each fine positive edge is used twice. Its
two coarse sources are neighbors along i for even transverse coordinate,
along j for odd. Each coarse nearest-neighbor pair for a given component
occurs twice, by the two longitudinal parities.

Write \(R=J-T\). Its entries are \(O(D_x)\) on a fixed stencil at x,
and zero outside, since each detour is within \(O(D_x)\) of the
straight path, and normalization and the perpendicular gauge cancellation
are exact at coincident products. In particular
\[
 \|R^*u\|_2^2\le C\sum_x D_x^2 |u_x|^2 .                                 \tag{2}
\]
T has scalar majorant row sum 2, column sum \(1/2\).

Here are conventions for the errors in the following calculation.
Let \(d'_x\) be the maximum defect within 24 fine steps, \(B_x\)
the sum of lengths of u at coarse vertices within 8 coarse steps, and
\(A_x\) the sum of lengths of their covariant nearest-neighbor differences
(including incident edges). Use
\[
 {\cal E}=\sum_x\big[(d'_x)^2 B_x^2+d'_x B_x A_x\big].
\]
All local products below can be computed in a tree gauge on a fixed
box at x. For instance use a horizontal axis and vertical columns
throughout a box of radius 20 fine steps. The other links there are
within \(C d'_x\) of one by rectangular fillings. All coarse links used
for the local comparisons have the same bound. Hence a nearby copy of
\(u_i\) differs from \(u_{x,i}\) in this frame by
\(O(A_x+d'_x B_x)\). Changing a local transport in a scalar already
containing one defect therefore has the displayed error after summing.
The frames need not be chosen consistently in different boxes. Enlarging
the maxima to \(D_x\), bounded overlap and Young give, for any \(\tau>0\),
\[
 C{\cal E}\le \tau{\cal L}_Y(u)+C_\tau\sum_x D_x^2 |u_x|^2 .                 \tag{3}
\]

For each fine edge, \(T^*u\) is one quarter of the sum of two transported
values p and q. The contribution to the squared norm is
\((2|p|^2+2|q|^2-|p-q|^2)/16\). Replacing the relative transport
by the coarse one changes the squared difference by
\(O(d'_x B_x A_x+(d'_x)^2 B_x^2)\), by the local frame argument.
Counting pairs proves
\[
 \|T^*u\|_2^2=\|u\|_2^2-\tfrac18{\cal L}_Y(u)+O({\cal E}).                  \tag{4}
\]
The original pair formula also gives contraction without any error.

## 3. The term linear in curvature

Use \(a=T^*u\). In the local frame each nearby forward i-component
equals \(u_{x,i}/2+O(A_x+d'_x B_x)\), and a backward component has
opposite main term. Use the abbreviation \(W=A_x+d'_x B_x\).
Write \(s_\ell\) for the transported sum along the two middle edges of
path \(\ell\). The full path velocity for a detour is
\[
 A_\ell=s_\ell+a_{x,\ell}-\operatorname{Ad}_{P_\ell}a_{y,\ell},
 \qquad \ell=+j,-j ,
\]
and \(A_0=s_0\). The differential of the direction is the weighted
sum of \(L_\ell A_\ell\), where
\(L_\ell v=\operatorname{Im}(vP_\ell\bar Y)/|M|\).
The weighted mean of \(L_\ell\) is exactly the identity and
\(L_\ell-I=O(d'_x)\). Since **all** \(A_\ell=u_{x,i}+O(W)\),
replacing the maps by the identity costs only \(O(d'_x W)\).
The change from \(P_0\) to Y on the parallel final gauge similarly
multiplies \(a_{y,i}+a_{y,-i}=O(W)\).

The terms left in \((Ra)_{x,i}\), up to \(O(d'_x W)\), are
\[
 \tfrac14\sum_{\ell=\pm j}
   (\operatorname{Ad}_Y-\operatorname{Ad}_{P_\ell})a_{y,\ell}
   =\tfrac14(\delta_- -\delta_+)\times u_{x,j}+O(d'_x W),
 \qquad \delta_\pm=\operatorname{Im}(P_\pm\bar P_0).
\]
Here the linearization of the adjoint action has factor two.
For \(i=1\), \(\delta_- -\delta_+\) equals the sum of the four
\(F_X\)'s at \(x,x+e_i,x-e_j,x+e_i-e_j\) up to \(O((d'_x)^2)\)
in the local frame. The positive detour closes clockwise, the negative
one counterclockwise. For \(i=2\) the corresponding four terms have
the opposite sign. These formulas follow by multiplying the two
transported squares of each strip and expanding once. For each i
the four offsets tile the fine grid as x ranges over retained sites.

For each fine z take the u values at \(2\lfloor z/2\rfloor\), transported
to z along a fixed shortest fine path, and denote them by \(v_i(z)\).
Put \(S=\sum_z v_1(z)\cdot(F_X(z)\times v_2(z))\). Reassigning the
nearby u values costs \(O({\cal E})\). The orientation reversal for
\(i=2\) cancels the interchange of the two u factors. Consequently
\[
 2\langle u,RT^*u\rangle=S+O({\cal E}),\qquad
 \Phi_X(J^*u)=\tfrac14 S+O({\cal E}).                                    \tag{5}
\]
The second equality uses \(J^*u=v/2+O(W)\) locally, with both factors
bounded by \(C B_x\).

Finally \(\Phi_Y(u)=S+O({\cal E})\). Indeed the straight coarse
square contributes the four fine faces in its tile to first order.
Changing straight links to Y adds a covariant circulation of
\(\Delta_{x,i}=\operatorname{Im}(Y_{x,i}\bar P_{0,x,i})\) to that
linear term, with a quadratic remainder. In a common box frame this
circulation is
\(\Delta_{x,1}+\Delta_{x+2e_1,2}-\Delta_{x+2e_2,1}-\Delta_{x,2}\)
up to \(O((d'_x)^2)\). Pair the two occurrences of any coarse edge
in adjacent squares in a single local frame for that pair. Their
opposite signs leave at most \(C d'_x B_x W\) because the u factors
are at neighboring sites. This also explains why no global small
link gauge is assumed.

Combining (2), (4) and (5), the coefficient of S in the energy
difference is \(1+(4/3)(1/4-1)=0\). Use (3) with a small fixed
\(\tau\) to obtain (1).

## 4. Numerical challenges

Run **check_curvature_metric.py** with NumPy. It checks gauge covariance,
a centered difference of the true normalized map with the stated gauge
subtraction, and the exact flat dissipation. On a periodic Abelian
one-flux background \(B=2\pi/n^2\) it tests both circular polarizations
of a lowest magnetic mode in the charged plane. At \(n=256\) the fitted
coefficients
\((\|J^*u\|^2-\|T^*u\|^2)/(\Phi_Y(u)-\Phi_X(J^*u))\)
are 1.33323 and 1.33280. The uncorrected norm has a positive excess
of order B in one polarization over this range. The corrected excess
is negative in both. These are diagnostics for the signs and for the
failure of simply dropping the linear term. Equation (1) is proved
by the local calculation above.
