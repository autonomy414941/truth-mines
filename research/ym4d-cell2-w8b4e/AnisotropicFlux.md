# An all-volume electric flux estimate from unequal rectangle sides

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Consider the homogeneous four-dimensional periodic SU(2) Wilson
measure with coupling \(b\) multiplying the real unit quaternion
part of each plaquette. On the even cube of side \(L\ge28\)
write
\[
 q_L(b)=\tfrac12(1-Z^-/Z),\qquad F_L(b)=-\log(1-2q_L(b))
\]
for a single temporal center twist. All remaining electric
characters are summed over.

**Theorem.** For every \(\nu>0\) there exist \(b_0,C,c>0\)
such that for all \(b\ge b_0\) and all such \(L\),
\[
       \boxed{\displaystyle q_L(b)\ge
           c\exp\{-C L^2/b^{7/2-\nu}\}.}                           \tag{1}
\]
Consequently every open sector of half-angle greater than
\(\pi/7\) contains a **fixed compact** subset with at least
\(c' L^2\) distinct points of different zero multiplicities
of \(Z,Z^-\) for all large even \(L\). The compact set and
constant may depend on the angle. The same holds with a fixed
open passage containing the nonnegative ray and the sector
only required beyond a fixed radius.

The bound on the area coefficient improves
[BroadLine.md](BroadLine.md). For early entry, the stronger window
\(L=o(b^2/(\log b)^2)\) from [PlanarInfrared.md](PlanarInfrared.md)
still gives \(\liminf q_L\ge1/8\). The new information in (1)
concerns **arbitrarily large** volumes at each weak coupling.
It allows a tiny \(q_L\) at the exponential two-loop scale. It
does not establish a gap, a weak-coupling anchor or a horizontal
Fisher strip.

## 1. The two lengths

Use the grid and transport lemma (1) of
[ThinCells.md](ThinCells.md). Fix \(0<\varepsilon<1/8\) with
\(7\varepsilon/2<\nu\), and let
\[
 m=2^{\lfloor(1-\varepsilon)\log_2 b\rfloor},\quad d=2m,\quad
 B=b^{1-\varepsilon/4},\quad R=dm,\quad
 H=2\lfloor m^{3/2}/2\rfloor .
\]
It suffices to treat \(L\ge16m^2\). In the remaining range
\(L(\log b)^2/b^2\to0\) uniformly, so PlanarInfrared.md gives
\(q_L\ge1/9\) eventually. Axes \(i,j\) are used by the raw grid
cells. Normal displacements use \(k,t\).

We show that the grid rectangle of axial length \(R\) and
normal height \(H\) has mean squared chord distance from the
identity tending to zero uniformly. Since \(R H\asymp m^{7/2}\),
extrapolating both sides will prove (1). The unequal sides have
a purpose. A short-edge turn can be distributed among only
\(m\) columns here. The longer height \(m^2\) would cost too
much in the same estimate.

For \(1\le N\le m\), let \(P\) be the product of the unit grid
links over any \(N\) consecutive axial edges. Let \(D(N,h)\)
be the largest thermal \(L^2\) norm
\[
                            \|P-\tau^h P\|_2
\]
over allowed starts and over the normals \(t,k\), for positive
height \(h\). This is a rectangle discrepancy since the two
end connectors are grid transports. The same frame assignment
is used for **all** subrectangles, including the outside frames
at the two extreme columns. We will prove for every fixed
\(\lambda>0\)
\[
   D(N,h)\le C_\lambda h^\lambda
            \sqrt{\frac{N(1+\log N)}{B}},
                   \qquad 1\le h\le N\sqrt m .                    \tag{2}
\]
With \(\lambda=\varepsilon/10,\ N=m,\ h=H\), the right side
is \(O_\varepsilon(\sqrt{\log b}\,
 b^{-3\varepsilon/8+(3/2)(1-\varepsilon)\varepsilon/10})=o(1)\).

## 2. A family of paths with dispersed turns

Take the desired translation in \(t\). We replace \(P\) by a
mixture \(\Phi\) of paths in the \(i,k\) plane with the same
two ends. Use column indices \(0,\ldots,N\) relative to the
initial column. Let \(1\le r\le h\), choose \(Y\) uniform on
\(0,\ldots,r-1\), and for \(N\ge2\) take \(W\) the largest
power of two at most \(N/2\), so \(2W\le N<4W\).
Put \(y_s=\lfloor sY/W\rfloor\) at dyadic \(s\le W\).

At the first column move up by \(y_1\). For each
\(s=1,2,\ldots,W/2\) in powers of two, choose a uniform column
\(p_s\in[s,2s-1]\) and there move up by \(y_{2s}-y_s\)
before the next axial step. These choices are independent
given \(Y\). The middle stretch is at height \(Y\).
At the opposite end reflect the construction, using the same
height and fresh choices of turns. The downward moves are at
columns \(N-p'_s\) and \(N\). For \(N=1\) use the single edge
at height \(Y\) with both end connectors. There are exactly
\(N\) axial and \(2Y\) short edges. The hypotheses for the
transport lemma hold for \(h\le N\sqrt m\).

The squared usage sums satisfy
\[
        A_i\le C\frac{N}{r}(1+\log N),\qquad
        A_k\le C\frac{r}{N}(1+\log N).                            \tag{3}
\]
For an axial edge in stage \(s\) each of the two possible
rounded heights before or after the turn has maximal atom
at most \(2W/(sr)\), by counting preimages among the \(r\)
integers. The choice of turn is independent of \(Y\).
There are \(s\) axial steps at that stage. The first edge uses
\(y_1\) and the middle has maximum atom \(1/r\). This proves
the first estimate. For short edges of a stage, the prescribed
turn costs \(1/s\) and the number traversed is at most
\(2sr/W\). Their squared sum is at most the peak load times the
mean number traversed. The initial connector contributes at
most \(r/W\). Use the same bounds at the other end. For \(N=1\)
both estimates are immediate. A single abrupt move by \(Y\)
at both extremes would alone cost
\(2\sum_{j=1}^{r-1}(j/r)^2\) for \(A_k\), losing a factor of
order \(N\) up to logarithms.

The transport estimate now gives
\[
 \|\Phi-\tau_t^h\Phi\|_2^2\le C h
   \left\{\frac{1+\log N}{B}
      \left(\frac{N}{r}+\frac{r}{mN}\right)+B^{-2}\right\}.          \tag{4}
\]
The same bound with \(t,k\) exchanged is essential.

## 3. Comparing the mixture to the original line

Take an integer \(A\ge 16\) to be chosen as a function of
\(\lambda\). For \(h<2A\) use the straight path alone. The
transport lemma gives (2) with an \(A\)-dependent constant.
For \(h\ge2A\) put \(r=\lfloor h/A\rfloor\). Then (4) is at
most \(C_A N(1+\log N)/B\). Indeed \(h/r\le2A\),
\(hr/(mN)\le N/A\), and \(h/B\le N\).
We argue by strong induction on \(h\), simultaneously for all
\(N\), starts and both normals.

For a sampled path move its left turns out to the first column
in **increasing** order of \(s\). At each move the intervening
prefix after the accumulated initial connector is straight.
The change in the product has \(L^2\) cost at most
\(D(p_s,y_{2s}-y_s)\), using norm invariance under multiplication
by the common unit transports before and after the replaced
part. At the right end work backwards from the last column
in the same order of scales. The intervening suffix is straight
at each move. This does not commute quaternion factors.
The resulting path is exactly the constant height translate
with both end connectors, costing \(D(N,Y)\) to compare to
\(P\). A zero height costs zero.

All nonzero comparison heights are strictly smaller than \(h\)
and satisfy the induction range. In fact
\[
      y_{2s}-y_s\le 2s r/W\le8p_s r/N\le p_s\sqrt m,
                     \qquad Y<r\le N\sqrt m.
\]
The same estimates hold for the other end. If \(C_\lambda\)
is the putative induction constant, the triangle inequality
and the induction hypothesis give
\[
       \|\Phi-P\|_2\le C'_\lambda C_\lambda r^\lambda
                    \sqrt{N(1+\log N)/B}.                         \tag{5}
\]
Here \(C'_\lambda\) is independent of \(A\), of the size and
of \(C_\lambda\). The two dyadic sums after division by the
displayed scale cost at most a constant times
\(\sum_{s\le W/2}(s/N)^{1/2+\lambda}\). This is bounded. For
\(N=1\) only the constant height comparison is needed.

Use the isometry of translation to pay (5) twice and (4) once
in norm. Choose \(A\) so that \(2 C'_\lambda A^{-\lambda}\le1/2\)
and then choose \(C_\lambda\) to cover the initial range and
twice the constant from (4) in norm. This proves (2), including
the estimates leading to \(D(m,H)=o(1)\).

## 4. Closing the short direction

Take the straight \(i\) transport across the \(m\) columns and
propagate it in direction \(t\) as in ThinCells.md Section 6.
It has norm one pointwise, and \(C(H)=1-D_{\rm actual}^2/2\)
is at least \(1/2\) eventually. Both \(H,L\) are even.
By (12) there,
\[
                    \operatorname{Tr}K^L/Z\ge 2^{-L/H}.
\]
The kernel of \(K\) inserts the two short endpoint connections.
Closing the trace multiplies their individual transports around
the whole \(t\)-circle. For unit quaternions \(a,c\), the real
four-dimensional trace of \(v\mapsto a v\bar c\) is
\(4\operatorname{Re}a\operatorname{Re}c\), as follows by
expanding in \(1,i,j,k\). Therefore if \(g_-,g_+\) are the
real parts of the two resulting windings,
\[
                    \mathbb E g_- g_+\ge\tfrac14\,2^{-L/H}.       \tag{6}
\]
No modified links appear in the probability measure. Each
winding is bounded by one and gauge invariant. It is odd under
a temporal center flip on a single \(t\)-cut since only the
diagonal links in (3) of ThinCells.md at that cut change sign.
The straight fallback has this property as well.

The two windings use the cells \([-d,0]\) and \([R,R+d]\)
respectively in the \(i\) direction. They are **reflections**
of one another by the choice of outside frames, reflection of
the raw half-cells and matching row-corner convention. This
point is needed since the winding now occupies a slab and is
not a multiplication operator on a single \(i\)-slice.

## 5. Buffered extrapolation in the long direction

Use \(i\) as the new transfer normal, writing \(T\) for its
positive gauge-projected transfer and \(P_-\) for odd \(t\)-center
parity in that transfer. Isotropy of the cube, or exchange of
the two periods in the \(it\) twist, gives
\(\operatorname{Tr}P_-T^L/Z=q_L\). Let \(W\) be the integral
kernel across \(d\) steps with the right winding inserted, with
the usual half weights on the bounding planes. Then
\[
              |W(X,Y)|\le T^d(X,Y)
\]
pointwise, by taking absolute values inside the link integral.
The reflected kernel is \(W^*\). Gauge invariance at the two
boundaries and odd center parity imply \(W\) acts between
opposite parities. These facts also follow by a change of
variables on all interior slices.

Put \(S=L-2d,\ s_0=S/2\), and
\[
             C(s)=Z^{-1}\operatorname{Tr}
                       (T^{S-s}W T^s W^*)\quad (0\le s\le S).
\]
The values at integer \(s\) are correlations of the reflected
pair at inner separation \(s\), in particular (6) at \(s=R\).
Spectral expansion gives nonnegative terms
\(\lambda_a^{S-s}\lambda_b^s |W_{ab}|^2/Z\).
Thus \(C\) is log convex on these times by Hölder, with endpoint
zero powers taken as the identity. At \(0,S\) it is at most
one, by the pointwise kernel bound. Since \(R\le s_0\),
\[
 C(s_0)\ge C(R)^{s_0/R}
                  \ge\exp(-C_0 L^2/(RH)).                        \tag{7}
\]
Here \(H\le L\) absorbs the constant \(1/4\) of (6).

To upper bound this midpoint, first restrict to odd \(b\) in
the spectral sum, obtaining \(C_-(s)\) with \(P_-\) next to
\(T^s\). This nonnegative sum remains log convex. At \(s=L/2\)
give the odd segment its full half-period power. Hilbert–Schmidt
Cauchy–Schwarz yields
\[
 C_-(L/2)\le
 \frac{\|P_-T^{L/2}\|_{\rm HS}
       \|W^* T^{L/2-2d} W\|_{\rm HS}}{Z}
                 \le\sqrt{q_L}.
\]
Indeed the second kernel is dominated in absolute value by
\(T^{L/2}\), with squared Hilbert–Schmidt norm \(Z\).
In particular, interpolation between \(C_-(0)\le1\) and this
bound gives \(C_-(s_0)\le q_L^{s_0/L}\). The complementary sum
at \(s_0\) is exactly the odd sum for \(W^*\) at the same midpoint, by
the opposite parities. Applying the argument to the adjoint
gives
\[
                       C(s_0)\le 2q_L^{s_0/L}.                   \tag{8}
\]
Interpolation per parity is important. No equality \(C(s)=C(S-s)\)
for a directed slab or unproved commutation with \(T\) is needed.

There is a simpler fourth-power version. Use Cauchy–Schwarz
at the two times \(L/2-2d\) and \(L/2\) in the restricted sum.
The first sum is at most one by pointwise domination of the
unrestricted trace. Thus \(C_-(s_0)^4\le q_L\) and the same
for the other parity. Hence \(C(s_0)^4\le16q_L\). This version
avoids fractional powers of the sector occupation.

Since \(s_0/L\ge1/4\), (7)–(8) imply
\(q_L\ge 2^{-4}\exp(-4 C_0 L^2/(RH))\). With the choices of
\(R,H,m\) this proves (1).

## 6. Consequence for Fisher sectors

For the stated angle choose \(1<p<7/2\) with
\(\pi/(2p)\) strictly smaller than that angle. Then take
\(\nu>0\) so small that \(p<7/2-\nu\). Use the fixed disk chart
of [MovingSectors.md](MovingSectors.md) with this \(p,\mu=0\),
including a narrow initial passage if desired. Its inverse on
the ray obeys \(1-u(2B_0)\asymp B_0^{-p}\). For the pure sector
the extra disk at zero has no two-value points, as in that proof.

On the fixed real interval \([B_0,2B_0]\), (1) gives
\(F_L\ge2q_L\ge 2c\exp(-C L^2/B_0^{7/2-\nu})\).
Take \(B_0\) fixed large, then choose a fixed chart radius
\(S<1\) close enough to 1 that
\[
             \log(S/u(2B_0))>C/B_0^{7/2-\nu}.
\]
Section 3 of [FisherSectors.md](FisherSectors.md), or its
pole-cancelled logarithmic derivative argument with this chart,
now gives a positive lower limit for the number of distinct
uncancelled points divided by \(L^2\) on the image of the
closed \(S\) disk. For a pure sector remove the small origin
disk as in that reference. This proves the compact assertion.
Neither the endpoint \(\pi/7\) nor pinching of the real axis
is claimed.

The scalar phase inequality, even-power tangent with signed
spectrum and the fourth-power finite-sum step are in
`BufferedOccupation.lean`. They do not formalize the grid or
its Wilson estimates.

**Checks.** Run the following from this directory with NumPy.

    OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_phase.py
    OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_smeared.py
    OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_fan.py

The checks include 800 quaternion cross identities, signed
spectral powers, 105 directed slab tests, 60 differentiated
short-link products, 180 exact path-load pairs, 49,559 induction
range tests, 493 noncommutative turn exchanges in the quaternion
group, and mixed-label support sums. In a small directed transfer
the correlation asymmetry exceeded 0.16. In a path test with
\(N=128,r=256\) the abrupt connector squared load was over
17 times the dispersed one. The code evaluates the odd trace
in its own parity block because subtraction of large totals
can round it to zero. These are finite diagnostics of the proof,
not measurements of a Wilson string tension.
