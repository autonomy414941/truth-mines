# A symmetric interval removes the odd-part restriction in the thermal estimate

31 December 2026, w-8b4e. Paper proof for review. The method
compares the two ends of a short irregular interval by **weighted
site reflection**. It needs no plaquette estimate on a grid
irregular in two axes simultaneously.

On the ordinary homogeneous periodic four-dimensional SU(2)
Wilson lattice put
\[
 \mathcal A=\log\frac{Z(2L,L/2,L,L)}{Z(L,L,L,L)},\quad
 q=\frac{1-Z^-/Z}{2},\qquad F=\log(Z/Z^-)
\]
with positive coupling b multiplying the real quaternion trace,
and one temporal twist. Let \(p_0\) be the probability of the
all-even electric character at full time L. Then
\[
 \boxed{\begin{split}
 & L\longrightarrow\infty\ \text{even},\qquad
                     (1+\log L+\mathcal A)/b\longrightarrow0\\
 &\hspace{6mm}\Longrightarrow\quad
   \liminf q\ge 5/13,\qquad \liminf F\ge\log(13/3),\qquad
                  \limsup p_0\le1/4 .
 \end{split}}                                                              \tag{1}
\]
This gives the stronger row of [ThermalShape](ThermalShape.md)
on **every** even side. In particular neither the number of
occupied states nor the odd part of L has to be bounded. It
retains the shape hypothesis. As before there is no conclusion
of small twist cost on the specified exponential trajectory.

## 1. A single stretch on a long circle

Use [SpatialStop](SpatialStop.md) and its preceding estimates.
We describe the change to the spatial grids so all constants
and exceptional sets can be carried over. First fix h large,
\(P_*=(160h)^3,\ D_*\) the least power of two at least
\(2^{35}P_* h\). Take the largest power of two \(s=2^J\le L/D_*\).
Use
\[
   D=2\lfloor L/(2s)\rfloor,\quad N=D s,\quad r=L-N,\qquad
     D_*\le D<2D_*,\quad 0\le r<2s,\quad r\ \text{even}.
\]
In each of the three grids use just one irregular axis, its
own winding axis. It has abstract length N. Around its midpoint
\(N/2\) put r consecutive microscopic intervals of length two,
all the rest of length one. This is symmetric about both zero
and the midpoint, and sends the latter to \(L/2\), even if
\(L/2\) is odd. All transverse spacings are one. Include all
physical translates.

For later use isolate the middle \(M=256\) level-J links of this
winding as a single interval. Its physical length is
\(d=M s+r\), with level-J vertices at its ends. Its physical
midpoint is a vertex too. The winding outside it is made of
ordinary uniform s-steps. Every vertex in this outside string,
including its endpoints, has an entirely ordinary spatial
site stencil of radius \(16s\). Indeed the length-two steps
are at abstract distance at least \(127s\). Thus mixed
comparison variables at these vertices agree with those
of any crossing winding based there on another axis. The
full middle interval may also be independently translated
to start at any chosen physical site.

The proof of SpatialStop applies as follows.
* At every level k, windows centered on multiples of \(2^k\)
  on the irregular axis have at most two changes within a
  period and a bounded number of templates in radius
  \(16\cdot2^k\). There are at most 33 such centers near
  each change. The other two axes are uniform. The argument
  with \(B_{k,u}\), including the number of tests, is
  unchanged. A microscopic square fills at most two physical
  faces. Every square has an axis that is uniform for the
  directed slab test. Those repetitions keep the same
  spacing pattern in the other coordinates. The bounds on
  support and distances to cuts use only \(L/s\ge D_*\).
* Thus we have translation-invariant good events \(\Omega\)
  on the noisy spatial slice with the estimates below,
  where the limits are at fixed h along the hypothesis in
  (1), \(B_h=P_*(3/2)^{-h}\) and \(\delta=h^{-10}\).
  \[
  \begin{split}
    \limsup\Pr(\Omega^c)&\le C B_h/\delta,\\
    \limsup E[{\bf1}_{\Omega}\,d_{J,a}(x)^2]&\le C B_h,\\
    \sum_{k<J} U_k^2 &\le\delta\quad\text{on }\Omega .
  \end{split}                                                              \tag{2}
  \]
  Here \(d_{J,a}\) is any required top square chord, and
  \(U_k^2\) is the sum over local prescriptions of the
  spatial means of squared chords. All indicated grids,
  including an ordinary local template, can be included
  in this one list. The repeated copies of a middle
  interval used below need no new top link templates,
  as they agree with translates of this interval through
  its uniform end neighborhoods.
* On this set, closed words of a bounded (at fixed h) number
  of top links have bounded gauge-invariant scalar extensions
  of Lipschitz price \(C_h/\sqrt s\) whenever mixed frames
  at the joins agree. This also holds for inner products
  and conjugation-invariant distances of the resulting
  words by MixedFibers §5. The individual mixed frames need
  not be extended. All extensions can be supported on
  the input regions used by the words via projection,
  and translated with their prescriptions.
* For any twelve-link strip around a symmetry vertex, the
  symmetric descent of [MirrorStrip](MirrorStrip.md) gives
  mean square substitution error at most \(C\delta\)
  after multiplication by \({\bf1}_\Omega\), averaging the
  routes and the field. Indeed at stage k each needed
  squared chord has expected cost at most
  \(E[{\bf1}_\Omega U_k^2]\) by translation invariance.
  The telescoping of the conditional route means uses
  their sum. This holds at the middle vertex of the stretch
  and both mirrors of a full winding, since the grid
  respects those reflections.

All products off \(\Omega\) use the same clipped rule and
unit readout with value one at zero, as in SpatialStop.
Reversal by adjoints and reflection covariance of the
path prescription then hold everywhere.

## 2. A marked interval

Fix a spatial pair i, j in a time slice. Repeat the middle
interval along i starting at physical points \(x+ld\,e_i\),
indexed by l in the needed finite range. Use \(A_l\) for its
unit transport, and \(V_l\) for the whole j-winding based at
that point, with its own single stretch along j. Use
\(\rho(A) v=A v\bar A\) on all of \(\mathbb R^4=\mathbb H\).
The mark and the correlations of interest are
\[
 \begin{split}
  e_l&=\rho(A_l)V_{l+1}-V_l,\qquad
   H_{l,k}=A_l A_{l+1}\cdots A_{k-1}\quad (l<k),\\
  G_{l,a}&=\langle e_l,\rho(H_{l,l+a})e_{l+a}\rangle,
                   \qquad a\in\{2,4,\ldots,16\}.
 \end{split}                                                               \tag{3}
\]
This mark sees a central minus sign on the comparison loop.
For example \(A=i,\ V_l=V_{l+1}=j\) gives a mark of length
two although the loop commutator is \(-1\) with zero imaginary
part. The use of the entire endpoint difference also gives
the precise reversal rule \(e_{\mathrm{rev}}=-\rho(\bar A)e\)
when the two V's are exchanged and A is reversed.

We record two limiting facts. First take the large-size limit
at fixed h, then let h grow sufficiently slowly, as in
SpatialStop. For any fixed translates in (3) we have
\[
     |e_l|-|e_0|\longrightarrow0,\qquad
          G_{l,a}-G_{0,a}\longrightarrow0\quad\text{in } L^2.               \tag{4}
\]
Indeed these invariant readings have precisely the matching
of site frames in §1, including at all copies of the V base.
Their i-width is at most \(52d+96s<L/64\) in the uses below.
Apply the single-reading displacement bound (8) of
[DiagonalArray](DiagonalArray.md) to their extensions,
translating along i. That estimate needs no localization on
the two spectator axes. This matters because the j-winding
goes around a whole circle. For fixed h and fixed positive
threshold the exponent in the bound is at most
\(\mathcal A+C-c_h b\), with \(c_h>0\) allowed to depend on
the threshold. Use (2) to return to the actual unit words,
then boundedness. The same reasoning works for all the
finitely many translations needed simultaneously.

## 3. Selecting the positive correlations by reflection

The second fact is
\[
                   E[(G_{0,a})_+^3]\longrightarrow0
                        \qquad(a=2,4,\ldots,16).                            \tag{5}
\]
Here \(u_+=\max(0,u)\). A bound on the signed mean alone
would not imply (5).

Reflect through the midpoint of cell \(a/2\) with normal i.
This is a physical site plane since d is even. The cell is
unmarked and the prescribed paths are symmetric there.
The reflection exchanges cells l and \(a-l\), reversing
their orientations, with \(V_l\) taken to \(V_{a+1-l}\).
In particular it exchanges \(G_{-a,a}\) and \(G_{a,a}\).
This follows by (3), using
\(e_l\mapsto-\rho(\bar A_{a-l})e_{a-l}\) and canceling
the two endpoint rotations. Also \(G_{-a,a}\) uses only
the first half. Its support in the i direction ends no
farther than \(d+48s\) from x, strictly before the plane
even for \(a=2\). The opposite mirror is far outside all
these supports.

Make the symmetric twelve-link replacement at the plane for
the transported product in \(G_{0,a}\) only. Write
\(H'_{0,a}=P Q\) where P goes from the start to the cut
and Q from the cut to the **start** of cell a. The scalar
with this substitution is denoted \(G'_{0,a}\).
For each fixed route let
\[
                 X=\rho(\bar P)e_0,\qquad Y=\rho(Q)e_a .
\]
They use only their own closed halves. Reflection \(\theta\)
takes P to the inverse of the product \(Q A_a\), since the
reflected start of cell zero is the **end** of cell a.
Consequently \(\theta X=-Y\) and \(G'_{0,a}=\langle X,Y\rangle\).
This is where the symmetric stretching and the exchange of
the endpoint windings are used.

Apply ordinary site reflection positivity in direction i,
including the independent observations, to the vector
\(X(G_{-a,a})_+\). The two halves are conditionally independent
identical copies at given boundary data. We obtain
\[
                  E[(G_{-a,a})_+\ G'_{0,a}\ (G_{a,a})_+]\le0 .             \tag{6}
\]
This concerns the whole law. There is no conditioning on
\(\Omega\). Average the route and restore \(G_{0,a}\) by
§1, since the marks are bounded, \(\delta\to0\) and
\(\Pr(\Omega^c)\to0\). By (4) both weights differ from
\((G_{0,a})_+\) by \(o(1)\) in mean square. This proves (5).

## 4. Nine vectors and the winding products

In a common frame take the nine vectors
\[
                  W_l=\rho(H_{0,l})e_l,\qquad
                 l=0,2,4,\ldots,16,\qquad H_{0,0}=1 .
\]
Their lengths agree in any joint limiting law by (4).
Their dot products are precisely the corresponding
\(G_{l,a}\) by prefix cancellation, hence are all nonpositive
off the diagonal in the limit by (4)–(5). These statements
are almost sure, by boundedness and compactness. If their
common squared length is u, the Gram matrix B has
\[
  (9u)^2\le4\sum_{l,k} B_{lk}^2,\qquad
                  \sum_{l,k} B_{lk}^2\le18u^2 .
\]
The first uses rank at most four. For the second use
\(-u\le B_{lk}\le0\) off the diagonal, so
\(B_{lk}^2+u B_{lk}\le0\) there. Sum including the diagonal
and use \(\sum B_{lk}\ge0\). Thus \(u=0\). Eight vectors
would not suffice, as both signs of an orthonormal basis
show. This proves
\[
                        E|e_0|^2\longrightarrow0 .                          \tag{7}
\]
The finite vector argument is also in **NineMarks.lean**.

Apply (7) once, to the sole middle interval of the i-winding
based at zero. For each remaining i-step of length s, the
j-windings at its two ends obey the same comparison up to
the sum of D top square chords. Indeed fill the strip of
the **j-grid**, in which i is uniform, by one row of D
squares. Its two end steps have exactly the ordinary i
prescription because the j-stretch is remote from the
j-base. The actual i-winding uses that same ordinary rule
outside the middle interval. Unitarity and cancellation
give the sum bound without any commutativity assumption.
After all steps the translated j-winding returns to its
initial value. Telescoping and (2) cost at most
\(C D_*^4 B_h\) in upper-limit mean square on the good
event for the uniform pieces. This tends to zero since
\(D_*\) grows polynomially in h. For the one exceptional
interval use (7) directly, with no factor growing with h.
Thus for the based winding products
\[
                       E|U_i U_j-U_j U_i|^2\longrightarrow0 .               \tag{8}
\]
All statements use first the fixed-h bounds and then a
slow choice of \(h\to\infty\). Concretely one can choose
each size threshold after fixing h so the finitely many
tail probabilities at thresholds \(1/h\) and the upper
bounds in (2) are within any prescribed tolerance, for
example \(e^{-h}\) where a polynomial in h multiplies
the error.

The four time choices use the same prescriptions under all
permutations and reversals of transverse axes. Thus the
arguments of ThermalShape §§2–3 apply verbatim to matching
the common scalar readings, testing the flips, and lower
bounding the conditional real squared traces. For clarity,
in a commuting triple an eligible single flip requires a
traceless entry with both others central. Every triple has
at most one nonidentity eligible flip of any type. This
bounds \(p_0\) by \(1/4\) via averaging the eight signs.
Let N' count eligible ordered pairs (time, flipped axis)
among the four directions, and let u, v, w now be indicators
of respectively all central, exactly one noncentral which
is traceless, exactly one noncentral which is not traceless.
Then
\[
          13N'\le36+3(v-12u-3w),\qquad Ev\le12 Eu+3 Ew .
\]
For the first, with at least two noncentral entries there
are at most two eligible pairs, since only two noncentral
entries can be omitted as time and flipped axis. In the
three other cases the counts are \(0,3,0\) in order.
For the expectation, each squared real trace has conditional
mean at least \(1/4\) on the event the other three are
central, by the exactly split version and the conditional
mirror estimate. Sum over the four choices. Thus
\(1-2q\) in the limit is at most \(E N'/12\le3/13\).
This proves (1).

**Checks.** Run **check_symmetric_bridge.py**, **check_spatial_stop.py**,
**check_mirror_average.py**, **check_common_roots.py** and
**check_thermal_shapes.py** with NumPy. The first includes
2,112 residual embeddings, odd half-period cases, a
one-sided placement failure, the central sign example, 3,000
quaternion reversals, independent checks of the two weighted
flanks and the cut, and the sharp eight-vector foil.
The computation tests the geometry and finite algebra.
The limiting Wilson statements are paper arguments.
