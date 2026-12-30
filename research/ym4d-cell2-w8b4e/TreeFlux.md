# Spreading a temporal twist with a triangular Haar map

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Write \(V=L^4,\ n=L^2\) and
\(F_L(b)=\log Z(b)-\log Z^-(b)\) for the homogeneous periodic
SU(2) Wilson cube and its single flat \(01\) center twist.
The exponent is \(b\sum_p\operatorname{Re}U_p\) in unit quaternions.
For even \(L\ge28,\ b\ge2\) and integer \(1\le w\le L/2\),
\[
 0\le F_L(b)\le C n\left\{\frac{b}{w^2}
     +\left(1+\log\min(b,L)+\frac bL\right)(1+\log w)\right\}.       \tag{1}
\]
In particular, for \(L\ge b\) this is \(O(L^2(1+\log b)^2)\).
Uniformly in even \(L\ge28\),
\[
                          F_L(b)=o(b L^2)\qquad (b\to\infty).       \tag{2}
\]
All comparisons use the unmodified homogeneous law. A field
dependent frame is essential to this construction. The independent
link obstruction is in [ProductTransport.md](ProductTransport.md).

This improves on paying order \(b\) per flipped plaquette in a
Jensen comparison as \(b\) grows. It still pays for a full area
at fixed \(b\). There is no claim of an order-one or vanishing
upper bound in \(L\).

## 1. A tree gauge with small mean local error

Here is a tree of the usual lattice edges. Start with
\([0,L)^4\) in integers. Recursively split each side of length
greater than one into two parts of as nearly equal size as
possible, smaller first. Root a box at its lower corner. Within
a box index its children by low/high bits, unsplit axes always
low. The all-low child contains the root. For every other child
choose its last high axis \(j\), and attach its root by the
single edge entering it in the positive \(j\)-direction from the
child with that bit lowered. Keep the recursive trees inside
the children.

This is a spanning tree by induction since the graph on children
is a tree. It contains each straight coordinate line from the
lower corner to the far end in that coordinate. Indeed that
line uses the axis segments of two child trees joined by the
prescribed edge. In particular each route from a box root to a
child root consists of at most four straight positive runs,
one for each high bit. The initial parts of root paths to two
sites in the same child coincide up to its root. All tree edges
point away from the root in positive coordinate directions.
Finally translate this tree by a uniform lattice vector, with
the wrap cuts translated as well.

For a field \(U\), let \(h_x\) be transport along its tree
path from the root to \(x\), and
\[
                    W_{xy}=h_x U_{xy}\bar h_y.
\]
For every fixed link of the original periodic cube,
\[
 \mathbb E_{\rm tree}\mathbb E_b |1-W_e|^2
       \le C\left\{\frac{1+\log\min(b,L)}b+\frac1L\right\}.          \tag{3}
\]
The field expectation here is untwisted. To prove the bound,
a wrap across the translated outside cut costs at most \(4/L\).
Otherwise take the smallest box containing both ends, of largest
side \(s\). The common tree prefix cancels up to conjugation.
Each of the two paths from its root is composed of at most
four runs per scale. Sort each to a common axis order from the
**fine end back**. Once the rest of the path has been sorted
and runs merged, prepending the next level requires at most a
constant number of interchanges of coordinate intervals of
lengths bounded by the current largest side. This is because
all paths inside the box are monotone and there are only four
axes. Include the tested edge itself on the path to its initial
point, so the two sorted paths are identical. An interchange
has quaternion norm cost \(|1-U_{\partial R}|\) for its
rectangle \(R\), with unit factors on either side. Split long
runs into at most two pieces if a side exceeds \(L/2\).

The \(L^2\) cost at each level is bounded by
\(C\sqrt{s_{\rm level}/b}\) by [Rectangle.md](Rectangle.md),
the periodic estimate of Signed Replica XXXIV. These bounds
sum to \(C\sqrt{s/b}\) by the geometric decrease down to the
unit scale. The squared cost is thus at most \(C\min(1,s/b)\).
At depth \(j\) of the full tree the largest side is at most
\(\lceil L/2^j\rceil\). The probability that the tested edge
separates into different children there is at most \(2^j/L\)
by counting cut positions along its axis. Summing
\[
   C\sum_{0\le j<\lceil\log_2 L\rceil}
           \frac{2^j}{L}\min(1,\lceil L/2^j\rceil/b)
\]
and adding the wrap term proves (3). Ignoring wraps would
incorrectly charge zero for a flat field with nontrivial
periodic holonomy.

## 2. A normal-plane phase with logarithmic squared norm

In the \(01\) plane place the negative plaquette at the origin.
Take a \(w\)-by-\(w\) array of dual sites corresponding to
plaquettes \([0,w)^2\). From the origin route a unit mass to
a uniform target \((a,c)\) there. For \(l=a+c>0\), visit
\[
                (\lfloor sa/l\rfloor,\ s-\lfloor sa/l\rfloor),
                           \qquad 0\le s\le l .
\]
Use the empty route for \(l=0\). Turn the mean flow on dual
edges into phases \(f_e\) on crossed primal edges, multiplied
by \(\pi\) and signed so that divergence becomes counterclockwise
curl. Explicitly, a positive horizontal dual step from \((i,j)\)
uses the positive vertical primal link at \((i+1,j)\) with
positive sign, and a vertical dual step the horizontal link
at \((i,j+1)\) with negative sign. Then
\[
 \operatorname{curl} f
      =\pi(\mathbf1_{\{0\}}-w^{-2}\mathbf1_{[0,w)^2}),
       \qquad \sum_{e\ {\rm in\ plane}} f_e^2\le C(1+\log w).       \tag{4}
\]
For \(s\ge1\) the maximal flow through a given outgoing edge at
step \(s\) is at most \(C/s\). At fixed \(l\ge s\), at most
\(1+l/s\) possible \(a\)'s give that starting vertex. Sum over
\(l\le2w-2\) and divide by \(w^2\). The total flow at each step
is at most one, proving (4). Routing every path horizontally
first instead gives squared cost of order \(w\).

Repeat the same cochain on all transverse translates and use
zero phase on the other axes. Write
\(\delta_p=(\operatorname{curl}f)_p-\pi\mathbf1_{\{p\ {\rm flipped}\}}\).
On the full lattice,
\[
       \sum_p\delta_p^2=\pi^2 n/w^2,\qquad
       \sum_e f_e^2\le C n(1+\log w).
\]

## 3. The map and the orientation average

For \(s=\pm1\) fix an imaginary quaternion unit \(i_0\), and put
\(A_e=\exp(s i_0 f_e)\) on positively oriented links. Define
\[
       U'_e=\bar h_x A_e h_x U_e,\qquad e=(x,y).                   \tag{5}
\]
This is product-Haar preserving for **each** fixed tree and
sign. Order tree links outwards, then all other links.
Every left translation depends only on earlier links. Successive
inversion and conditional Haar invariance prove the assertion.
In fact along the transformed tree \(h'_x\) equals the product
of the commuting \(A\)'s on the path times \(h_x\), so applying
the opposite orientation using the new frame is an inverse too.
No independence between the resulting rotations is presumed.

In the original tree gauge the transformed positive link is
\(A_e W_e\), and on a reversed link use \(W_e^* A_e^*\).
For each plaquette let \(\eta_p\) be its target sign and define
\[
    L_p=\operatorname{Re}U_p
                 -\eta_p\,\mathbb E_s\operatorname{Re}U'_p .
\]
The orientation average satisfies the deterministic estimate
\[
       L_p\le C\delta_p^2+
          C\left(\sum_{e\in p} f_e^2\right)
                    \sum_{e\in p}|1-W_e|^2 .                      \tag{6}
\]
To verify it replace each \(W_e\) or \(W_e^*\) by one plus its
error and expand both products. At zero errors the loss is
\(1-\cos\delta_p\). With one error \(D\), cyclicity of the
real part puts all commuting rotations together. The orientation
average kills the sine, leaving \((1-\cos\delta_p)\operatorname{Re}D\).
These terms cost \(C\delta_p^2\). With at least two errors, if
\(\eta_p=1\), Taylor's theorem in the common rotation parameter
on \([-1,1]\) cancels the linear variation by the average.
The second derivative has bound
\((\sum_{e\in p}|f_e|)^2\) times the product of error norms.
If \(\eta_p=-1\) and \(w\ge2\), then
\(|\operatorname{curl} f|\ge3\pi/4\) there. Use the trivial
bound twice the product of the norms, absorbed by the same
quadratic phase cost. For \(w=1\) the flipped face is charged
directly to \(\delta_p^2\). The product of two or more errors
is bounded by \(C\sum_{e\in p}|1-W_e|^2\). This proves (6).

Apply Jensen after the Haar changes of variables (5) and average
over the sign and the independent choice of tree. With \(S^-\)
the signed sum of real parts and \(S\) the ordinary one,
\[
 F_L(b)\le b\,\mathbb E_{b,{\rm tree},s}[S(U)-S^-(U')]
                   = b\sum_p \mathbb E_{b,{\rm tree}} L_p .
\]
Now (3), (4), (6) and the bounded plaquette incidence give (1).
For the lower bound \(F_L\ge0\) use the positive electric-sector
trace decomposition.

Take \(w=\lfloor\min(\sqrt b,L/2)\rfloor\) for large \(b\).
This proves (2) when \(b,L\) both diverge, since
\((1+\log w)/L\to0\). For bounded \(L\) a twisted flat field
exists. Put constant holonomies \(i,j\) on two transverse cuts
in directions 0 and 1, respectively. Their commutator is \(-1\)
on the intersection and every other plaquette is ordinary flat.
Move the cut positions to match the prescribed stack. A fixed
positive-Haar neighborhood has signed action arbitrarily close
to \(6V\), so \(b^{-1}\log Z^-(b)\to6V\) by the elementary
Laplace principle. The same holds for \(Z\). This completes the
uniform statement by considering sequences.

**Checks.** Run `OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_tree.py`
with NumPy. The tests cover even and odd box splits, the wrap
foil, exact dual divergences through width 96, forward and
reverse Haar maps, and 900 local energy checks including the
uncanceled first-order term for a single orientation. The test
projects the numerically accumulated frame back to a unit
quaternion at each step. The algebraic map itself is exact.
