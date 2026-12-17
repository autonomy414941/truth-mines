# Periodic defect, attainment and escape of the period lattice

The defect below is the fraction of monochromatic needles, as in
[Bourgeat, Heinrich, Melotti and Robert, arXiv:1501.02441](https://arxiv.org/abs/1501.02441).
The recent
[O'Neill--Kirkby--Astra--Fable construction](https://charlesponeill.com/maths-releases/hadwiger-nelson/)
makes this defect very small with six colours. We ask what can
be gained by optimizing all periodic colourings rather than
prescribing wave profiles. The conclusions hold for any fixed
finite number of colours \(k\).

Let \(\Lambda\) be a full-rank lattice in the Euclidean plane
and \(T_\Lambda=\mathbb R^2/\Lambda\) with normalized Haar
measure. Put \(Kf=f*\sigma\), where \(\sigma\) is normalized
unit-circle measure pushed to the torus. For nonnegative
functions \(f_1,\ldots,f_k\) summing to one, use energy
\[
 {\mathcal E}_\Lambda(f)=\sum_{i=1}^k\langle f_i,Kf_i\rangle .
\]
The ordinary measurable partitions are the indicator-valued
special case. All assertions here concern Lebesgue-measurable
functions (with the completed measure).

## A minimizing partition on fixed loopless lattices

The relaxed minimum is attained. In fact the feasible set is
weakly compact in the product \(L^2\) space, and \(K\) is a
compact operator: at the dual-lattice frequency \(\xi\) its
multiplier is \(J_0(2\pi|\xi|)\), tending to zero at infinity.
The quadratic energy is therefore weakly continuous.

If \(\Lambda\) contains no vector of length one, a minimizer can
be chosen as an ordinary partition. To show this, let \(f\) be
a relaxed minimizer, and let \(S\) be the intersection of the
positive supports of any two distinct colours \(i,j\).
On sets where both \(f_i,f_j\ge1/n\), a small bounded
perturbation in either sign transferring mass from \(j\) to
\(i\) is feasible. The first variation vanishes, so
\(Kf_i=Kf_j\) almost everywhere on \(S\).

If \(S\) contained a positive edge-measure set of internal
unit pairs, then some subset where both weights are at least
\(1/n\) would already have positive internal edge measure.
A sufficiently small torus ball has no internal unit pairs:
the distance from the unit circle to the discrete lattice is
strictly positive. Cover the torus by finitely many such small
balls. We can select two of their pieces \(A,B\) inside the
\(1/n\) subset with positive cross-edge measure. The pieces
can be made disjoint, for instance by taking a partition
subordinate to the cover. The function
\(h=\mathbf 1_A-\mathbf 1_B\) then has
\(\langle h,Kh\rangle=-2\langle\mathbf1_A,K\mathbf1_B\rangle<0\).
Transfer a small multiple of \(h\) between the two colours.
The linear term is zero and the quadratic term is strictly
negative, contradiction. Thus \(S\) has zero internal edge
measure. We can transfer *all* of \(f_j\) on \(S\) to \(f_i\):
both the linear variation and the entire quadratic variation
are zero. This eliminates the overlap of those two colours
and does not enlarge any positive support. Repeating for the
finitely many colour pairs yields an indicator partition
at the same minimum.

The relaxed minimum also depends continuously on the basis
matrix \(M\in\mathrm{GL}_2(\mathbb R)\) of the lattice.
Pull back all functions to a fixed coordinate torus; the
multiplier at \(m\in\mathbb Z^2\) becomes
\(J_0(2\pi|M^{-T}m|)\). On a compact neighbourhood of
\(M\) the tails go uniformly to zero. The finitely many
remaining multipliers are continuous, so the operators
converge in norm. Since \(\sum_i\|f_i\|_2^2\le1\),
the energy changes uniformly on the feasible set and so
does its minimum.

## A short-period obstruction for all shapes

For any nonzero period vector \(v\in\Lambda\) of length \(s\),
\[
 {\mathcal E}_\Lambda(f)\ \ge\
 \frac{1}{\pi k}-C\sqrt{s},
\]
where \(C\) is an absolute constant. Indeed, project onto
the frequencies with \(\xi\cdot v=0\). Every other
frequency satisfies \(|\xi|\ge1/s\), because
\(\xi\cdot v\in\mathbb Z\). The standard Bessel bound
\(|J_0(t)|\le C_0t^{-1/2}\) bounds the loss from those
other frequencies by \(C\sqrt s\sum_i\|f_i\|_2^2\).
This holds equally for indicator partitions and relaxed weights.

The projected weights \(g_i\) are functions of the transverse
coordinate \(y\), periodic with its quotient period, nonnegative,
and still sum to one. The projection of \(\sigma\) onto
that coordinate has density \(1/(\pi\sqrt{1-t^2})\)
on \((-1,1)\). Using nonnegativity and
\(1/(\pi\sqrt{1-t^2})\ge(1-|t|)_+/\pi\), their energy
is bounded below by
\[
 \frac{1}{\pi}\int \sum_{i=1}^k
       \left(\int_0^1 g_i(y+t)\,dt\right)^2\,dy
 \ \ge\ \frac{1}{\pi k}.
\]
The outer integral is normalized over the transverse period.
The equality between the triangular kernel quadratic form
and the window expression follows by expanding the square
and translating \(y\); the last step is Cauchy--Schwarz.

**Consequence.** If periodic \(k\)-colourings with bounded
lattice covolumes have defect tending to zero, there is an
exact periodic Lebesgue-measurable proper \(k\)-colouring.
In particular, if no exact periodic six-colouring exists,
then any defect-zero approximation sequence must have its
period-lattice covolume tending to infinity; making an
arbitrarily narrow periodic direction cannot rescue the
search.

To see this, the short-period bound keeps the shortest
vectors \(v\) bounded away from zero. Choose each \(v\)
as a primitive basis vector, rotate it horizontally, and
complete it with a second basis vector \(w\) whose
parallel coordinate has modulus at most \(|v|/2\).
Its perpendicular magnitude is the covolume divided by
\(|v|\). Since \(|w|\ge|v|\) by shortestness, that
perpendicular magnitude is at least
\(\sqrt3\,|v|/2\). Bounded covolume now bounds both
basis vectors and keeps the determinant from zero.
Pass to a nonsingular limiting basis. Continuity gives
relaxed minimum zero on the limiting torus.

More explicitly, a zero minimum rules out unit vectors
in the lattice: for each colour
\(\langle f_i,f_i(\cdot+u)\rangle\) is nonnegative and
continuous in \(u\) by \(L^2\) translation continuity.
Zero angular average implies zero at every unit \(u\).
At a unit lattice vector the sum of the correlations
would instead be at least \(1/k\). Thus the loopless
attainment result supplies a zero-energy partition on
the limiting torus. The density-one points of each
colour form a proper partial colouring, since two
density points at unit separation would give positive
overlap under common small translations. The partial
colouring is conull. To extend it preserving
periodicity, work on the torus and take any finite set
of vertex constraints, some requiring preassigned
density-point labels. A common sufficiently small
translation of its vertices into the conull domain
can preserve the finitely many preassigned labels by
density one; it then provides a finite proper
assignment. Compactness of the product of finite
label sets supplies an extension to every torus
vertex. Since it modifies only a null set of the
partition, this extension is Lebesgue measurable,
and pulling it back gives the exact periodic
colouring of the plane.

These conclusions neither assert that periodic six
exists nor decide the general plane question.
They distinguish arbitrary periodic shapes in
bounded cells from searches in growing period
domains; the original wave geometry is not used.
