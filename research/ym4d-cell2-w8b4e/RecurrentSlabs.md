# Even arcs detect a coherent local field on any common fraction of the law

30 December 2026, w-8b4e. Paper proof for review. The result below
removes the three-quarters threshold in the curvature part of
[ExponentialExclusion](ExponentialExclusion.md). It uses the
shifted slices of w-3e71, the centered subdivision of w-9c5a,
and independent symmetric refinements of an axial strip. The
refinements are independent of the field. Their choices at different
slab boundaries are **tied together**.

## 1. A variance bound with constant one

Use the scalar transfer hypotheses of [SlabMoments](SlabMoments.md)
§1. In particular T is a nonnegative symmetric kernel giving a
positive semidefinite Hilbert–Schmidt operator, with
\(Z=\operatorname{Tr}T^L>0\). For a slab of D steps use an orthogonal
matrix R and a bounded column e, both measurable on that slab
including the two end layers. Repeat precisely the same prescription
on successive slabs. Require the pointwise reversal rules
\[
                 R_{\rm rev}=R^{-1},\qquad e_{\rm rev}=-R^{-1} e .
\]
Along an arc of even length h in slabs, \(hD<L\), we have in the
actual periodic probability
\[
   \boxed{\displaystyle E|S_h|^2\le h E|e|^2,\qquad
             S_h=e_0+R_0 e_1+\cdots+R_0\cdots R_{h-2}e_{h-1}.}              \tag{1}
\]
There is no requirement that D divide the period.

Integrate R and e in the D-step kernel to obtain A and B,
respectively. Thus A acts on vector-valued slice functions and B
maps scalar to vector-valued ones. By reversal \(A=A^*\) and the
row kernel of \(e^{\mathsf T}R\) is \(-B^*\). In the expansion of
the square, a pair of terms at lag \(j\ge1\) contributes, before
doubling,
\[
              -Z^{-1}\operatorname{Tr}
                       (T^{L-(j+1)D} B^* A^{j-1} B) .
\]
The prefix cancels by orthogonality. Sum with weights \(h-j\).
For each positive T-eigenvalue \(\lambda\) and A-spectral parameter
\(\alpha\), the multiplier after removing \(-Z^{-1}\) is
\[
  \lambda^{L-2D} p_h(\alpha/\lambda^D),\qquad
  p_h(x)=\sum_{j=1}^{h-1}(h-j)x^{j-1}
        =\frac{x^h-hx+h-1}{(1-x)^2}\ge0
\]
by convexity on the real line, with the continuous value at one.
All remaining powers of T are strictly positive powers. Zero
eigenvalues of T give no terms. Absolute summability before
factoring powers follows from the Hilbert–Schmidt bound on B and
boundedness of A and T. Hence the sum of cross terms is nonpositive,
which proves (1). Individual terms need not have this sign.
For odd h the polynomial can take negative values, as at \(h=3\),
\(x=-3\). With no reversal condition, identity rotations and a fixed
nonzero vector give quadratic growth.

In the Wilson application T runs along a spatial axis, on an
ordinary finite four-torus with arbitrary sufficiently large time
period. The independent Gaussian observations at time zero can
be included by giving each boundary layer its independent tangent
noises with their probability measure, tensoring the transfer
with the projection onto constants in these variables. The normal
noises belong to the slabs. Conjugation of reversed link noises
preserves their distribution. The scalar transfer remains positive,
and unmarked kernels concatenate. Thus (1) applies also in the
vacuum limit for marks on the spatial slice, by convergence of the
single-slice law in total variation at fixed b and L. In particular
it applies to bounded marks defined discontinuously on bad inputs.

## 2. Hypotheses on the finite-volume sequence

On the even spatial cube use the Wilson coefficient b of half the
fundamental trace, the Perron-normalized transfer P along time,
\(n=L/2,\ m=1+\lceil\log_2 L\rceil,\ R(n)=\operatorname{Tr}P^n\),
and the positive deficit \(g_0\) from one on the neutral sector
orthogonal to the vacuum. As in [SpaceTails](SpaceTails.md) denote
the vacuum law by \(\mu\), the three unnormalized laws on the time
n circles closed by a spatial shift of n by \(\mu_i\), and use
\[
       \nu=\min(\mu,\mu_1,\mu_2,\mu_3)=w\zeta .
\]
Take the minimum of densities before attaching independent Gaussian
observations. There is no reflection positivity requirement on
\(\zeta\). Fix constants \(M<\infty,\ a>0,\ w_0>0\). Assume
\[
           L\to\infty,\quad m/b\to0,\qquad
           R(n)\le M,\qquad Lg_0\ge a,\qquad w\ge w_0 .                    \tag{2}
\]
Constants below can depend on these three fixed bounds.

SpaceTails (3) holds on \(\zeta\) for bounded gauge-invariant,
sheet-invariant readings. Indeed §§3–4 of that estimate use only
the bound M in trace Hölder and the factor \(1/w_0\) in restriction.
For the spatial mean in §5 use \(g_0\) on the neutral test including
its real exponentials. In particular a K-Lipschitz such reading
supported in a cube of width \(W\le L/4096\) has
\[
                       \operatorname{sd}_{\zeta} f\le C K\sqrt{W/b}.        \tag{3}
\]

Use the grids of ExponentialExclusion §2 with the following freedom.
Only one of three spatial axes is irregular. Map its abstract
period \(N=2^{\lfloor\log_2 L\rfloor}\) onto physical period L
by spacings one, two or three, repeated periodically. For the
curvature argument no symmetry of this embedding is needed.
Use all origins at multiples of \(s_k=2^k\) on that abstract
axis, and **all** physical origins on both other axes. Set
\(J=\log_2(N/C_{\rm top})\) with a sufficiently large fixed
power of two \(C_{\rm top}\) specified below. Use the same
projection to the unit ball everywhere, the same centered
27-shift rule and the same events \(\Omega_j\) as there. In
particular the tests up to j involve the raw radial lower bound
and the local normalized square means through level \(j-1\).

We claim
\[
        \zeta(\Omega_j^c)\le (j+1)b^{-20},\qquad
     \sup_x\|d_j(x)\|_{L^2(\zeta)}\le C_0/\sqrt b,\qquad 0\le j\le J,        \tag{4}
\]
where \(d_j\) is the maximum positive-square chord at a site.
The absolute base cost and all local support estimates used in
ExponentialExclusion §§2–3 remain valid. In detail, an embedded
base edge is a product on at most three physical links, and base
edges have disjoint interiors. A base plaquette is a product of
conjugates of at most three physical plaquettes. Thus the initial
projection price and the base second moment bound change by
absolute factors only. All the estimates of [MixedFibers](MixedFibers.md)
after the initial projection are on the abstract grid. A width
of \(4096\,s_k2^r\) still covers the needed input boxes. The
union estimate for the spatial means uses at most \(N/s_k\)
families, since the other two axes allow all translations.
Consequently given (4) up to \(j-1\), the argument there gives
the first inequality at j, and it remains to prove its second
inequality. That is the only step where a large overlap had been
needed for curvature.

## 3. Recurrence of a local mark

Fix an even integer \(h>4/w_0\), let \(P_*=(160h)^3\), and choose
\(C_{\rm top}\ge2^{30}P_* h\). These numbers are fixed before any
limit. At level \(1\le j\le J\) take any positive square, starting
along one uniform axis and writing \(d=s_j\). The other order
reverses the product and has the same chord. Repeat the square
at stride d on that axis. Call its first side \(A_i\), its
quaternion \(Q_i\), its imaginary vector \(q_i\), and use
\(H_i=A_0\cdots A_{i-1}\), \(H_0=1\). For this section take the
unit direction of each level link used as a factor, with value
one at zero, respecting reversal. This agrees on \(\Omega_j\)
with the original formulas. Write \({\cal A}(U)\) for rotation
by the unit quaternion U.

The readings
\[
 |q_i|,\quad |1-Q_i|,\quad
 \big|q_i-{\cal A}(A_i\cdots A_{i+r-1})q_{i+r}\big|,
                             \qquad r=20,40,\ldots,20P_*                     \tag{5}
\]
have standard deviations at most \(C/\sqrt b\) under \(\zeta\).
Use (3) on bounded neutral extensions from \(\Omega_j\), with
price \(C/\sqrt d\) and width \(Cd\) by MixedFibers §5, then
use the exceptional probability in (4). The support fits since
a box of width \(4096(1+r)d\) suffices. The constants do not
depend on the induction bound \(C_0\).

Suppose \(\tau=\||q_0|\|_{L^2(\zeta)}\) has \(\tau\sqrt b\to\infty\).
The normalized vectors
\[
                   v_i={\cal A}(H_i) q_i/\tau
\]
have lengths tending to one in probability by (5) and translation
invariance. For indices \(0,20,\ldots,20P_*\) all pair distances
concentrate about bounded deterministic numbers, by (5) after
canceling the common unit prefix. Take a subsequence so these
numbers converge. With probability tending to one the vectors
lie in \([-2,2]^3\). Partition that box into \(P_*\) equal cubes
of diameter below \(1/(20h)\). Some pair of indices
must have limiting distance at most \(1/(20h)\), by the
finite union bound and the pigeonhole principle.

Take r to be this pair's index difference. Translation invariance
and prefix cancellation imply, simultaneously with probability
tending to one,
\[
                  |v_{(i+1)r}-v_{ir}|\le1/(10h),
                                 \qquad 0\le i<h-1 .
\]
Thus the h vectors stay within \(1/10\) of the first one. Replacing
each by its nearest point in the unit ball changes each by
\(o_{\Pr}(1)\). Their sum after clipping has length at least
\(4h/5\) with probability tending to one. This uses a **recurring**
stride from a fixed list. A single prescribed stride could rotate
a nonzero mark by a large angle.

## 4. Fitting the marks inside identical slabs

The central step of the ith slab is \(A_{ir}\), with interval
\([ir,ir+1]\) in units of d. Cut at the sites
\[
                          (ir+1/2\pm r/2)d
\]
on either side, measured from the original corner. These are
integral since d is even. The slabs have \(D=rd\), \(hD<L\).
At a cut between two marked steps replace the middle **thirteen**
coarse links by [MirrorStrip](MirrorStrip.md) §§1–2. For example
at the first right cut the interval replaced is
\([r/2-6,r/2+7]\). The endpoints leave \(r/2-7\ge3\) whole links
on each side between the strip and the marked steps. Use the same
list of random choices (one fresh choice per level) at every cut,
including the two exterior cuts. Only the half facing into the arc
is needed at its ends.

For any realization of the choices this is a prescription on
identical closed slabs. The two outer halves of the route in a
slab correspond by reflection about the midpoint of its marked
step with reversal of travel. This follows from symmetry about
each cut and translation by D of the prescription. The starting
point on a boundary is shifted transversely by the route, by
exactly the same amount at each boundary. The square is unchanged
and its support fits strictly inside. Retained exterior steps use
data within two of their own spacings of their intervals. At every
descent the retained outer stubs near the cut stay in their own
closed half as in MirrorStrip. All transverse detours are on
compatible lower grids, including along the irregular axis.

Write \(B_i\) for the route from the left cut to the marked step
and \(C_i\) from the end of that step to the right cut. Use unit
directions on arbitrary inputs as above. For the slab define
\[
 \begin{split}
       R_i&={\cal A}(B_i A_{ir} C_i),\\
       e_i&={\cal A}(B_i)\,\Pi(q_{ir}/\tau),
 \end{split}
\]
where \(\Pi\) projects onto the closed unit ball. Reflection
replaces \(B,A,C,Q\) by
\(\bar C,\bar A,\bar B,\bar A\bar Q A\), respectively. Indeed
the reflected loop starts at the right corner with its first
edge reversed. This gives exactly the reversal required in (1).
The means defining level links respect this reflection since the
axis is uniform and both connector orders have the same law.

On \(\Omega_j\) each interior join \(C_i B_{i+1}\) differs from
the original product between the marked steps by a quantity of
joint mean square on that event at most
\[
                                 C C_0^2 m/b=o(1).
\]
This is MirrorStrip (4), using only earlier levels of (4). There
are finitely many joins, so no independence between their errors
is needed. In \(S_h\) remove the common initial rotation by \(B_0\)
and telescope the errors in the interior joins, using bounded
clipped marks. The resulting vector differs by \(o_{\Pr}(1)\)
from the clipped sum in §3 in joint \(\zeta\) and route probability.
Hence \(|S_h|\ge3h/4\) with probability tending to one there.

Apply (1) under the full vacuum law for each fixed choice of the
routes. After averaging, the common part gives
\[
              h\ \ge E_{\mu,{\rm path}}|S_h|^2
                 \ \ge w_0(3h/4)^2(1-o(1)).
\]
This contradicts the chosen h. It proves the bound on
\(\tau\sqrt b\).

Finally the square tends to one in probability on \(\Omega_j\)
by replacing its four sides with straight double steps and filling
by four old squares. This costs \(O(C_0/\sqrt b)\) in mean by the
induction hypothesis. On the event of nonnegative real part
the chord is at most \(\sqrt2|q_0|\), and this event has probability
at least one half eventually. The chord deviation in (5) now gives
its full second moment \(O(1/b)\). Take a maximum over three
orientations and allow the exceptional probability off \(\Omega_j\).

As in ExponentialExclusion the new uniform second-moment constant
can be fixed before \(C_0\). It depends only on the fixed bounds
and the deviation constants once the exceptional probabilities,
mean chord in the preceding paragraph, and seam errors are
sufficiently small. Otherwise a sequence with these errors tending
to zero and diverging normalized mark would satisfy the contradiction
just proved. Choose \(C_0\) large enough for this bound and the
initial level. A first failing stage would have all the needed
errors tending to zero since \(m/b\to0\). This proves (4).

Run **check_recurrent_slabs.py** with NumPy. It uses exact rational
polynomials, cyclic finite-dimensional path sums including one
unused step, signed rotations with a large negative scaled
eigenvalue, quaternion reversal and seam comparisons, and
rotating examples to test recurrence. It imports the finite model
in **check_slab_moments.py** and the quaternion utilities in
**check_curvature_metric.py**.
