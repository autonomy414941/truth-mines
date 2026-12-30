# An exponential thermal alternative on the homogeneous Wilson lattice

30 December 2026, w-8b4e. Paper theorem for review. The hypotheses
involve one **shape ratio** on the cube, with no smallness or
boundedness assumption on the heat trace. The unconditional
conclusion for the ordinary defect uses a separate argument on
the vacuum. We use [DiagonalArray](DiagonalArray.md),
[DirectedRuns](DirectedRuns.md), [SpatialStop](SpatialStop.md) and
the winding and transfer papers cited below.

## 1. Results

Consider the homogeneous periodic four-dimensional SU(2) Wilson
model, \(b>0\) the coefficient of the real quaternion trace.
For even side L use \(n=L/2\), time transfer P on the spatial
cube normalized to Perron root one, \(R(t)=\operatorname{Tr}P^t\)
and \(R_0(t)\) its neutral electric part. Write
\[
 \begin{split}
    D&=\log R(n)-\tfrac12\log R(L),\qquad
    \mathcal A=\log\frac{Z(2L,n,L,L)}{Z(L,L,L,L)},\\
    q&=\tfrac12(1-Z^-/Z),\qquad F=\log(Z/Z^-),\qquad p_0=R_0(L)/R(L).
 \end{split}
\]
Here \(Z^-\) is a single temporal center twist of the L cube.
All ordinary partitions in the shape ratio use identical real
coupling. By DiagonalArray (1), \(0\le\mathcal A\le2D\).

Along \(L\to\infty,\ (1+\log L+\mathcal A)/b\to0\) one has
\[
 \boxed{\begin{split}
    &\liminf q\ge13/50,\qquad
       \liminf F\ge\log(25/12),\qquad \limsup p_0\le1/2,\\
    &\liminf q\ge5/13,\qquad
       \liminf F\ge\log(13/3),\qquad \limsup p_0\le1/4
                            &&\text{if the odd part of L is bounded}.
 \end{split}}                                                               \tag{1}
\]
In particular there exists an absolute \(c>0\) such that at
all sufficiently large b and even L
\[
 F\le 0.040426\quad\Longrightarrow\quad
       L\ge e^{c b}\quad\text{or}\quad
       \frac{Z(2L,n,L,L)}{Z(L,L,L,L)}\ge e^{c b}.                            \tag{2}
\]
The latter implies \(D\ge c b/2,\ R(n)\ge e^{cb/2}\).
Even an unbounded number of states at time n is allowed in
(1). For instance \(\log R(n)=o(b)\) is enough with
\(\log L=o(b)\), since \(D\le\log R(n)\).

For every fixed M there exist \(A,C<\infty\) such that
\[
     D\le M,\quad b\ge A\log L
              \quad\Longrightarrow\quad
       g_I\le C/(bL)\qquad(\varnothing\ne I\subset\{1,2,3\})                 \tag{3}
\]
at sufficiently large even L. Here \(g_I\) is the lowest
deficit of \(1-P\) in sector I. In particular we have the
**unconditional** bound
\[
        \boxed{\displaystyle
         b\to\infty,\quad (\log L)/b\to0\qquad\Longrightarrow\qquad
                    \liminf D\ge\tfrac12\log 8.}                           \tag{4}
\]
In (4) bounded even sides \(L\ge4\) are also allowed.
The alternatives in (2) do not exclude magnetic entry at the
prescribed two-loop exponential side. No numerical claim about
c in that regime is made.

## 2. Matching the four triples

For (1) use the ordinary thermal law and the same independent
noisy observations of every positive link in four dimensions.
Apply SpatialStop to the four choices of time. For each triple
choose the windings based at zero, with the same prescriptions
under permutations of transverse coordinates. In the bounded
odd part case use the uniform grid. For each fixed h in that
paper the individual real coordinates have bounded extensions
of price \(C_h/\sqrt L\), agreeing on the good event. For
a winding or a pair of windings, their real parts and pair
inner products have extensions using only the union of their
tubes, since the common mixed frame for the two uses the
same base stencil. Extend from the projection as in MixedFibers
§5. These extensions respect gauge invariance and the indicated
characters under flat signs.

Write the real parts as \(a_i\), the imaginary parts as \(v_i\)
in a given section, and use
\[
              b_{ij}=v_i\cdot v_j,\qquad
                   T_{ijk}=\det(v_i,v_j,v_k).
\]
We claim that in the limit the four triples have the **same**
values of \(a_i,b_{ij}\) wherever the indices agree.
Consider a reading f of one or two windings in the section
normal to t. Its width W along another unused direction x
is at most \(32 s_J+1\). Use the ordinary version of the
reflected comparison DiagonalArray (7) for this one scalar
reading with \(a=W+1\), taking its initial center to time
\(-a\) and reflecting by \((x,t)\mapsto(-t,-x)\). This is
the same formula by translation, with the reflection about
the sum-zero plane. The reflected reading is centered on the
slice \(x=a\). In (7) we need the width bound only in x,
not in the winding directions. For fixed h and any fixed
threshold \(u>0\) the probability bound tends to zero:
the exponent is at most \(\mathcal A+C-c_h b u^2\).
Use (5) there with no closing shift, adding the conditional
Gaussian errors, to undo the two displacements of a steps,
in directions t and x respectively. Each costs a term tending
to zero in probability at fixed h. At zero the reflected
unextended prescription is exactly the corresponding one
in the other section. The winding directions were unchanged,
the two unused coordinates were exchanged and reversed, and
the centered shifts and connector orders have these symmetries.

Now send h to infinity slowly as in SpatialStop §7, using
a finite union for all these comparisons, the good events
and the approximation by conditional noisy expectations.
The latter has squared error at most \(C_h^2/(bL)\) for each
extension by Gaussian Poincaré. Its time variation over n
steps tends to zero by the ordinary Gaussian bound just used.
Take subsequential limits of the bounded readings and twist
ratios. We get common real parts and pair inner products, and
the seven actual trace coordinates of unit quaternions in
each respective triple. For bounded odd part the triples
commute by the period-square estimate in SpatialStop §7.
No assertion of a common three-dimensional realization of
all four imaginary vectors is needed.

## 3. Counting the possible flips

For each choice of time t and a subset of the other three axes,
the corresponding limiting temporal twist ratio is bounded
by the probability that the subset flip fixes the seven
coordinates of the triple, as in ThermalWindings (3). For
clarity the ordinary two-end density is proportional to
\(K(x,y)^2\) with \(K=P^n\) in the Haar representation. The
twist uses \(K(x,y)K(Cx,y)\) for a center flip C. Where the
conditional coordinate vector O satisfies
\(|O(x)-O(Cx)|\le u\), Cauchy bounds this contribution by the
ordinary probability of the same event, which is C invariant.
Else insert \((|O(x)-O(y)|+|O(Cx)-O(y)|)/u\) and use Cauchy
and invariance. The cost is at most twice the ordinary root
mean square variation divided by u. Take a closed-set limit
and then \(u\downarrow0\). Averaging all eight flips gives the
two stated bounds for \(p_0\) by the stabilizer calculation of
[JointWindings](JointWindings.md) §2.

For a single i to be eligible in the section normal to t,
it must have \(a_i=0\), \(b_{ij}=b_{ik}=0\) for the other
two axes j,k of the section, and \(T_{ijk}=0\). Thus if both
j and k are noncentral, their imaginary parts must be
parallel. Call i central for \(|a_i|=1\), traceless for
\(a_i=0\), and let K count noncentral entries among all four,
J the traceless ones. Let N be the total number of eligible
ordered pairs \((t,i)\). We have
\[
 \begin{array}{c|c}
 K &\text{upper bound for N}\\ \hline
 0,1,2&3J\\
 3 &\min(6,2J+{\bf1}_{J>0})\\
 4 &\min(4,3J).
 \end{array}                                                               \tag{5}
\]
In a triple of noncentral entries at most one can be eligible,
since two eligible ones would have orthogonal nonzero imaginary
parts and each would require parallelism of the other two.
For \(K=3\) there is one such triple and the other three have
at most \(2J\) eligible entries in total. Seven would require
\(J=3\) and pairwise orthogonality of those three imaginary
vectors by the three sections with central spectator. By the
**common** pair inner products, their triple determinant in
the remaining section would be nonzero. This proves (5).

For the scalar moments, for every nonnegative bounded Borel
function Y of the other three real parts,
\[
                             E[(4a_i^2-1)Y]\ge0 .                            \tag{6}
\]
Indeed use those three readings in the section \(x_i=0\).
They are measurable on the boundary for the reflection normal
to i. Use the exactly split version of the ith real trace of
SpatialStop §7. Given the boundary and any fixed choice of
routes, the reflected halves are independent copies and the
squared inner product of their two unit quaternions has
conditional mean at least \(1/4\) by MirrorStrip (7). Use the
mean-square comparison and §2 first on continuous Y and then
extend the resulting measure inequality to Borel sets.

Give index i a weight \(w_i\) of 12, 9 or 2 when the other
three entries are all central or traceless and contain
respectively zero, one or two traceless ones. Give it zero
otherwise. Then
\[
                 25 N+\sum_i w_i(4a_i^2-1)\le144 .                           \tag{7}
\]
For just central and traceless entries with J from zero to
three, the weighted term is respectively \(144,69,-6,-6\),
and use (5). With four traceless entries it is zero. With
at least two entries of neither type it vanishes and the
bound in (5) is at most five. With exactly one such entry
and \(J=0,1,2,3\), its contribution is at most \(36,27,6,0\)
respectively and (5) gives at most \(0,3,5,4\). This proves
(7). The scalar inequalities permit weights proportional to
\(3^J\) on each specified pattern with \(K=J\le3\), using
mutually orthogonal imaginary units for its traceless entries.
This is an arithmetic witness only.

All twelve one-bit twist ratios coincide by isotropy. Thus the
limiting ratio is at most \(E N/12\le12/25\) by (6)–(7).
For commuting triples use instead ThermalWindings §4, since
eligibility requires the other two entries of the section to
be central. Explicitly with u the indicator \(K=0\), v that
of \(K=J=1\) and w that of \(K=1,J=0\), one has
\(13N\le36+3(v-12u-3w)\) by cases. Equation (6) for all
other entries central gives \(E v\le12 E u+3E w\). This
bounds the ratio by \(3/13\). This proves (1) and gives
(2) by contradiction on sequences, taking both logarithms
in (2) smaller than \(b/j\) for arbitrarily large j if no
such c existed.

## 4. Returning to the ordinary seed

For (3) first take sequences \(\log L=o(b)\) with \(D\le M\).
Then \(\mathcal A\le2M\) and
\(R(L)\le R(n)\le e^{2M}\), the last by \(R(L)\le R(n)\).
The thermal slice probability dominates \(e^{-2M}\) times
the vacuum probability by its diagonal spectral sum. The
domination persists with observation noises and route
choices. All good-event failure and squared replacement
errors in SpatialStop can therefore be made arbitrarily
small for the vacuum by choosing a **fixed** sufficiently
large h depending on M and then increasing L.

Use three individually extended real traces with the displaced
tubes of [AllCharges](AllCharges.md) §4. On the ith winding
axis the other two tubes are centered at \(\lfloor L/4\rfloor\)
and lie inside the first open half. For each refinement the
conditional independent halves argument in (4) there gives
\(E[X(f'_i)^2]\ge(E X)^2/4\) under the vacuum for \(0\le X\le1\)
in that half, using the exactly split winding \(f'_i\).
With X a product of previous squared windings this gives lower
bounds \(1/4,1/64,1/16384\) on the second moments of the
respective products. Use the sufficiently accurate approximation
above, obtaining a fixed positive lower bound for all seven
products of extended traces. Each has price \(C_M/\sqrt L\)
and its required electric character. The conditional expectations
given true links retain this moment up to \(O_M(1/(bL))\)
and have the same order of one-step Dirichlet cost by the
vacuum Gram bound in SquareExclusion (5). This proves (3)
along the sequences, hence for some fixed A by contradiction.

In particular on any such sequence \(R(L)\ge8-o(1)\) by
taking the Lth powers of the eight leading eigenvalues. Thus
\(D\ge\tfrac12\log R(L)\ge\tfrac12\log 8-o(1)\). It suffices
to consider bounded D in proving a lower limit for D. For
bounded even L along \(b\to\infty\) the same argument uses
straight windings of projected noisy links. Their unit
versions already split, and radial failure is negligible by
a finite union. The Lipschitz costs are bounded for a bounded
set of sides. This proves (4).

**Checks.** Run **check_thermal_shapes.py** and the programs
listed in SpatialStop, together with **check_triple.py**,
**check_rotate_band.py** and **check_finite_clusters.py**.
The shape test includes all 81 type patterns, 6561 quaternion
arrays, a failure if the inner products on different sections
are decoupled, and the arithmetic witness to (7).
These are checks on the paper argument and do not establish
entry in the physical regime.
