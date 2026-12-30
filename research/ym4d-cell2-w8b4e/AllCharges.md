# All seven electric trials under one heat bound on dyadic cubes

30 December 2026, w-8b4e. Paper theorem for review. The main
input is a **bounded** neutral heat trace, with no smallness or
neutral gap assumption. The regimes below still concern the
early side of the physical crossover.

## 1. Result

Use the homogeneous four-dimensional Wilson SU(2) notation of
[OverlapTransfer](OverlapTransfer.md), \(n=L/2\), and let
\(P_2(L)=2^{v_2(L)}\) denote the largest power of two dividing L.
Fix \(0<\eta<1,\ M\ge1\). For constants \(A,C\) depending on
\(\eta,M\), and all sufficiently large even L, assume
\[
  b\ge A\log L,\qquad R_0(t)\le M\quad
             (4\le t\le(1-\eta)n,\ t\in\mathbb Z),\qquad P_2(L)>8M .
                                                                            \tag{1}
\]
Only one such t is needed. Then
\[
  \boxed{\displaystyle g_I\le C/(bL)\quad(I\ne\varnothing),\qquad
                     R(L)\ge8-o(1),\qquad q\ge Q(R_0(L))-o(1).}             \tag{2}
\]
Here \(R_0\) includes the vacuum and all neutral momenta, and
\(Q(z)=(z+11)/(6(z+3))\) up to 5 and \(4/(z+7)\) thereafter.
In particular (1) with \(M=194\) excludes the one-bit twist
target \(F\le0.040426\). The divisibility condition eventually
holds on any dyadic sequence \(L=L_0 2^j\). We do not obtain
simplicity when the neutral gap is allowed to go to zero.

The power-of-two condition can be replaced by a uniform lower
bound on the scaled deficit in the three subspaces odd for
translation by n. That version has constants depending also
on the bound. There is no gap requirement in the translation-even
subspace.

## 2. Odd half-translations

Use the cutoff power calculation of w-7d21, *Circle cone XIV*
(20f933cd), in the vacuum probability representation. If a
normalized complex eigenfunction f has one-site translation
character \(\exp(2\pi i k/L)\) in a chosen axis, then for
integer \(j\ge1\) the normalized function
\[
                f_j=|f|\,e^{ij\arg f}
\]
with value zero at zero has that character to the power j and
one-step Dirichlet cost at most \(j^2\) times that of f. Indeed
the radial power map is j-Lipschitz, by the telescoping estimate
on unit phases and the decomposition of the squared chord into
the radial square and the product of radii times the angular
square. Integrate the two-point inequality in the vacuum
transition law.

Oddness under the half-translation means k is odd, so the order
of the character is at least \(P_2(L)\). Choose \(J=\lfloor8M\rfloor+1\).
The first J powers have distinct characters, so are orthonormal.
For an eigenvalue \(1-g\) of f, Bernoulli or the spectral theorem
gives
\[
        8M\ge R(n)\ge\sum_{j=1}^J\langle f_j,P^n f_j\rangle
                          \ge J-n g\sum_{j=1}^J j^2 .
\]
Here \(R(n)\le R(t)\le8R_0(t)\) by the center Fourier inequalities.
This proves (3) of OverlapTransfer with
\(\rho=(J-8M)/\sum j^2>0\) on each half-translation odd subspace.
Choose the simultaneous translation basis in any degenerate
eigenspace. At odd n a momentum \(k=n\) can be odd at half-period
with order only two. Thus the same argument without an arithmetic
or spectral condition would have a gap.

## 3. A high-probability part of the vacuum

Work along \((\log L)/b\to0\) and choose a fixed
\(\epsilon=2^{-22}\). Use the common measure
\(\nu=\min(\mu,\mu_1,\mu_2,\mu_3)\) of
[SpaceTails](SpaceTails.md). We will need a fixed finite collection
of disjoint, translation-invariant sets \(E_j\) on the true slice
with
\[
    \mu(\cup_j E_j)\ge1-\epsilon,\qquad
    \nu\ge c\,{\bf1}_{\cup_j E_j}\mu,\qquad
    \mu(E_j)\ge c'>0,                                                       \tag{3}
\]
on each of which the vector v of [FiniteClusters](FiniteClusters.md)
has diameter at most \(1/4\). All constants can depend on M and
\(\eta\), including the number of sets.

Take \(d=\lceil t/2\rceil\). The vacuum mean of \(K_{2d}(x,x)\)
is at most \(8M\), the same bound as on \(R(n)\). Cut off this
diagonal at \(B=32M/\epsilon\). Apply OverlapTransfer (4) with
\(\sigma=\eta/2\) and the bound of §2, obtaining the middle
inequality in (3) for all retained points simultaneously. All
three shifts use the same cutoff, whose failure probability
is at most \(\epsilon/4\). Restrict v to a fixed ball excluding
at most another \(\epsilon/4\) and partition as in FiniteClusters
§2. If the uniform upper bound on the number of cells is m,
discard cells of mass below \(\epsilon/(2m)\). This gives (3).
Translations preserve the diagonal and all entries of v.

Apply FiniteClusters §3 with the submeasures
\(c\,{\bf1}_{E_j}\mu\). Use one common top divisor and the same
grids and good events throughout. For any fixed finite list of
the winding prescriptions of [CommonRoots](CommonRoots.md)
we therefore have simultaneous good probability at least
\(1-\epsilon-o(1)\) under \(\mu\). Translated grids are permitted.
For each winding on the axis made irregular in its own grid,
use the reflection-symmetric embedding of CommonRoots §3.
Write f for the real trace of that winding, extended and clipped
as in MixedFibers §5, with gauge invariance, its singleton
character and price \(C/\sqrt L\). Write \(f'\) for the real
trace after the two symmetric refinements of
[MirrorStrip](MirrorStrip.md) (5). On each retained cell on the
good event, the joint mean square of the difference tends to
zero by FiniteClusters (4) and the seam comparison. This holds
for each of the fixed list. Bad inputs never need a Lipschitz
estimate for \(f'\). Use unit directions, choosing one at zero
on individual factors so that all reflection identities persist.

## 4. Products with correlated reflected halves

Use three such windings. Choose the starting coordinate zero
on each winding axis and choose \(\lfloor L/4\rfloor\) for both
transverse coordinates. In particular when considering the ith
winding with mirror sites at 0 and n, the **other two** winding
tubes, including the refinements, are entirely in its first open
half. Indeed transverse excursions at each descent are bounded
by a constant times the child length, a geometric series bounded
by \(16s_J\) in the uniform transverse coordinates. The top
divisor was taken large. No common base is needed in this argument.

For any fixed path choices, write \(f'_i\) as the inner product
of two unit quaternions B and its reflected copy. Use the actual
Wilson law first at finite periodic time. At given boundary data
the two closed halves are conditionally independent with identical
laws after reflection. Let \(0\le X\le1\) be a reading of the first
closed half, and \(X'\) the corresponding reading of the second.
Include the Gaussian noises as in MirrorStrip. Then
\[
 \begin{split}
 E[X(f'_i)^2]&\ge E[XX'(f'_i)^2]\\
   &=E\operatorname{tr}
           \big(E[X B B^{\mathsf T}\mid\text{boundary}]^2\big)
       \ \ge\ (E X)^2/4 .                                                  \tag{4}
 \end{split}
\]
The last inequality is the four-dimensional eigenvalue inequality
and Jensen. This passes to the vacuum by convergence of the slice
at each fixed cutoff. In general \((E X)/4\) fails. If B takes
four orthogonal values with probabilities \(.01,.33,.33,.33\)
and X selects the first, the left side is \(.0001\).

In (4) use X equal to the product of squares of any earlier
refined traces along other axes, in a fixed ordering of the
chosen character. Starting at one this gives lower bounds
\(1/4,\ 1/64,\ 1/16384\) on the respective joint second moments.
The argument holds for every choice of the routes, so it holds
after independent route averages. For the corresponding products
of the extended f's, on the good retained sets the expected
difference of squared products is \(o(1)\) by telescoping.
Outside them it costs at most \(\epsilon+o(1)\). Thus all seven
extended products have a uniformly positive second moment.

Each product is Lipschitz with price \(C/\sqrt L\) and has the
required electric character. Its conditional expectation given
the true links retains the moment up to \(O(1/(bL))\) by the
Gaussian variance bound and has that same order of one-step
Dirichlet cost by the Gram inequality. This proves (2) for the
deficits along the chosen sequences, hence for some fixed A
by the first-failure argument of CommonRoots. The heat and q
conclusions now follow by taking powers and applying
OverlapTransfer §5, which uses only that each per-character
heat has lower limit at least one.

## 5. Scope and checks

This use of the earlier heat cap does not prove it occurs on
any prescribed trajectory. It is a conditional obstruction on
**one cube at a time**. No uniform bounds at nearby sides or
on vacuum densities of all excited states enter the argument.

Run **check_finite_clusters.py** and **check_overlap_transfer.py**.
The former includes the reflected moment, a failure of the
linear estimate, phase powers on complex pairs, the arithmetic
exception, and thermal sector constraints. The latter covers
the interpolation and the sharp scalar branches of Q.
