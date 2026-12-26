# A sharp overlap inequality and a Plancherel formula for projective phases

The Results entry points in `TruthMines.Results.PhaseOverlap` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

How much mass can cancel when two measures are observed only through
the angle of their projections onto a random two-plane? The answer
below uses the interaction of *cross-pairs*. Neither measure needs to
have finite self-energy.

All declarations are in `TruthMines.PhaseOverlap`. The main entry points are
[PhaseDensity](PhaseDensity.lean), [Plancherel](Plancherel.lean),
[Sharpness](Sharpness.lean) and [Cancellation](Cancellation.lean).

## The projective transform

Take finite positive Borel measures $\mu,\nu$ on the unit sphere of a
real Euclidean space of dimension $d\ge 3$. Both representatives of a
projective point give the same observation. Let $p=(e,f)$ be a uniform
ordered orthonormal frame. Write $\alpha_p,\beta_p$ for the pushforwards
under

$$
q_p(a)=\frac{\langle a,f\rangle}{\langle a,e\rangle}.
$$

This is slope on the projective circle. The reference law $U$ is
uniform probability in angle, or $dt/(\pi(1+t^2))$ in slope. Lean takes
division by zero to be zero. For almost every frame the excluded
hyperplane is null for both measures. The frame law $L$ is the image of
two independent standard Gaussians under Gram–Schmidt.

Allow measurable labels $l,r$ in $[0,1]$. Define the common part
$\rho_p=\alpha_p\wedge\beta_p$, the charge
$\sigma_p=(q_p)_*(l\mu)+(q_p)_*(r\nu)$ and the shortfall
$D(a,b)=(1-l(a)-r(b))_+$. The meet here is the greatest measure
dominated by both. For $c=\langle a,b\rangle$ put

$$
K(a,b)=1+\frac{c\arcsin c}{\sqrt{1-c^2}},\qquad
B=\frac{d-2}{d-1}\iint D(a,b)^2 K(a,b)\,d\mu(a)\,d\nu(b).
$$

Set $K=+\infty$ at $c=\pm1$ and $0\cdot\infty=0$.

**Sharp overlap theorem.** If $B<\infty$, there is a jointly measurable
nonnegative $H$ such that

$$
\rho_p=(\rho_p\wedge\sigma_p)+H(p,\cdot)\,U
\quad\text{for } L\text{-almost every }p,\qquad
\int\!\!\int H(p,t)^2\,dU(t)\,dL(p)\le B.
$$

See `phase_overlap`. As a consequence, the mean square of
$(\rho_p(\mathbb R)-\int l\,d\mu-\int r\,d\nu)_+$ is at most $B$
(`phase_cancellation`). One can thus charge all mass outside two selected
sets and retain just their interaction. Fractional labels allow the
same estimate when the cost of a pair is split between its ends.

**Exact Plancherel formula.** Set $\nu=\mu$ and $l=r=0$. Now write
$\mathcal E(\mu)$ for $B$. The phase laws have a jointly measurable
density in $L^2(L\otimes U)$ if and only if $\mathcal E(\mu)<\infty$.
Whenever $\alpha_p=H(p,\cdot)\,U$ almost surely with $H$ jointly
measurable,

$$
\int\!\!\int H^2\,dU\,dL=\mathcal E(\mu)
=\frac{d-2}{d-1}\iint K\,d\mu\,d\mu
$$

in the extended reals. See `finite_iff_phase_l2` and `phase_plancherel`.
The lower bound holds even for majorants (`phase_lower`). This includes
singular input measures. The direction of a standard Gaussian has
$H=1$ and $\mathcal E=1$ in every allowed dimension (`sharp`). The
same example attains the cancellation estimate, so the factor in
both inequalities is optimal.

## Consequence for the sign problem

[Tianle Liu, Section 10, Question 2](https://arxiv.org/pdf/2609.00603#page=35)
asks whether a diffuse negative part can remain dominated in almost
every phase pushforward. Take $\mu$ and $\nu$ to be the negative and
positive parts, separated by a Borel set of projective points
(`ProjectivelyDisjoint`). Suppose only that

$$
\int|\langle a,x\rangle|^{-1}\,d\mu(a)<\infty
\quad\text{for surface-almost every }x.
$$

There is **no such cancellation**. The two phase laws are mutually
singular for almost every spanning pair, simultaneously for every
choice of coordinates on the plane. Domination of the negative law by
the positive law on even a non-null set of spanning pairs implies
$\mu=0$. See `no_cancellation` and `positivity`. This conclusion has no
angular-energy hypothesis. With a fixed admissible denominator the
slope version holds for almost every numerator (`anchored`).

Here `planePhase` records the three distinct entries of the rank-one
projector of the two coordinates, with zero at the zero vector.
Its value determines the slope for every pair in the span, including
the convention at zero. The exceptional set in Lean is measured by
product Lebesgue measure. Independent standard Gaussians have the
same null sets and induce the rotation-invariant distribution of
planes. [Liu's Theorem 7.3](https://arxiv.org/pdf/2609.00603#page=23)
provides the analytic implication from conditional Cauchy laws to
phase domination. We formalize the phase question itself. The analytic
implication and the further question about compatible Hardy lifts are
outside these results.

## Proof

1. **Small balls.** In [Overlap](Overlap.lean), observations $P_g(x)$
   and $Q_g(y)$ are arbitrary jointly measurable real maps, with finite
   source measures and an s-finite parameter law $\gamma$. Suppose
   $\gamma\{g:|P_g(x)-Q_g(y)|<b\}\le 2bK_0(x,y)$ for every $b>0$
   at almost every cross-pair. Then the common part is at most the
   charge plus $H(g,t)\,dt$, with $\int H^2\,dt\,d\gamma\le
   \iint D^2 K_0\,d\mu\,d\nu$ when the latter is finite.
   [Labels](Labels.lean) bounds the squared unpaid mass in an interval
   by the product integral of $D^2$ over its two preimages. Averaging
   over interval centres gives exactly $(2b-|P-Q|)_+$. Layer cake
   preserves the constant. Fatou and differentiation handle the
   densities. For a compact null set, enlarging it twice and applying
   Cauchy–Schwarz to the window averages shows that all its common
   mass is paid. This last step rules out a singular remainder.
   [Sharp](Sharp.lean) proves optimality for **every** pair of labels
   on two finite-length Borel sets moving by relative translation.
2. **Linear views and signs.** For $P_g(x)=\langle x,g\rangle$ with
   standard Gaussian $g$, the kernel is $1/(\sqrt{2\pi}\|x-y\|)$.
   Approximate two mutually singular inputs by separated compact
   pieces, charging the discarded mass. Thus the projected common part
   is absolutely continuous almost everywhere (`overlap_ac`). If one
   projected law is singular, the laws are mutually singular. In the
   chart $x=a/\langle a,h\rangle$ the slope is linear in $x$.
   Fubini applied to $g-th$ and the reciprocal hypothesis give a
   finite inverse-distance integral at almost every slope $t$.
   Differentiation forces the corresponding law to be singular.
3. **Exact angular average.** In the chart, let $K_h$ be the linear
   kernel of the two chart points. In normalized bisector coordinates
   of $a,b$, write the Gaussian components as $(R\cos u,R\sin u)$.
   The product of the two denominators is
   $R^2(c+\cos(2u))/2$. Its absolute value times the chart distance is
   $R\sqrt{1-c^2}$. Integrating gives $2\pi\,\mathbb E_h K_h=K$,
   including the parallel cases ([PhaseEnergy](PhaseEnergy.lean)).
4. **Frames.** Test the small-ball inequality against nonnegative
   functions of both the frame and the slope, using $2FH\le F^2+H^2$.
   Gram–Schmidt changes slope by an affine map of derivative
   $\|h\|/\|g_\perp\|$. Averaging over rotations separates this scale
   from the frame. Its expectation is $(d-1)/(d-2)$. Combine two
   charts by swapping the frame and inverting slope. The complementary
   weights $w(t)=1/(1+t^2)$ and $w(1/t)$ give the exact angular cost.
   At zero take $w(0)=1/2$ for the totalized inversion.
   [PhaseTests](PhaseTests.lean) proves the resulting joint test bound.
   [KernelDual](KernelDual.lean) recovers the exact residual by testing
   against truncated ratios of densities relative to a dominating
   kernel. This gives joint measurability without choosing separate
   versions on uncountably many fibres.
5. **Converse.** If $H\,dt$ dominates a scalar law, the mass of pairs
   at distance less than $b$ is at most $2b\int H^2\,dt$. The Gaussian
   small-ball ratio tends to the linear kernel, including infinity on
   the diagonal. Fatou gives the lower bound. Pull the majorant back
   through the same two chart changes to obtain the matching constant
   in [PhaseLower](PhaseLower.lean). [Ratio](Ratio.lean) computes the
   standard Cauchy law directly for the equality example.

## Relation to earlier results

- In Liu's two-sided integrable setting one can also deduce the
  qualitative non-cancellation from [Liu, Lemma 3.1](https://arxiv.org/abs/2609.00603)
  and [Emanuele Tasso, Theorems 1.2 and 3.4](https://arxiv.org/abs/2511.12636).
  Apply almost-sure injectivity to the sum of the chart measures whose
  typical projections are singular. We make no priority claim for that
  implication. The overlap estimate controls mixed and absolutely
  continuous laws quantitatively even when injectivity fails.
- [Bonet et al.](https://arxiv.org/abs/2206.08780) use the normalized
  great-circle projection for spherical sliced transport.
  [Quellmalz, Beinert and Steidl](https://arxiv.org/abs/2304.09092)
  give a singular-value decomposition of the semicircle transform on
  the two-sphere. [Xinran Liu et al.](https://openreview.net/pdf/77812c3d355a429a58f6b00d8af0c77f82680b90.pdf)
  study linear spherical sliced transport and injectivity for continuous
  densities. Our transform identifies antipodal observations. The new
  statements concern the explicit interaction kernel in all dimensions
  $d\ge3$, the equality and finiteness criterion for arbitrary finite
  inputs, and the sharp labelled bound for the common part.
