# Energy estimates for scalar waves on compact spatial slices

**Approved track:** `lorentzian-einstein-pde` (hyperbolic PDE). This is classical
infrastructure, not a claim about an open problem or about existence for the Einstein equations.

## The equation and its energy

Let `T` be an open time domain, and let `Σ` be a compact smooth Hausdorff real manifold with a
fixed finite Borel measure `μ`. A positive kinetic mass density `ρ(t,x)` and a positive symmetric
spatial cometric `A(t,x)` act on the actual spatial differential. We use the sign convention
`∂t(ρ ∂t u) − div_μ(A du) = f`. The equation is tested against **every** compactly supported
C¹ scalar spatial test. Thus no pointwise divergence, integration-by-parts conclusion, or
energy identity is an input. On a manifold with boundary this is a variational condition on the full test class; it does not imply classical zero normal flux for an arbitrary finite Borel measure, which may even vanish near the boundary. A classical Neumann interpretation additionally needs a suitable volume measure, trace regularity and an integration-by-parts theorem. Each of the three weak pairings must be integrable; totalization of a nonintegrable Bochner integral cannot qualify.

The coefficients are real-time families. The equation, field regularity and conclusions are only required on the stated open time domain.

Write `v = ∂t u`. For a wave with one strongly time-differentiable spatial jet, the module proves

```text
E(t) = ½ ∫Σ [ρ v² + A(du,du)] dμ,
E′(t) = ∫Σ [f v + ½ ∂t A(du,du) − ½ ∂tρ v²] dμ.
```

For zero forcing, `−∂tρ ≤ Kρ` and `∂t A ≤ K A` imply
`E(t) ≤ exp(K(t−s)) E(s)` whenever `[s,t] ⊆ T`. The coefficient variation terms
have opposite signs because it is *momentum* `ρ v`, not velocity alone, that is differentiated
in the PDE. The statement is local in time and does not assume a global solution.

**Proof route.** Take one time derivative of the time-dependent bilinear form, applying the product rule in each spatial-jet argument.
Power integrability is derived from the three weak pairings at the velocity, not assumed separately. On a compact time neighborhood times the compact slice, the resulting continuous scalar
derivative has a uniform integrable majorant. Differentiate the Bochner integral under that
bound, test the weak equation with the actual velocity, and subtract the two integrands.
For the exponential bound, apply the pointwise coefficient inequalities, integrate, and use
the sign of the derivative of the integrating factor times the energy.

## From spacetime tests to energy

`SpacetimeWeak.lean` does not assume the equation on each time slice. In
`IsSpacetimeWeakWaveOn`, test with any product `η(t) φ(x)`, where `η` is smooth with
compact support inside `T` and `φ` is an arbitrary compactly supported C¹ spatial test.
The time derivative acts on the **test**, not on the solution's momentum.
For solutions with continuous primitive coefficient and solution contractions and a
strong time jet, `weakWaveOn_of_spacetime` differentiates the spatial momentum integral,
integrates by parts in time, and applies the distributional fundamental lemma.
Continuity upgrades almost-everywhere equality to the equation at **every** time in
`T`. Thus `spacetimeWaveEnergyBalance` proves the same work identity directly for
this spacetime-tested formulation. Sufficiency of separated tests in this theorem is
not a density claim about all test functions or a low-regularity existence theorem.

## Integration with the geometry side

`NormalSlice.lean` imports the shared [Lorentzian metric](../../Geometry/Lorentzian/Basic.lean).
For a smooth orthogonal spacelike slice family it derives the inverse of the induced spatial
metric from strict positivity. Write `N` for the proper-time speed (lapse) and `ν` for the
spatial volume factor relative to a reference **metric**. For every basis of the spatial
tangent space, the formal proof gives `ν² |det h_ref| = |det h_t|`, where the Gram matrices
are those of the actual pulled-back metrics. Both coefficients are intrinsic:

```text
ρ = ν / N,      A(flat(w), ξ) = (N ν) ξ(w).
```

`NormalAction.lean` starts instead from stationarity of the **spacetime metric action**.
The formal metric dual of a time/spatial covector is an actual spacetime tangent vector;
duality is proved on all temporal-plus-spatial directions. Its metric contraction times
`N ν` is exactly `−ρ τ σ + A(ξ,ζ)`. Differentiating the actual product test gives its
time and spatial components, not postulated factors. Thus
`stationary_wave_energy_balance` derives the energy law from vanishing of the first
variation of the Lorentzian metric action, with the physical source weighted by `N ν`.
No slice equation or coefficient-level weak equation is assumed in this specialization.

The fixed reference integration measure is explicit. When it is the reference slice
volume, `N ν` is the spacetime volume factor relative to that measure and Lebesgue time.
For any other finite Borel measure this is a weighted variational equation; it need
not equal the canonical d'Alembertian. This package does not construct a canonical
reference Borel measure from charts, infer all solution-jet regularity from a second-order
covariant PDE, or claim a nonzero-shift formula or quasilinear local existence.

## Classical solution regularity

On a boundaryless slice, `SmoothWave.lean` derives the full kinematic jet from the
ordinary joint C² condition on the open time cylinder. Velocity and acceleration are
the actual successive time derivatives; the spatial derivative of velocity is the
time derivative of the spatial differential by symmetry of the second Fréchet
derivative in the actual manifold chart. The local interchange also works at interior
points of manifolds with boundary. The geometric theorem
`classical_stationary_wave_energy_balance` therefore needs no separate velocity,
acceleration, or mixed-derivative assumption. Coefficient derivatives and scalar
contraction continuity remain explicit analytic hypotheses.

## Local energy and finite speed of propagation

For a C¹ spatial function ψ and a speed c ≥ 0, let U(r) = {x : ψ(x) < R − c(r−s)}.
Assume A(dψ,dψ) ≤ c²ρ, and the same coefficient-growth bounds as in the global
energy estimate. A regular wave may have arbitrary forcing **outside** U(r); inside
U(r), its forcing is zero for r in the closed slab [s,t].
[FinitePropagation.lean](FinitePropagation.lean) proves the quantitative local inequality

    ∫_{U(t)} e(t) dμ ≤ exp(K(t−s)) ∫_{U(s)} e(s) dμ.

Here e = (ρv² + A(du,du))/2. No regularity or measure-zero condition is imposed on the
level boundary. The proof in [WaveMultiplier.lean](WaveMultiplier.lean) tests the actual
weak PDE with a moving weight times velocity. The sharp flux bound follows from positivity
of A on c·du ± v·dψ; dominated convergence removes the smooth weights.

If μ assigns positive measure to every nonempty open set, zero initial displacement and
velocity on U(s) give zero displacement **and** velocity on U(t). Without full support the
integral bound still holds but it need not determine fields on an unobserved open set.
In [NormalFinitePropagation.lean](NormalFinitePropagation.lean),
`NormalSpacelikeSlices.stationary_wave_domain_of_dependence` derives this conclusion from
the Lorentzian action with its **physical** source. The intrinsic speed bound is
N² h⁻¹(dψ,dψ) ≤ c²: the positive relative slice volume cancels, so the characteristic
bound is independent of the reference slice. This is a sublevel-set theorem in a normal
(zero-shift) slicing; it is not the causal-support and global-existence theorem on every
globally hyperbolic spacetime.

## Literature and related Lean work

- Michael E. Taylor, [*Partial Differential Equations I*](https://link.springer.com/book/10.1007/978-3-031-33859-5),
  chapter 2, §§5 and 8, energy estimates for hyperbolic equations.
- John K. Hunter, [*Notes on Partial Differential Equations*, chapter 7](https://www.math.ucdavis.edu/~hunter/pdes/ch7.pdf),
  the weak wave equation and the energy method.
- Yvonne Choquet-Bruhat, [*Introduction to General Relativity, Black Holes, and Cosmology*, VIII.12.2](https://academic.oup.com/book/56195/chapter/443488559),
  wave energy on a sliced Lorentzian manifold.
- [PDEAtlas, §7.2](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Transport-and-Classical-Waves/)
  includes Theorem 7.50 for a Euclidean, autonomous semilinear energy; [§7.3](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Weak-Waves-and-Evolution/)
  includes Theorem 7.72 on weak Galerkin existence in a Gelfand triple, and its Galerkin energy calculation for an autonomous
  stiffness form. The present target instead retains the derivatives of both the kinetic
  density and the spatial cometric on an actual manifold slice.


For the local argument see B. Yan, [*Partial Differential Equations*](https://users.math.msu.edu/users/yanb/849-full-note.pdf),
§4.5, Theorem 4.19. Its proof uses the subcharacteristic bound (4.29); its stated theorem
specializes to the eikonal equality (4.30) away from the vertex. Our fronts are globally C¹,
so no singular distance function at a cone vertex is claimed.
C. Bär, N. Ginoux and F. Pfäffle, [*Wave equations on Lorentzian manifolds and quantization*](https://arxiv.org/abs/0806.1036),
Theorem 3.2.11, give the broader existence, uniqueness and causal-support theorem.
For the flat Euclidean result in Lean, compare [PDEAtlas, §7.2](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Transport-and-Classical-Waves/).

### Varying-inertia variational Cauchy problem

[`CauchyWellPosedness.lean`](CauchyWellPosedness.lean) proves
`variationalWaveCauchyWellPosed_holds`: on every finite slab and every dense
injective Hilbert pair `J : V →L[ℝ] H`, one bounded linear map takes **all**
finite-energy data and Bochner L² forcing to the unique distributional energy
solution. Both incoming traces are encoded in the integrated equations in
[`VariationalCauchy.lean`](VariationalCauchy.lean). The inertia acts on H and
may vary in time; the spatial form on V may have a kernel. The coefficient
hypotheses are explicit (operator-norm C¹, symmetry, positive inertia,
Gårding control and relative variation). No solvability, estimate on solutions,
Galerkin limit or separability of the ambient Hilbert spaces is postulated.
The target retains a dense embedding for the standard Gelfand triple; the
uniqueness argument itself needs only injectivity. Relative variation is more
restrictive than the signed Gårding bound alone: a nonnegative scalar
stiffness `(r−r₀)²` has unbounded relative derivative near its interior zero.

The forward primitive supplies the integrated graph estimate
([`CauchyPrimitive`](CauchyPrimitive.lean), [`CauchyCoercivity`](CauchyCoercivity.lean),
[`CauchyTrajectory`](CauchyTrajectory.lean), [`CauchyObservability`](CauchyObservability.lean)).
Hahn–Banach on the observed test image and a nonzero-displacement endpoint lift
give existence ([`CauchyRepresentation`](CauchyRepresentation.lean),
[`CauchyExistence`](CauchyExistence.lean)).
The pivot displacement and dual momentum have honest Bochner primitives
([`CauchyMomentum`](CauchyMomentum.lean)). Their absolutely continuous product
permits the backwards uniqueness test without assuming that a rough field is a
smooth test ([`CauchyUniqueness`](CauchyUniqueness.lean)). The closed graph of the
actual weak equations gives continuous dependence.

[`CauchySpacetime.lean`](CauchySpacetime.lean) proves the separated interior test
identity on the full time line and specializes it to the existing manifold
`IsSpacetimeWeakWaveOn` predicate. The comparison uses the two **spatial**
coefficient pairings on all vectors, L² representatives of the spatial test core,
and agreement, a.e. in time and space, of the weak gradient with the spatial
differential of the chosen field `U`. This comparison uses only that differential:
neither smoothness of `U` nor equality of `U` with the pivot displacement is a
hypothesis. No wave equation on the geometric fields is assumed. Pointwise
positivity alone does not supply the Hilbert-space uniform estimates. This result
does not claim strong-time endpoint regularity or nonlinear Einstein existence.

For a concrete whole-space realization, [`CauchyEuclidean`](CauchyEuclidean.lean)
takes the closed graph of genuine distributional directional derivatives in
Lebesgue L². Displacement and gradient are the graph projections.
[`CauchySobolevPivot`](CauchySobolevPivot.lean) recovers the **physical**
order-zero field and each weak derivative of Mathlib's order-one Bessel
potential space; its Schwartz core proves density of the displacement range.
The order-one Bessel multiplier is not used as the physical value.
[`CauchyGradientForms`](CauchyGradientForms.lean) derives the graph's
Gårding and relative-growth bounds from coefficient bounds on their actual
fibers. For any positive time-C¹ spatially homogeneous weights ρ, κ, only
pointwise positivity on the **compact time interval** is supplied; the
uniform bounds are proved. With a full orthonormal basis this realizes
∂ₜ(ρ∂ₜu) − κΔu = f, for arbitrary finite-energy data and L² forcing,
on a finite-dimensional Euclidean space. Complex fields are two real
components. No boundary-value or strong-endpoint theorem is asserted here.

Compare Lions–Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
I, Ch. III, §8 (fixed inertia), and Gerken–Grützner,
[*Dynamic Inverse Wave Problems*, Part I](https://arxiv.org/abs/1808.00804), §2, Lemma 2.1
(varying inertia on a separable energy space). The result here is a formalization
of classical linear hyperbolic theory, not a claim of a new PDE theorem.

## Strong energy traces and exact energy balance

[`variationalWaveStrongEnergy_holds`](CauchyStrongWellPosedness.lean) proves
the [closed-slab specification](CauchyStrongTraces.lean) for the same weak Cauchy
problem. For all finite-energy data and Bochner L² forcing, the displacement is
continuous into V and the velocity into H, with their prescribed initial values.
There is one bounded linear solution operator into these **uniform** trajectory
norms, and its L² representatives are exactly all original variational solutions.

For **every** pair of times a,b, with either order, the difference of the actual
quadratic energies `E=(m(W,W)+a(U,U))/2` is the oriented integral of the physical
power `⟨f,W⟩ + (a′(U,U) − m′(W,W))/2`. The negative inertia-derivative sign is
for the original equation `(J* M W)′ = J* f − A U`. No separability, fixed inertia,
common strong operator domain, or assumed strong-solution approximation is added.
This is a linear wave theorem; it does not assert nonlinear Einstein evolution.

**Proof map.** [Centered differences](CauchyStrongDifferences.lean) and
[mixed Bochner integration by parts](CauchyStrongDuality.lean) give the interior
[distributional energy law](CauchyStrongEnergyLaw.lean) via
[compact time cutoffs](CauchyStrongCutoffs.lean). [Scalar energy estimates](CauchyStrongScalar.lean)
and [weak recovery](CauchyStrongWeakTrace.lean) give bounded actual weakly continuous
phases on the closed interval. That alone need not identify the norm at exceptional
times. The [endpoint-held primitives](CauchyStrongEndpointPrimitives.lean) and
[four finite edge strips](CauchyStrongEndpointStrips.lean) retain one fixed endpoint
factor in each edge average. Their [limits](CauchyStrongEndpointBalance.lean) identify
the physical energies at arbitrary times. The [closed-slab argument](CauchyStrongClosedSlab.lean)
then uses coercivity. The [uniform-norm solution operator](CauchyStrongWellPosedness.lean)
and the [physical Sobolev jet](CauchySobolevPivot.lean) both use the same
[scalar-generic Banach lift](CauchyClosedGraph.lean) into a Hausdorff weak target.

Compare Lions and Magenes, [*Non-Homogeneous Boundary Value Problems and Applications* I](https://doi.org/10.1007/978-3-642-65161-8),
Ch. III §8.4, Theorem 8.2 and Lemma 8.3 (fixed inertia). [Gerken and Grützner, Lemma 2.1](https://arxiv.org/abs/1808.00804)
give weak existence and uniqueness in a varying-inertia framework. This formalizes classical theory; it is not a claim of a new analytic result.

## Spatially rough Euclidean waves

[The physical Cauchy theorem](EuclideanRoughCauchy.lean),
`EuclideanWave.Rough.roughEuclideanWaveCauchy_holds`, treats
∂ₜ(ρ ∂ₜu) − div(A∇u) = f on the whole of any finite-dimensional real Euclidean
space, in an arbitrary orthonormal frame. The fields are complex-valued, with
the real energy pairing. Both the positive density ρ and the symmetric,
uniformly elliptic real matrix A may be merely measurable in space. Their entries
are C¹ on the whole time line ℝ with values in spatial L∞; only on the chosen
closed slab are symmetry, positive density and uniform ellipticity required.
For data specified only on that slab, `Medium.exists_of_contDiffOn` constructs
an admissible medium preserving all coefficient values and their within-slab
time derivatives, including at both endpoints. Its Banach-valued extension
clamps the derivative and integrates it, rather than clamping the coefficient.
Mixed spatial entries are not discarded.
There is no spatial derivative or pointwise time derivative assumption on either
coefficient. A′ and ρ′ below are time derivatives in L∞.

For all initial data in Mathlib’s native Bessel H¹ × physical L² and every
Bochner L²-in-time, L²-in-space force, the bounded linear solution operator
takes values in the uniform norms of C(H¹) × C(L²). It classifies every original
variational weak solution, attains both actual initial values, and recovers the
velocity as the actual L² derivative of displacement (one-sided at the endpoints).
Writing E = ½∫(ρ |uₜ|² + A∇u · ∇u), its oriented change between **any** two
slab times equals the time integral of ∫[Re(f · conj(uₜ)) +
½(A′∇u · ∇u − ρ′ |uₜ|²)], using the real inner product for all gradient factors.

The [Bessel graph equivalence](EuclideanSobolevGraph.lean) identifies the
actual weak-gradient graph from the earlier Euclidean construction in both
directions, not just on a smooth core. The coordinate map `besselEnergyGraph b`
depends only on the basis, not on the medium or the time slab. [Rough forms](EuclideanRoughForms.lean)
use L∞ × L² multiplication and derive operator ellipticity from the pointwise
real-matrix inequality. The mixed density and stiffness pairing lemmas feed
`Medium.weak_momentum`, the same weak PDE with actual spatial integrals and
separated space/time tests. [Coordinate transport](CauchyCoordinates.lean)
uses the accepted strong Hilbert-pair Cauchy theorem and the original weak
kinematic equation rather than assuming differentiability of the solution.

Compare [Gerken–Grützner, Lemma 2.1 and Example 2.4](https://arxiv.org/html/1808.00804v3)
for weak existence/uniqueness with varying inertia and the scalar bounded-Dirichlet
example, respectively. [Lions–Magenes I, Ch. III §8.4](https://doi.org/10.1007/978-3-642-65161-8),
Theorem 8.2 and Lemma 8.3 supply the classical fixed-inertia strong energy
benchmark. [Gerken, *Dynamic Inverse Problems for Wave Phenomena*, Ch. 3](https://media.suub.uni-bremen.de/bitstream/elib/1689/1/00107730-1.pdf#page=35)
also explicitly discusses strong continuity in the varying-operator setting.
Here the previously proved strong Hilbert-pair theorem supplies
closed-slab regularity, bounded dependence, and the two-coefficient work identity.
The original weak kinematic equation yields the endpoint velocity statement.
The spatial graph and the mixed pairings identify all these statements on the
whole Euclidean space; none of the cited sources is asserted to state this exact
combination verbatim. This is a concrete linear principal-part theorem, not a
new analytic result or a quasilinear or nonlinear Einstein theorem.

## Mixed spacetime coefficients

[The mixed Cauchy theorem](EuclideanShiftedCauchy.lean),
`Shifted.shiftedEuclideanWaveCauchy_holds`, solves
`∂ₜ(ρ uₜ + σ·∇u) − div(A∇u − σ uₜ) = f` on each finite time slab in any
finite-dimensional Euclidean space. It constructs a bounded linear map on
**all** native Bessel H¹ × spatial L² initial data and Bochner time-L² loads.
Both components have strong closed-slab traces; the true L² velocity is the
one-sided derivative of the pivot displacement at either endpoint. Every
[original weak solution](EuclideanShiftedWave.lean), tested against all
terminal-zero C¹ energy-space fields, agrees almost everywhere with this trajectory.

The coefficients are L∞ in space and C¹ as coefficient paths in time.
Density has a uniform positive lower bound and the symmetric spatial energy
block is uniformly elliptic. No spatial derivative or smallness of the shift
is used. The bounded spatial shifts may vary with both time and space.
For ADM data, positivity of this spatial block is a **timelike-coordinate**
condition; it does not give positive coordinate energy for every ADM shift.
The nonvacuity witness `Medium.unit_blocks_realize_shift` constructs a genuine
medium with identity spatial blocks and any prescribed slab-local C¹ shift.

The energy is ½∫(ρ|uₜ|²+A(∇u,∇u)). Between any two times, in either order,
its change is the integral of forcing work plus ½∫(A′(∇u,∇u)−ρ′|uₜ|²)
and the additional **negative** mixed work −∫Re⟨σ′·∇u,uₜ⟩.
The [triangular phase law](ShiftedWavePhysicalMaterial.lean) keeps the original
momentum ρuₜ+σ·∇u and the original divergence flux. The artificial pivot
square used for coercivity is removed in the [physical work proof](ShiftedWavePhysicalWork.lean).
[Moving tests](ShiftedWavePhysicalWeak.lean) are equivalent to two genuine
Bochner primitives; [phase transport](ShiftedWavePhaseTransport.lean) and the
[decoded solver](ShiftedWavePhysicalCauchy.lean) identify all weak solutions,
not just those assumed in advance to be continuous.

The underlying [material evolution](ShiftedWaveMaterialCauchy.lean) uses Hilbert
transposition, the [L² commutator of actual time means](ShiftedWaveSteklov.lean),
[uniform difference control](ShiftedWaveDifferenceEnergy.lean), and
[closed-slab endpoint gluing](ShiftedWaveStrongTrace.lean).
[Picard et al., Theorem 2.13](https://arxiv.org/abs/1302.1304) is the
weighted whole-line material-law comparison.
[Sanchez Sanchez and Vickers, Theorem 2](https://doi.org/10.1063/1.4975216)
proves finite-energy mixed wave well-posedness for Lipschitz spacetime metrics.
The theorem here uses Euclidean divergence-form coefficients with no spatial
smoothness and norm-C¹ time dependence; it is not a formalization of their
general metric theorem. This is a **frozen linear** solver, not quasilinear
local existence, propagation of the Einstein constraints, or maximal development.

## Nonlinear Friedrichs approximation and the local vacuum Cauchy construction

The [quasilinear package](Quasilinear/README.md) constructs real physical approximations on ℝ³ with one H⁵ lifespan and uniform bounds at every fixed higher order. Its [local Cauchy theorem](Quasilinear/LocalTransportData.lean) constructs the unsmoothed first-order solution, proves uniqueness against arbitrary smooth germs, and gives common-domain continuous dependence of every spacetime derivative.

The [second-order wave theorem](Quasilinear/WaveWellPosed.lean) handles mixed time–space terms, a common state-dependent symmetric principal symbol and full first-jet forcing. Its [local vacuum application](../../../Results/VacuumTrappedSurfaces/LocalVacuumDevelopment.lean) constructs an intrinsic smooth Ricci-flat Lorentzian metric from the actual three-dimensional constrained data, without assuming a spacetime gauge constraint. It does not claim the maximal development.
