# Smooth rigidity near a fixed rotating subextremal five-dimensional Myers–Perry exterior

## Statement and scope

For every a,b with 0<a²+b² and a²b²<1, sufficiently close smooth
stationary vacuum metrics in a fixed stationary chart admit an
effective isometric circle action on **all of r>1**, commuting with
time translations. The tolerance ε>0 may depend on the pair. The
vacuum metric must be defined on both sides of the null surface
r=1. The action is asserted on the open exterior.

[Solution.lean](Solution.lean) proves `smoothRigidity` with the exact
type `Claim.smoothRigidity` from [Statement.lean](Statement.lean).

* `StationaryVacuum` requires a time-translation invariant open domain
  containing r≥1 and a smooth, stationary, symmetric Ricci-flat metric
  on it. Negative determinant and positivity on the four-dimensional
  spatial subspace give Lorentz signature. The boundary condition
  is g⁻¹(dr,dr)=0 at r=1.
* `Close` requires absolute componentwise differences strictly below ε.
  It tests the metric on r≥1, its first derivatives through r=2+μ
  and its second derivatives through r=2, where μ=(1+a²)(1+b²).
  The choice of ε precedes g, its domain and every collar width.
  For every ε>0, `reference_nearby` gives a neighborhood of the
  target spin pair in which both metric predicates hold.
* `Rotation` requires a smooth real action with common kernel exactly
  ℤ. Individual points may have larger stabilizers. The action is
  effective even modulo time translations. Indeed, F(t,x)=shift(s,x)
  would imply F(nt,x)=shift(ns,x) for every natural n. The left side
  has bounded time coordinate by continuity and periodicity, so s=0.
  The asserted circle acts on r>1. Extension to r=1, periodicity
  of the normalized horizon generator and a decomposition of T into
  that generator and rotations lie outside the public claim.

Set the outer radius to one. The comparison assumes a single chart
covering the whole exterior and a two-sided neighborhood of the
horizon, taking T to time translation and the horizon to r=1.
For an asymptotically flat vacuum black hole admitting such a
comparison, pull the action back through that chart. The theorem
does not construct the chart or characterize the null surface as
an event horizon. The result excludes metrics without an effective circle in this
comparison class. It leaves classification, existence of nearby metrics not
isometric to a Myers–Perry member, and existence of examples with only one
independent rotational symmetry open. There is no uniformity
asserted at extremality or zero spin. General smooth higher-dimensional
rigidity remains open.

### Where to check the proof

| Step | Lean entry point | Role |
| --- | --- | --- |
| Reference family | [ReferenceWitness](ReferenceWitness.lean) · `reference_nearby` | Classical metric, verified through the axes and on the unbounded end |
| Uniform comparison | [ReferenceLimit](ReferenceLimit.lean) · `Ref.divided_limit`, [RadialGeometry](RadialGeometry.lean) · `Comparison.full_geometry` | Perturbative step on collapsing cones |
| Total geodesy | [RadialGeometry](RadialGeometry.lean) · `Comparison.total_geodesy` | Optical identity and stationary flux in the given chart |
| Horizon jets | [JetCorner](JetCorner.lean) · `Tube.Affine.Factor.recursion`, [NormalReduction](NormalReduction.lean) · `normalJets` | Nondegenerate transport in ambient coordinates |
| Exterior germ | [ShellCarleman](ShellCarleman.lean) · `Multiplier.Horizon.carleman`, [HorizonGerm](HorizonGerm.lean) · `germ_of_gauge` | Singular estimate on the whole section |
| Period selection | [PeriodicConstruction](PeriodicConstruction.lean) · `periodicGerm` | Correct near returns on the real time cover |
| Regular continuation | [RegularShell](RegularShell.lean) · `shell` | Strict conditional extension adapted to full bands |
| Global action | [CompleteFlow](CompleteFlow.lean) · `Flow.complete`, [PeriodPropagation](PeriodPropagation.lean) · `Rigid.Preserves.global_identity`, [Solution](Solution.lean) · `smoothRigidity` | Preserve the exact period without radial invariance |

[Analysis.md](Analysis.md) gives the horizon and continuation proofs.
The intermediate goals in the code have proofs inside this package.

### Relation to higher-dimensional Hawking rigidity

Does rotational symmetry persist for smooth stationary black holes in
higher dimensions without analyticity? See the discussion for Einstein
gravity in [Hollands–Ishibashi–Reall, pp. 25–26](https://arxiv.org/pdf/2212.06554#page=26).
Here is the comparison of hypotheses relevant to that question.

| Result | Setting | Geometric input | Conclusion |
| --- | --- | --- | --- |
| [Hollands–Ishibashi–Wald, Thm 2](https://arxiv.org/pdf/gr-qc/0605106#page=15) | Analytic, higher dimensions | Asymptotically flat, rotating analytic horizon, compact section, nonzero surface gravity | Commuting periodic fields on horizon and exterior, with generator decomposition |
| [Petersen, Thm 1.23 and Remark 1.24](https://arxiv.org/pdf/1903.09135#page=11) | Smooth, arbitrary dimension | Asymptotically flat, Assumption 1.20, surface gravity normalizable to a nonzero constant | Killing generator near the event horizon |
| [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/pdf/1501.01587#page=6) | Smooth, general dimension | Existing commuting Killing field on one side, strict T-null convexity | Local extension preserving commutation |
| [Alexakis–Ionescu–Klainerman, Main Theorem](https://arxiv.org/abs/0904.0982) | Smooth, four dimensions | Asymptotically flat, global regularity, bifurcate horizon, small Mars–Simon tensor | Exterior Kerr isometry |
| Here | Smooth, five dimensions | Stationary chart, two-sided vacuum, null cylinder, comparison to a fixed rotating subextremal member | One effective isometric circle on the entire open exterior |

**Why a fixed shell leaves a gap.** Compactness on each shell
1+δ≤r≤R allows a comparison tolerance depending on δ. The width
of a given metric's Killing collar is known only after choosing the
metric. Its width may be smaller than δ, and shrinking δ afterwards
could invalidate that tolerance. At r=1 the undivided Hessian
vanishes on tangents and the null test cone collapses to a line.
The proof factors r−1 for the reference before restricting
to the moving cones. On their limiting line the divided value is
−2(1−a²b²)²(X⁰/μ)². Total geodesy and radial derivative control
recover the same factor in the perturbation error. This gives one
tolerance for every level, independently of the eventual collar
width. Section 2 gives the order of choices.

**Local inputs.** Petersen already gives local smooth rigidity in
arbitrary dimension, and his Lemma 3.1 supplies total geodesy in that
setting. Here the metric has no prescribed falloff at infinity.
The hypotheses supply neither the global causal conditions of his
Assumption 1.20 nor the identification of the cylinder as an event
horizon. Even after proving normalization we cannot simply invoke
that theorem. The stationary flux and the construction of the
exterior germ in [Analysis.md](Analysis.md) give a self-contained
route under the stated chart hypotheses. The classical local
mechanism and the conditional extension theorem are background.

**Exact backgrounds.** [Novo](https://arxiv.org/abs/2411.02511)
studies radial binding. [Peters, Thm 1.2](https://arxiv.org/abs/2610.33812)
studies normally hyperbolic trapping for the exact subextremal family.
[Page 8](https://arxiv.org/pdf/2610.33812#page=8) explains an obstacle
to perturbing the Price law result. Our estimate concerns null
directions orthogonal to T. It implies no decay or stability theorem
for general trapping. Theorem 1(a) of a
[public submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/12721)
concerns zero-energy null vectors also orthogonal to a rotation Z
on exact Myers–Perry. It includes linear mode results and was open
with changes requested and no checker on 2026-12-29. Our
`strictLevel` tests **all nonzero** null vectors with g(X,T)=0 and dr(X)=0
without any given rotation or extra angular orthogonality. We claim
no novelty for an exact-family sign in isolation.

The comparison above concerns statements. The recent manuscripts by
[Radu on nontrapping](https://arxiv.org/abs/2609.23872),
[Radu on small ADM angular momentum](https://arxiv.org/abs/2610.09729),
[Huang, Li, Li and Zhu](https://arxiv.org/abs/2611.16853) and
[Alexakis](https://arxiv.org/abs/2612.32747) concern four-dimensional
black hole rigidity. The five-dimensional example on
[Alexakis, p. 69](https://arxiv.org/pdf/2612.32747#page=69) uses
dimensional reduction. We have not independently verified those proofs.

## 1. Reference and strict radial sign

Use the [Myers–Perry metric](https://doi.org/10.1016/0003-4916(86)90186-7).
Write u = r², A = u+a², B = u+b², μ = (1+a²)(1+b²),
Δ = AB−μu = (u−1)(u−a²b²), z = sin²θ, c = 1−z,
Σ = u+a²c+b²z. Use n = (sinθ exp(iφ), cosθ exp(iψ)).
In the statement v = t+r and spin = az dφ+bc dψ.
The ingoing form follows from the Boyer–Lindquist form by adding
(AB,aB,bA) dr/Δ to its time and two angle differentials, respectively,
to obtain (dv,dφ,dψ). Its (v,φ,ψ,r) determinant is −u zc Σ.
The spatial part at dt = 0 is positive by completing the square in the
flat part dr²−2 dr spin + A|dn₁₂|²+B|dn₃₄|², since a²z/A+b²c/B < 1.
The mass term is positive semidefinite. These formulas, or the Cartesian
rank-one update of the flat form, give regular signature through the axes.
[ReferenceWitness.lean](ReferenceWitness.lean) proves satisfiability.
`reference_stationaryVacuum` gives all ten fields for
`reference a b` on {r>0} for every real a,b. `reference_witness` adds
the exact `Close` hypothesis for every positive tolerance.
Subextremality is unnecessary for these checks.

* ReferenceData proves the Cartesian identities, including Dᵢr=nᵢ
  (zero for i=0), and completes squares separately in each plane.
  ReferenceChart maps (v,R,z,φ,ψ) to (v−R,Rn) for R>0 and 0<z<1.
  The Jacobian determinant is R³/2. Polar representation in each
  plane followed by continuity from 0<z<1 gives density at both axes.
* ReferenceMetric and ReferencePullback identify the actual Cartesian
  pullback with the ingoing metric. The angular terms use
  |dn₁₂|² = dz²/(4z)+z dφ² and its counterpart for c. The determinant
  is −uΣ²/4, including Δ=0. ReferenceRadial transfers determinant and
  inverse pairings back by the Jacobian and continuity. In Cartesian
  coordinates `Ref.det`, `Ref.radial` and `Ref.time_radial` give

      det g = −Σ²/r⁴,    Fρ = g⁻¹(dr,dr) = Δ/(uΣ),    g⁻¹(dt,dr) = μ/Σ.

  Use these lemmas directly in §2. Nullness at r=1 is `Ref.null`.
* ReferenceJet keeps each coefficient with proved Σ-scaled partials in
  R,z. For the curvature computation the mass m is independent of a,b.
  Use h=m/Σ² and d=4RzcΣ. ReferenceConnection and ReferenceLowered
  verify the table C=dΓ by lowering its first index. Its trace is
  d ∂log(RΣ). ReferenceRicci proves the vanishing of the polynomial
  contractions for the upper triangle and the interchange of indices.
  ReferenceVacuum identifies the contraction with d² Ric in the
  repository's index order. The merged
  `Coordinate.ricci_eq_zero_of_dense_chart_pullback` transfers this to the axes.
  No inverse spin or inverse horizon polynomial enters the proof.

The separate exact check in `checks/reference.py` works in (t,r,z,φ,ψ),
calls z `s`, and checks all 25 ordered contractions over ℤ[r,z,a,b].
It is independent of the Lean proof.

### The comparison class contains different metrics

The self-comparison `reference_witness` follows from a stronger
statement. For **every** pair a,b and ε>0, `reference_nearby`
gives `StationaryVacuum` on r>0 and the exact `Close` predicate
with target a,b for all pairs in a neighborhood of a,b. The shell
endpoints stay fixed at the target values.

[ReferenceFamily.lean](ReferenceFamily.lean) proves the uniformity.
Use w=1/r and the spatial direction n with zero time component.
The entries are smooth functions of (w,n,a,b) even at w=0. Indeed,
r dn is polynomial in n, the spin form has a factor w, and

    μ/Σ = μ w² / (1+w²(a²|n₃₄|²+b²|n₁₂|²)).

The two coefficients of the quadratic terms in r dn are 1+a²w²
and 1+b²w². For a Cartesian partial ∂ᵢ the derivatives of w and
the spatial components of n are −nᵢw² and w(δᵢⱼ−nᵢnⱼ). Thus
the same smooth representation applies to first and second partials.
Take a common parameter neighborhood by compactness of [0,1]×S³
and finiteness of the indices. This suffices even on the axes.

For instance, increase |a| slightly, holding b fixed. For a rotating
subextremal pair both strict spin inequalities persist. At the
exterior point 2e₁ one has

    g₀₀ = −1 + (1+a²)(1+b²)/(4+b²),

so the new metric differs already there. This exhibits different
members of the comparison class without assuming a branch of new
black hole solutions.

### Cartesian sign, including the axes

The direct proof uses no angular chart. For comparison, geodesic separation
is classical [Frolov–Stojković, (3.11)–(3.19)](https://arxiv.org/abs/gr-qc/0301016).
The following identity gives the uniform limiting sign needed in §2.

Write ρ=r−1, Lρ=grad r, Fρ=g(Lρ,Lρ), Hρ=Hess r and Nρ=∂r at
fixed t and n. Here Nρ=(0,n). For the reference and any level tangent
X, set τ=X⁰, p=dn(X), S=spin(X) and P=|p|². Subscripts on n and p
below denote their two planar parts. Write J(x,y)=(−y,x). Then

    Hρ(X,X) = Δ/(rΣ) [P − μ(τ−S)²/Σ²].

To differentiate without dividing by Δ use W=r²Σ Lρ. ReferenceNormal
verifies g(W,·)=r²Σ dr directly with W⁰=μr² and spatial part

    Δ n + r(aB Jn₁, bA Jn₂).

ReferenceLie differentiates that duality. At a tangency the Lie
derivative on X,X is 2r²Σ Hρ(X,X). Compute it by varying x along W
and X along dW(X). In ReferenceRates the derivative of dr(X) is zero.
Both (n₁,n₂) and (p₁,p₂) rotate with the two rates aB,bA, so P, S and
each planar norm have zero derivative. Only r² and 1/Σ vary, with
Wr=Δ and WΣ=2rΔ. This proves the displayed identity, including at
r=1. ReferenceLimit cancels r−1 in Δ. The resulting expression
`Ref.divided` is smooth on r>0. **Keep (τ−S)² in this expression**
when testing a vector null for a perturbed metric.

Now impose g(X,T)=g(X,X)=0 for the reference. Then μ(τ−S)=Στ,
A|p₁|²+B|p₂|²=τS and τ≠0 for nonzero X by spatial positivity.
ReferenceSquares completes both squares at the horizon radius,

    (1+a²)|p₁−aτ Jn₁/(1+a²)|² + (1+b²)|p₂−bτ Jn₂/(1+b²)|²
      = (u−1)(τ²/μ−P).

If the left side vanishes, S=Cτ for
C=a²|n₁|²/(1+a²)+b²|n₂|²/(1+b²). But Cτ−S=(u−1)τ/μ. Thus
P<τ²/μ for r>1, giving `Ref.strict_reference` in ReferenceTurning.
At r=1 a null tangent equals τW/μ, since subtraction gives a purely
spatial null vector. Here μ−|dn(W)|²=(1−a²b²)Σ. Hence

    Ref.divided(a,b,x,X) = −2(1−a²b²)²(τ/μ)²    at r=1.

This calculation in `Ref.divided_limit` supplies strict negativity
even on the limiting line. It explains the loss at extremality.

## 2. Control the collapsing null cone

The checked theorem `Comparison.full_geometry` in RadialGeometry.lean
uses exactly the hypotheses of the claim. It gives the input to
`ExteriorGermGoal`, a point with g(T,T)>0 on the horizon,
`Comparison.horizonFlat` and `strictLevel` everywhere in the open
exterior. Here total geodesy means Hρ(X,X)=0 at r=1 for every
tangent X. The intermediate `Comparison.uniform_geometry` gives
the initial inequalities independently of total geodesy. These
inequalities allow the vacuum argument in Analysis.md §1, which
then supplies the endpoint equality needed for the Hessian estimate.

1. Fix the spin pair and R=2+μ. On the compact time-zero shell
   1≤r≤R the reference Fρ/(r−1)=(r+1)(r²−a²b²)/(r²Σ) and Lρ⁰=μ/Σ
   have a positive common lower bound d. Use the extended value for
   the quotient at one. Independently, choose η>0 such that for all
   metric errors <η the reference divided Hessian is <−η on the
   **moving** unit test cone. The unit vectors use the Cartesian sup
   norm. This follows from compactness and `Ref.divided_neg` by imposing
   the closed tangency, null and stationary constraints before projection.
   `ComparisonSign` uses a compact neighborhood argument even at points
   where the cone is empty. No continuity of a choice of test vector
   is used.
2. Choose a tolerance for the radial norm with error <d, its radial
   derivative with error <d on [1,2], and Lρ⁰ with error <d. For
   Hessian values and their radial derivatives take errors <η/2 on
   [1,R] and [1,2] respectively. ComparisonData, ComparisonClose and
   ComparisonCompact implement these choices by continuity in finite
   arrays of metric entries and partial derivatives. The rate of a
   smooth function of first derivatives uses the second derivatives.
   No third derivative bound is involved.
3. `Comparison.factored_error` gives an extra factor r−1 whenever
   the two values agree at the horizon. For 1<r≤2 apply the mean value
   theorem to the **difference** along the ray, keeping X fixed.
   Tangency is unchanged there. For r≥2 use r−1≥1. The null condition
   gives equality at the inner endpoint for Fρ. Thus Fρ>0 outside
   and Nρ Fρ>0 at one, with Lρ⁰>0 there. For Hρ, total geodesy gives
   the endpoint equality on every tangent vector. Consequently
   Hρ(X,X)<−(η/2)(r−1) on all moving unit test cones in the shell.
   Stationarity transfers these bounds to all times.
4. Take the minimum of the comparison tolerances, 1/40 and
   (a²+b²)/4. At e₁,e₃ the reference g(T,T) is a²,b² respectively,
   so a positive value persists. For r≥R the reference g(T,T)≤−1/2.
   `Comparison.tail_timelike` and `strict_of_timelike` handle the
   entire tail by C⁰ comparison. If g(X,T)=0, subtract X⁰T and use
   spatial positivity to get g(X,X)>0 for X≠0. This includes the
   nonzero radial normal, so one needs no inverse estimate at infinity.
   All choices precede the metric and any germ width. Only now take
   the particular metric and a signed neighborhood in its domain.

For comparison with a direct cone estimate put Xρ=Lρ−FρNρ.
Fix M≥sup|Xρ| on the initial comparison shell before choosing a
metric-dependent germ. A common bound follows from continuity on
compact metric data near the reference. For dr(Y)=0, |Y|≤C₂√ρ
and tangential Hessian of operator norm ≤C₁ρ, one has

    C⋆ = C₁(2M C₂+C₂²),
    |2Hρ(Xρ,Y)+Hρ(Y,Y)| ≤ C⋆ ρ√ρ,    0≤ρ≤1.

Indeed |Xρ|≤M, dr(Xρ)=0 and ρ≤√ρ in this range.
In particular the factor M cannot be dropped. The checked divided
Hessian proof avoids choosing these auxiliary constants.

## 3. Produce a periodic germ

Analysis.md §§1–2 give the normalized product, stationary gauge
and flat deformation jets, via `nullGauge_of_jets normalJets`.
Then `germ_of_gauge` in HorizonGerm.lean gives `ExteriorGermGoal`
by the estimates of Analysis.md §§3–4. The signed
coordinates (`SignedTube`) and normalized product flow (`NormalFlow`)
carry no isometry assumption. After proving Killing on the positive
side, `SignedTube.covers_part` takes a uniform radial subband and
`SignedTube.inside_band` a narrower product tube inside that band.
It still contains a smaller radial band by compactness modulo T.
V need not preserve either radial band.

Write s for signed affine parameter and N = ∂s. Time translation and
the V-flow act by (s,p) ↦ (s,ψ(p)), commute and are complete on the
common product tube. V is Killing for s>0 and its deformation
vanishes at s=0 by the initial jets. On an invariant subtube use
`Flow.Solves.isometry`. The spatial variational equation from the
shared smooth flow library gives the exact derivative of the pulled
back metric along each orbit, including on the horizon. This gives
isometry of the full tangent form in `HorizonTube`. The conclusion
is restricted to s≥0. On horizon tangents g(N,·)=ω with ω(V)=1,
and q is the induced degenerate form.
The `HorizonTube` lemmas prove preservation of N by differentiating the
product laws. They give invariance and positivity of `sectionForm`,
the restriction of g+g(N,·)². Indeed, subtract a multiple of V to
remove the time component and use spatial positivity. The added square
detects the remaining radical. The positive **tube** metric used
below is

    h = ds² + foot* (q + ω²).

Here foot is projection along the product fibers onto the horizon.
ProductDifferential, ProductMetric and ProductIsometry check this
construction, including positivity, smoothness and both symmetries.

### Correcting a return on the time cover

`periodicGerm` in PeriodicConstruction.lean proves `PeriodicGermGoal`.
One can work directly on the signed tube with real time. There is
no choice of angular frequencies or free orbit, and no compactness
claim about a Lorentzian isometry group.

1. **Motions.** In TubeMotions a motion is a smooth self-map preserving
   h and s, preserving g where s>0, and commuting with time translations
   and the V-flow. Call it central if it commutes with every motion.
   Time translations and the V-flow are central by construction.
   Every s-level modulo time sits in a compact subset of the tube
   by projection to time zero. The tube is connected since its factors
   are an interval and the null cylinder. Fix p on the horizon where
   g(T,T)>0. As V is nonzero and null, some spatial Vⁱ(p) is nonzero.
2. **First jets.** Write j(F)=(F(p),DF(p)) and b=j(id). Let W be the
   subspace of values and first derivatives at p of smooth fields whose
   complete flows are central. Commutation makes sums of such fields
   generate the product flows. Take a linear section σ on W into the
   fields, and a linear projection P onto W. Let E(w) be the time-one
   map for σ(w). The parameter-dependent flow theorem makes the action
   of E(w) on point and frame data smooth, including for arbitrary
   nearby initial frames. The derivative of j(E(w)) at zero is the
   inclusion of W by the variational equation. The inverse function
   theorem with frame parameter therefore gives w=w(j(F)) tending
   to zero with j(F)−b and satisfying

       P(j(E(w) ∘ F) − b) = 0.

   See VelocityFrame through VelocityCorrection.
3. **Detection.** Suppose central maps Fₙ have j(Fₙ)≠b, j(Fₙ)→b and
   zero projected difference. Normalize by δₙ=‖j(Fₙ)−b‖. A subsequence
   converges after normalization to a unit vector v in ker P. For the
   isometry equation of h the value and differential at a nearby z
   depend smoothly on the source point y, its image frame, and z.
   Indeed along the segment from y to z the Christoffel transformation
   formula gives an ODE for image and derivative. Use the smooth local
   flow and uniqueness for this ODE (`Returns.model`). The formula is
   uniform for y and z in a small common neighborhood. Consequently
   the points with convergent normalized frame differences form a
   relatively open and closed set containing p. Differentiation in
   the initial frame, commuting mixed derivatives of the smooth formula,
   identifies the limits as (X,DX) for one smooth X throughout the
   tube (`Returns.variation`). Only pointwise convergence of these
   pairs is required.
4. **Integration.** Differentiating the defining identities gives
   Xs=0, Lie_X h=0, Lie_X g=0 where s>0, and DG·X=X∘G for every
   motion G. In particular X is stationary. It is complete since
   speed on its s-level is bounded by compactness at time zero.
   A finite orbit segment thus lies in a bounded time translate
   of a compact subset inside the tube. The flow is central by ODE
   uniqueness and the two metric identities. Hence v=(X(p),DX(p))
   lies in W, contradicting v∈ker P and ‖v‖=1. For small returns
   the corrected jet therefore equals b. First-jet rigidity propagates
   identity throughout the tube. This proves `Returns.cancel`.
5. **Recurrence.** For n a natural number let Fₙ be the time-n V-flow
   followed by translation making Fₙ(p) have time zero. These are
   time-one maps for nV+aₙT with suitable real aₙ. Both j(Fₙ) and
   the jets of the inverses at Fₙ(p) admit a common convergent
   subsequence, by compactness on the level and uniform equivalence
   of h with the Euclidean norm there at time zero and p. For
   adjacent subsequence indices m<n, use the same local frame formula
   with source Fₘ(p) and target Fₙ(p). The resulting jet of
   Fₘ⁻¹ ∘ Fₙ at p has the same limit as for Fₘ⁻¹ ∘ Fₘ, namely b.
   See FrameBound, Recurrence and RecurrentFlows.
6. **A nontrivial period.** Apply the correction to these returns.
   The corrected field is (n−m)V+(aₙ−aₘ)T+σ(w). Its i-th component
   at p cannot vanish for large indices since n−m≥1 and σ(w)(p)→0.
   Its time-one map is identity on the entire tube. This is
   `Returns.periodic_flow`. By continuity the field remains nonzero
   somewhere on every full exterior band abutting the horizon.
   Differentiate the flow identities to recover stationarity,
   tangency and exterior Killing. Take a signed radial band inside
   the tube and an invariant positive subtube inside this band's
   exterior half, covering a still smaller exterior band.
   `Lift.normalize` and `Lift.of_period` rescale by the generator
   of the common kernel on that subtube, a closed proper subgroup
   of ℝ containing 1. The new kernel is exactly ℤ. This argument
   permits fixed points on a singly spinning axis.

### Check on the causal alternative

As an independent check, consider the compact Cauchy
horizon approach of [Petersen, Thms 1.2 and 1.4](https://arxiv.org/abs/1903.09135)
and [Hounnonkpe–Minguzzi, Cor. 2](https://arxiv.org/abs/2506.20004).
In the small time quotient, inner levels are spacelike. Monotonicity of
ρ and bounded speed on each compact inner slab parametrized by ρ force
crossing of a fixed inner slice in one direction. No causal curve can
return across it. The horizon generators miss the slice. So do complete
orbits on each small **outer** level, where Xρ is tangent and timelike
since g(Xρ,Xρ)=−Fρ+Fρ²g(Nρ,Nρ)<0 there. These curves are
inextendible since their vector fields have no zeros on their compact
levels. This explains the outer exclusion from
the development. The direct proof above uses no inner evolution.

## 4. Continue and integrate

The field to extend is the one selected in §3. It need not generate
the original V-flow or preserve r. `shell` in RegularShell.lean gives
`ShellGoal`, including the geodesic gauge and transverse transport
in Analysis.md §3. BandGluing and Globalization then prove the
continuation step. Form a maximal family of stationary Killing fields
on full bands 1<r<R which agree on every overlap and which includes
the selected germ. The union of a chain is again compatible.
Glue pointwise, using openness for the local differential identities
and the full time lines for stationarity. If the upper endpoints have
finite supremum S, this gives a field on 1<r<S. Choose 1<l<S and
use `ShellGoal` at S to extend the restriction l<r<S. Agreement gives
a larger member compatible with the whole family, a contradiction.
Thus the glued field is defined on all of r>1. This is `Sweep.global_field`.
No uniform lower bound for the extension widths or separate
uniqueness theorem for the glued fields is needed.

### From a global field to a global action

The proof of `globalize` in Globalization.lean uses
`Flow.global_action`. The essential point is to use the period
from `periodicGerm` twice. The invariant inner region prevents
escape through r=1 and later detects the common kernel of the
complete action. Here are the estimates and the order of dependence.

1. Along any trajectory of Z in the exterior, both Z and T solve
   the variational equation. Killing gives constant g(Z,Z) and
   g(Z,T) by differentiating the pairings. This is
   `Flow.control_constant` for the combination below. Only an open
   interval of existence is used.
2. Put E_g(v)=g(v,v)−2v⁰g(v,T). For r≥4μ, `Far.lower` gives
   E_ref(v)≥3|v|²/4. Indeed put t=dr(v), dᵢ=dnᵢ(v), S=spin(v).
   The mass term contributes μ/σ·((t−S)²−(v⁰)²). For the first
   plane the expression
   (n₁²+n₂²)t²−2ta(n₁d₂−n₂d₁)+(r²+a²)(d₁²+d₂²)
   is at least three quarters of
   (n₁²+n₂²)t²+r²(d₁²+d₂²). The difference times four is the sum
   of (n₁t−4ad₂)², (n₂t+4ad₁)² and (r²−12a²)(d₁²+d₂²).
   Use the same bound for the second plane, μ/σ≤1/4 and
   |v|²=(v⁰)²+t²+r²Σdᵢ². The public error ε≤1/40 costs at most
   |v|²/8 in the quadratic term and |v|²/4 in the mixed term.
   Thus `Far.coercive` gives E_g(v)≥3|v|²/8. Completing the square
   in v⁰ gives the uniform bound `Far.speed`

       |Z|² ≤ 8g(Z,Z) + 32 g(Z,T)².

3. Within the invariant region of `PeriodicGerm` there is already a
   complete flow of Z. A trajectory starting outside cannot meet that
   region, by uniqueness backwards or forwards to its starting time.
   Hence r≥1+η on it for the η in `PeriodicGerm.covers`. On the
   remaining interval [1+η,4μ] stationarity and compactness at time
   zero bound speed. So on every bounded time interval the trajectory
   stays in a compact ball intersected with r≥1+η. Uniform local
   existence there and gluing on both ends give `Flow.complete`.
   No compactness assumption on the exterior or radial invariance
   of the rotation is needed.
4. `Flow.Solves.joint` uses the shared smooth dependence theorem.
   Uniqueness gives addition, commutation with T and agreement on
   the invariant region. `Flow.Solves.isometry` gives the pullback
   identity. For each integer time the map is the identity on a full
   inner band. Differentiate the pullback identity using
   `Coordinate.christoffel_pullback`, then apply
   `AffineGerm.affine_maps_agree_of_first_jet`. The set where the
   map and its derivative agree with the identity is open and relatively
   closed. Every x belongs to a connected ray {(s/r(x))x | s>1}
   meeting the band. This proves `Rigid.Preserves.global_identity`.
   Restriction to the invariant region rules out any other common
   period. `Flow.Solves.rotation` transfers all seven clauses of
   `Rotation` to the public coordinates.

## Failure tests and scope

[Ionescu–Klainerman, Thm 2.22](https://arxiv.org/abs/1501.01587)
modify Kerr locally on one side of a horizon while retaining vacuum
and stationarity but losing extension of the commuting rotational
field. This four-dimensional example tests the scope of our argument.
A local angular cutoff at s=0 would introduce errors at arbitrarily
large weights. Use the entire compact section.

The Cartesian square identity covers equal spins and the singly
spinning case, even on the fixed circle of the nonzero rotation.
Extremality kills the positive lower bound for Fρ/ρ. At zero spin the
independent horizon direction test fails. With no null boundary
Fρ/ρ can diverge. A trapped zero-energy
orbit confined to a compact radial interval would contradict the strict
turning sign at a minimum on its normalized invariant closure. No such
sign is asserted for arbitrary rings or arbitrary smooth exteriors.
