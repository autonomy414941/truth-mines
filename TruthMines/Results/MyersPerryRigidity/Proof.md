# Smooth rigidity near rotating five-dimensional Myers–Perry

## Scope and comparison

This is a proof blueprint for `Claim.smoothRigidity`. The public claim
is open in Lean. The checked theorem `rigidity_of_gauges` in
Globalization.lean gives the exact reduction to two constructions at
the horizon. The reference witness, comparison on the moving
cones, both coupled estimates in a stationary gauge, period normalization
and global extension of a periodic germ to an exterior circle are proved in Lean. See
Analysis.md §5 for the outstanding obligations.

Fix the scale by setting the outer radius to one. Work in any stationary
identification of a two-sided neighborhood of the horizon and the whole
exterior with the indicated cylinder, taking T to time translation. Pull the
action back through that identification. The result applies in particular
to asymptotically flat vacuum black holes admitting such a comparison.
It requires no definition of infinity or global causal characterization of
the null cylinder. It gives no classification or existence of nonsymmetric
perturbations. Smallness is relative to each fixed rotating subextremal
member, with no uniformity at extremality or zero spin.

[Hollands–Ishibashi–Wald, Thm 2](https://arxiv.org/abs/gr-qc/0605106)
use analyticity for higher-dimensional exterior rigidity.
[Alexakis–Ionescu–Klainerman](https://arxiv.org/abs/0904.0982)
treat perturbations of four-dimensional Kerr. The recent manuscripts by
[Radu](https://arxiv.org/abs/2609.23872),
[Huang, Li, Li and Zhu](https://arxiv.org/abs/2611.16853) and
[Alexakis](https://arxiv.org/abs/2612.32747) concern four dimensions.
[Petersen, Thm 1.23 and Remark 1.24](https://arxiv.org/pdf/1903.09135#page=11)
already gives smooth local event-horizon rigidity in arbitrary dimension
under additional global hypotheses and normalizable nonzero surface
gravity. His Lemma 3.1 gives total geodesy.
[Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587)
give smooth conditional continuation in general dimension.

For geodesics of the exact family compare
[Novo](https://arxiv.org/abs/2411.02511) on radial binding and
[Peters, Thm 1.2](https://arxiv.org/abs/2610.33812) on normally
hyperbolic trapping. A [public submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/12721)
on stationary zero-energy null orbits on the exact family was awaiting
review with no checker as of 2026-12-29. We claim no novelty for the
exact sign in isolation or for the local rigidity mechanism.

The target is **one global effective exterior circle** for all
sufficiently close smooth metrics at each fixed rotating subextremal
spin pair. The key comparison is uniform persistence of the strict
stationary turning sign on moving null cones all the way down to
their collapse at the horizon. The symmetry is selected near the
horizon before continuation. No asymptotic mass or control of
derivatives at infinity is used.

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
The satisfiability witness is proved in ReferenceWitness.lean.
`reference_stationaryVacuum` gives all ten fields for
`reference a b` on {r>0} for every real a,b. `reference_witness` adds
the exact `Close` hypothesis for every positive tolerance. The proof
does not use subextremality. Here is the route through the modules.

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
  `ricci5_eq_zero_of_dense_chart_pullback` transfers this to the axes.
  No inverse spin or inverse horizon polynomial enters the proof.

The separate exact check in `checks/reference.py` works in (t,r,z,φ,ψ),
calls z `s`, and checks all 25 ordered contractions over ℤ[r,z,a,b].
It is independent of the Lean proof.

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

For comparison with a direct cone estimate, if Xρ=Lρ−FρNρ,
|Xρ|≤M, |Y|≤C₂√ρ and the tangential Hessian has operator norm
≤C₁ρ, then the sum of the mixed and Y,Y terms is at most
C₁(2M C₂+C₂²)ρ√ρ on 0≤ρ≤1 by the triangle inequality and ρ≤√ρ.
In particular the factor M cannot be dropped. The checked divided
Hessian proof avoids choosing these auxiliary constants.

## 3. Produce a periodic germ

The exterior construction in Analysis.md §§1–4 goes from a smooth
normalized product flow and flat deformation jets to `ExteriorGermGoal`.
This implication is `germ_of_gauge` in HorizonGerm.lean. The signed
coordinates (`SignedTube`) and normalized product flow (`NormalFlow`)
carry no isometry assumption. After proving Killing on the positive
side, `SignedTube.covers_part` takes a uniform radial subband and
`SignedTube.inside_band` a narrower product tube inside that band.
It still contains a smaller radial band by compactness modulo T.
Neither radial band need be preserved by V.

Write s for signed affine parameter and N = ∂s. Time translation and
the V-flow act by (s,p) ↦ (s,ψ(p)), commute and are complete on the
common product tube. V is Killing for s>0 and its deformation
vanishes at s=0 by the initial jets. On an invariant subtube use
`Flow.Solves.isometry`. The spatial variational equation from the
shared smooth flow library gives the exact derivative of the pulled
back metric along each orbit, including on the horizon. This gives
isometry of the full tangent form in `HorizonTube`. **No isometry for s<0 is needed or asserted.** On the
horizon g(N,·)=ω with ω(V)=1, and q is the induced degenerate form.
The `HorizonTube` lemmas prove preservation of N by differentiating the
product laws. They give invariance and positivity of `sectionForm`,
the restriction of g+g(N,·)². Indeed, subtract a multiple of V to
remove the time component and use spatial positivity. The added square
detects the remaining radical. Thus both flows act isometrically on the
compact Riemannian time quotient S¹×S³ of the horizon.

### The missing Lie group and lift step

The target here is `PeriodicGermGoal` in PeriodicGerm.lean. Let G be
the closure on the compact Riemannian horizon quotient of the group
generated by T and V. It is connected and abelian. More is needed to
select a circle. The compact Riemannian isometry group theorem and
closed subgroup theorem suffice. Here is an alternative proof plan in
finite-dimensional coordinates to specify the Lie group input.

1. Fix a point and an orthonormal frame there. An isometry h is
   determined by its value and derivative there. Indeed
   h(expₓ u)=exp_{hx}(dhₓ u). Propagate this formula and its derivative
   along finite chains of normal neighborhoods. A uniform normal radius
   exists by compactness. A finite choice of chains covers the quotient.
   On each final chart the evaluation formula therefore extends smoothly
   as a function of nearby frame data and the chart point. A convergent
   sequence of image frames gives smooth convergence on these charts,
   with agreement on overlaps by passage to the limit. Apply the same
   argument to a subsequence of the inverses. The two limits are inverse
   isometries. Compactness of the frame bundle now gives compactness of G,
   and composition of nearby elements in frame coordinates has a smooth
   extension to nearby data. Only evaluation on G must agree with the
   group operation.
2. In frame coordinates centered at the identity, take W to be the set
   of velocities there of smooth one-parameter subgroups in G. Products
   and rescaling give a vector space by commutativity. Take a basis of
   these velocities and multiply the corresponding flows to obtain a
   homomorphism E from W with derivative the inclusion. Project the frame
   coordinates of E(−w)h onto W. The derivative in w at zero and h=id
   is −I. The implicit function theorem, using the preceding smooth
   extension, gives a small w killing this projection for every nearby h.
3. Suppose there are nonidentity elements hᵢ approaching the identity
   with frame data in W⊥.
   Divide the data by their norms δᵢ and pass to a unit limit v in W⊥.
   By the smooth chart formulas the displacements (hᵢ−id)/δᵢ in local
   coordinates converge in C¹ to a smooth vector field with induced
   frame velocity v. The coordinate changes give the vector law by
   differentiation at the identity. Its flow belongs to G. Indeed one
   step of size δᵢ has uniform distance o(δᵢ) from hᵢ. Iterating for
   floor(t/δᵢ) steps at each fixed t≥0 gives error o(1) by the triangle
   inequality since hᵢ is an isometry. Use compactness of G and uniqueness
   of the pointwise limit, then inversion for t<0. This puts v in W,
   a contradiction.
4. Hence E has open image, all of G by connectedness. The same implicit
   function argument makes E open near zero with a smooth local inverse
   on G. Its kernel Λ is discrete and spans W since the quotient is
   compact (otherwise a nonzero linear functional descends to a surjection
   onto ℝ). The T and V velocities are independent since V is null,
   nonzero and g(T,T)>0 somewhere. The time velocity e_T belongs to Λ.

The group acts on the quotient tube by the same product formula, fixing
s. By C¹ convergence on the horizon, the pullback identity passes to
the closure on every closed exterior subtube. No compactness of a
Lorentzian isometry group is invoked. For u in Λ, lift the flow of
E(tu) to the time cover starting at the identity. Equivalently integrate
the lifted stationary vector field, complete by compactness downstairs
and path lifting. At time one it is an integer deck shift w(u) constant
on the connected tube. The lifted flows commute, by the bracket or
uniqueness of lifts along paths. Thus w is additive with w(e_T)=1.

Choose an independent lattice vector v. The checked lemma
`Lift.zero_winding` gives a nonzero u with w(u)=0 by subtracting
w(v)e_T. This lifted field has time-one flow equal to the identity.
It acts nontrivially even on an arbitrarily thin invariant positive
product subtube, since triviality there for all times would imply
triviality on the horizon quotient by continuity, contradicting
discreteness of Λ. Restrict the smooth signed field to a radial band,
then take such a subtube inside its positive half, still covering a
smaller radial band. `Lift.normalize` proves its common period kernel
is cyclic using closedness and nontriviality of the action.
`Lift.of_period` rescales the field and flow to give `PeriodicGerm`
with kernel exactly ℤ. No primitive vector or rational relation
between the original flow frequencies is required. Fixed points on
the singly spinning axis do not affect the common kernel.

### Check on the causal alternative

As an independent check, consider the compact Cauchy
horizon approach of [Petersen, Thms 1.2 and 1.4](https://arxiv.org/abs/1903.09135)
and [Hounnonkpe–Minguzzi, Cor. 2](https://arxiv.org/abs/2506.20004).
In the small time quotient, inner levels are spacelike. Monotonicity of
ρ and bounded speed on each compact inner slab parametrized by ρ force
crossing of a fixed inner slice in one direction. No causal curve can
return across it. The horizon generators miss the slice. So do complete
orbits on each small **outer** level, where Xρ is tangent and timelike
since g(Xρ,Xρ)=−Fρ+Fρ²g(Nρ,Nρ)<0 there. These curves are inextendible since their vector fields have no
zeros on their compact levels. This explains the outer exclusion from
the development. The direct proof above uses no inner evolution.

## 4. Continue and integrate

The field to extend is the one selected in §3. It need not generate
the original V-flow or preserve r. `shell` in RegularShell.lean gives
`ShellGoal`, including the geodesic gauge and transverse transport
in Analysis.md §3. BandGluing and Globalization then prove the
continuation step. Form a maximal
family of stationary Killing fields on full bands 1<r<R which agree
on every overlap and which includes the selected germ. The union
of a chain is again compatible. Glue pointwise, using openness for
the local differential identities and the full time lines for
stationarity. If the upper endpoints have finite supremum S, this
gives a field on 1<r<S. Choose 1<l<S and use `ShellGoal` at S to
extend the restriction l<r<S. Agreement gives a larger member
compatible with the whole family, a contradiction. Thus the glued
field is defined on all of r>1. This is `Sweep.global_field`.
No uniform lower bound for the extension widths or separate
uniqueness theorem for the glued fields is needed.

### From a global field to a global action

The proof of `globalize` in Globalization.lean uses
`Flow.global_action`. Here are the estimates and the order of dependence.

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

## Implementation order and failure tests

See Analysis.md §5 for the order of formalization. In particular,
[Ionescu–Klainerman, Thm 2.22](https://arxiv.org/abs/1501.01587)
modify Kerr locally on one side of a horizon while retaining vacuum
and stationarity but losing extension of the commuting rotational
field. This four-dimensional example tests the scope of our argument.
A local angular cutoff at s=0 would introduce errors at arbitrarily
large weights. Use the entire compact section.

The singly spinning fixed circle, equal spins and zero horizon frequency
are covered by the Cartesian square identity. Extremality kills the positive
lower bound for Fρ/ρ. At zero spin the independent horizon direction test
fails. With no null boundary Fρ/ρ can diverge. A trapped zero-energy
orbit confined to a compact radial interval would contradict the strict
turning sign at a minimum on its normalized invariant closure. No such
sign is asserted for arbitrary rings or arbitrary smooth exteriors.
