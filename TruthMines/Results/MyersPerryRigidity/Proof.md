# Smooth rigidity near rotating five-dimensional Myers–Perry

## Scope and comparison

This is a proof blueprint for `Claim.smoothRigidity`. The public claim
is open in Lean. Checked parts include the reference vacuum witness,
total geodesy, the strict sign and perturbation estimates below,
the component bounds,
the stationary integral identities, multiplier choices and parts of
the torus construction. See Analysis.md for the remaining work.

Fix the scale by setting the outer radius to one. Work in any stationary
identification of a two-sided neighborhood of the horizon and the whole
exterior with the indicated cylinder, taking T to time translation. Pull the
action back through that identification. The result applies in particular
to asymptotically flat vacuum black holes admitting such a comparison.
It requires no definition of infinity or global causal characterization of
the null cylinder. It gives no classification or existence of nonsymmetric
perturbations. Smallness is relative to each fixed rotating subextremal
member, with no uniformity at extremality or zero spin.

[Hollands–Ishibashi–Wald](https://arxiv.org/abs/gr-qc/0605106) use analyticity
for higher-dimensional exterior rigidity. [Alexakis–Ionescu–Klainerman](https://arxiv.org/abs/0904.0982)
treat perturbations of four-dimensional Kerr. [Radu](https://arxiv.org/abs/2609.23872)
and [Alexakis](https://arxiv.org/abs/2612.32747) concern four dimensions.
[Petersen](https://arxiv.org/abs/1903.09135) treats extension at compact Cauchy
horizons. [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587)
give smooth conditional continuation in general dimension. The proposed
advance is the strict zero-energy turning sign throughout the rotating
subextremal family, uniform persistence even as the tangent null cone
collapses, and the resulting **global effective circle**. The symmetry
is selected near the horizon before continuation. No asymptotic mass or
control of derivatives at infinity is used.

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
The radial polynomial in Convexity.lean is an independent check on the
turning sign. The following proof also gives the uniform limiting sign
needed in §2.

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
C₁(2M C₂+C₂²)ρ√ρ on 0≤ρ≤1. This is `mixed_error`. The divided
Hessian proof avoids having to choose these auxiliary constants.

## 3. Produce a periodic germ

Use the exterior construction in Analysis.md §§1–4. Its internal
target `ExteriorGermGoal` keeps a smooth field V on a radial band
and a `HorizonTube` inside that band. Start with the signed geodesic
coordinates on a larger neighborhood. After proving Killing on the
positive side, take a uniform radial subband, then a narrower product
tube inside that band. It still contains a smaller radial band by
compactness modulo T. Neither radial band need be preserved by V.

Write s for signed affine parameter and N = ∂s. Time translation and
the V-flow act by (s,p) ↦ (s,ψ(p)), commute and are complete on the
common product tube. V is Killing for s>0. Integrate along these
trajectories and take limits to s=0 for the isometry of the full
tangent form. **No isometry for s<0 is needed or asserted.** On the
horizon g(N,·)=ω with ω(V)=1, and q is the induced degenerate form.
The `HorizonTube` lemmas prove preservation of N by differentiating the
product laws. They give invariance and positivity of `sectionForm`,
the restriction of g+g(N,·)². Indeed, subtract a multiple of V to
remove the time component and use spatial positivity. The added square
detects the remaining radical. Thus both flows act isometrically on the
compact Riemannian time quotient S¹×S³ of the horizon.

Their closure in this isometry group is a compact connected abelian
Lie group, hence a torus. Its dimension is at least two because V is
null and nonzero while g(T,T)>0 somewhere. The torus acts smoothly by
the same product formula on the quotient tube. The compact Riemannian
isometry group theorem gives smooth evaluation and convergence in C¹
on the horizon. Thus on every fixed closed subinterval of the tube the
pullback identity passes to the closure on s≥0. This step uses no
compactness theorem for Lorentzian isometry groups.

The time winding of evaluation of torus loops at a point is a homomorphism
from its integral lattice to ℤ, independent of point. The T loop has
winding one. Choose a nonzero primitive lattice vector in the kernel.
The lattice splits as ℤe_T ⊕ ker(w), hence a primitive kernel vector
is primitive in the full lattice. Lift its real flow starting at the
identity. At time one this is a deck translation with locally constant
integer displacement, constant on the connected tube and zero on the
horizon by winding. Conversely any time fixing the open exterior tube
fixes the horizon by continuity, hence is integral by primitivity and
faithfulness downstairs.
The lifted flow commutes with T since the bracket lifts, with no
rationality assumption on the original generators.

As an independent check, one may instead use the compact Cauchy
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

Extend the germ's Killing first jet along each fixed (t,n) radial line
by the linear Killing transport equation. This gives a single smooth
stationary candidate at every finite radius. If the supremum of radii
through which it is Killing is finite, the regular level there satisfies
strict T-null convexity from Sections 1–2, with known side r smaller.
Use the argument for `ShellGoal` in Analysis.md, the stationary full-shell
version of [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587). On the known side the transported pair
is the actual first jet, by uniqueness from the original band. Thus
the first jet of the shell extension agrees with the pair at a smaller
radius and stays equal by radial ODE uniqueness. This extends the
candidate past the supremum, a contradiction.

For the resulting field Z, g(Z,Z) and g(Z,T) are constant on each
integral curve. Far out, uniform C⁰ closeness to Minkowski bounds the
Euclidean speed there by these constants via the positive form
g − 2 T♭⊗T♭/g(T,T). Indeed choose the far radius so the reference
differs from Minkowski by <1/8 in operator norm. The perturbed
difference is then <1/4. Decompose a velocity as aT+Y with Y
g-orthogonal to T. Then |Y⁰|≤|Y|/4, g(Y,Y)≥5|Y|²/8 and
−g(T,T)≥3/4, giving a uniform lower bound for the reflected form. On bounded radial intervals down to the horizon,
stationarity and smooth collar extension bound speed. No trajectory
hits the horizon in finite time by tangency and uniqueness. Thus Z
is complete. On a sufficiently small common product sub-tube lying
inside the initial radial band, the global flow agrees for all times
with the periodic germ by uniqueness and invariance of that sub-tube.
The time-one isometry is the identity there and
therefore everywhere by connectedness and geodesic uniqueness. No
smaller positive period works on the collar. This completes the proposed argument for the claim.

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
