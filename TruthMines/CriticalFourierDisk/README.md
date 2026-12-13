# Critical transport on the ball from Fourier distance

Fix an integer dimension d ≥ 1 and a real h > 0. Put m = d/2 and **p = h + m > 1**.
Let μ and ν be Borel probability measures supported on the closed unit ball.
Write φ for the characteristic function, with phase ⟨x,ξ⟩ in radians. Consider
two discrepancy constraints, each imposed at every radius r > 0.

* Under `Uniform μ ν h D`, the absolute difference |φμ(rθ) − φν(rθ)| is at
  most D rʰ for all unit θ. This is the Fourier metric bound dₕ ≤ D.
* Under `Angular μ ν h D`, the root mean square of the same difference over
  uniform directions is at most D rʰ. Lean uses normalized orthogonal Haar
  rotations of every vector. The pointwise constraint implies this one.

Under either constraint the largest possible **Wₚᵖ has order
D √log(1/D)** as D decreases to zero. This statement concerns the infimum
of the expected p-th power of the distance over probability couplings.
The Lean theorems use measures with specified marginals throughout. In
particular, the estimate for Wₚ itself takes a p-th root on both sides.
All constants below can depend on d and h.

## A sharper statement about one plan

For a coupling γ set T(r) = rᵖ γ{|x−y| ≥ r}. The Lean definition is `tail γ p r`.

1. [`upper`](Upper.lean) gives one probability coupling γ for which **every**
   sequence tⱼ > 0 with 2tⱼ₊₁ ≤ tⱼ satisfies

       ∑_{j=0}^n T(tⱼ)² ≤ K² D²     for every n.

   This is the discrete form of a Lorentz L^{p,2p} estimate on the distance.
   It holds under the angular hypothesis, including D = 0. The very same
   coupling has finite p-cost, bounded by C D √H for H = log(1/D) ≥ 1 and D > 0.
2. [`lower`](Lower.lean) gives constants B ≥ 1 and a,c > 0. For every D > 0
   with H ≥ B, there are probabilities satisfying the **pointwise** constraint,
   an integer H/B ≤ N ≤ H, and positive vᵢ with vᵢ₊₁ ≥ 2vᵢ such that
   **every** probability coupling has

       T(vᵢ) ≥ a D / √N     for 0 ≤ i < N,
       ∫ |x−y|ᵖ dγ ≥ c D √H.

   The thresholds are common to all couplings. Reversing the finite list
   gives admissible decreasing thresholds, which one can then keep halving.
   Thus for any s in (0,2) the sum of (T/D)ˢ can grow at least as
   aˢ N^(1−s/2). This last interpretation is arithmetic from the displayed
   Lean bounds.

For example, in the plane d₁ ≤ D implies W₂² ≤ C D √log(1/D) for small D,
and the logarithm is necessary. For d = 3 and h = 2 the critical transport
order is 7/2. All support assumptions are almost sure bounds. No regularity
of either law or separate moment matching conditions are assumed. For
large h the Fourier hypothesis itself restricts the low moments.
The lower examples are finite mixtures of finite meshes and a common atom.
D is a budget, with no assertion of equality in the discrepancy constraint.

The [classification for general Fourier budgets](../FourierTail/README.md)
now gives the upper coupling used here. It also realizes arbitrary
admissible infinite distance laws up to one fixed contraction.

## Where the advance lies

[Terzioğlu and Murray](https://arxiv.org/abs/2605.00375), Proposition 4.4
and Section 7, discuss reverse comparison of transport with Fourier
metrics, in particular the quadratic distance d₂. The
[finite-moment estimates](../FourierTransport/README.md) in this repository
give the threshold (h+m)q/(q+m) at moment order q > h, h ≥ 1. This is
strictly below h+m at every finite q. The matching
[logarithmic losses at that threshold](../FourierCritical/README.md)
use growing support radii. They do not give the present compact threshold
by substitution. The [weighted moment comparison](../WeightedFourier/README.md)
uses transport of order h. [SobolevTransport](../SobolevTransport/README.md)
uses a Lebesgue integral over frequency and assumes strict subcriticality.

For p ≥ 2, [Zhang, Theorem 4.4](https://hexagonmath.org/2611.01367v1)
already gives a route to the **scalar upper estimate**. A smooth dual
test supported in a fixed ball has bounded p-th Fourier derivative in L²
and bounded Lipschitz norm. Smooth at scale D for an O(D) pairing error.
Fourier Cauchy–Schwarz above unit frequency then costs a square root of
the radial integral of 1/r up to scale 1/D, with a rapidly decaying
cutoff beyond. Low frequencies cost O(D) directly. We credit this route
and the idea of interpolating between dual potentials at a variable radius.
The joint estimate across arbitrary thresholds, the proof for all p > 1
including 1 < p < 2, and the sharpness construction are central here.
There is no assertion at p = 1.

## Upper proof

The issue is to pay for all scales with a single coupling. For a cost P,
consider its normalized values P(rᵢ)/rᵢᵖ on rᵢ = 256^(−i−1). We work with
a cone of continuous costs whose growth lies between powers 1+δ and
⌈p+δ⌉, with δ = (p−1)/2. These exponents control ratios at all positive
arguments. We show that the cost integral on one plan is at most a
constant times D times the ℓ² norm of the normalized values.

* [Spectral](Spectral.lean) and [View](View.lean) give the bound
  C D r^(−p) ‖f‖₂ for a signed pairing after smoothing a compactly
  supported test at scale r. This uses the shared Fourier pairing,
  Plancherel, decay of the smoothing kernel and angular averaging.
* The convolver identity in [WeakSlicing](../WeakSlicing/Commutator.lean)
  represents the interpolated dual test as a coarse term and smoothed
  differences of commutators. A commutator averages increments of the
  dual midpoint times a mask. A uniform height estimate on each
  increment would lose too much when summed.
* [Aperture](Aperture.lean) assigns each point x a length ℓ(x) from
  the inverse cost of the gap between the envelopes, with a positive
  floor at the finest scale. A nonzero mask implies ℓ ≤ Rᵢ throughout
  the corresponding segment, where Rᵢ is a fixed multiple of rᵢ.
  [Drift](Drift.lean) and [Steps](Steps.lean) subdivide this segment
  into M steps shorter than the floor. A single squared increment at
  x is bounded by a constant times

      (P(Rᵢ)/M)² min{ (ℓ(x)/Rᵢ)^(p−1), (Rᵢ/ℓ(x))^(p−1) }

  on a fixed ball, and vanishes outside. Cauchy–Schwarz on the M steps
  and translation invariance cancel M² after integration.
  [Commutator](Commutator.lean) passes this estimate through the average.
  The minima have a bounded sum pointwise over all i by geometric decay,
  as proved in [Density](Density.lean). This is where p > 1 enters.
* [Bills](Bills.lean) and [Dual](Dual.lean) pair the resulting square
  bounds with the spectral estimate and apply Cauchy–Schwarz across
  scales. [Plan](Plan.lean) uses the simultaneous moment construction
  from [TransportPlans](../Core/TransportPlans.lean) on the whole cone.
* The cost at threshold t in [Threshold](Threshold.lean) is

      rᵖ min{ (t/r)^δ, (r/t)^δ }     for r > 0.

  It dominates tᵖ when r ≥ t. Against a geometric family of thresholds
  the matrix of normalized costs has bounded row and column sums.
  [Schur](Schur.lean) and [Tests](Tests.lean) therefore allow the
  thresholds to be combined with coefficients T(t), yielding the
  square estimate. [Distances](Distances.lean) and [Moment](Moment.lean)
  sum down to distance D by Cauchy–Schwarz. [Ambient](Ambient.lean)
  transfers both bounds from the ball to the ambient space.

## Lower proof

Take b = min(h,1), q = p/b and
N = floor(H/(2(1+q+5h))). The argument uses q to parameterize the mixture.
The hypotheses only constrain support and Fourier discrepancy.

1. [Volume](Volume.lean) and [Cells](Cells.lean) pack N centers inside
   the ball of radius 1/2, separated from one another and the origin by
   at least 4L, where L = 1/(16 N^(1/d)). In particular N Lᵐ = 16^(−m) √N.
2. In cell i, scale the [Fourier meshes](../FourierTransport/Mesh.lean)
   by L about the chosen center. The relative pitch is
   rᵢ = (2ⁱ/2ᴺ)^(1/b). Use the same mass on both sides,

       aᵢ = t (1−2^(−q)) 2^(−qi),     t = D 2^(Nq) / (24 Lʰ).

   [Allocation](Allocation.lean) shows t ≤ 1 and [Mixture](Mixture.lean)
   puts the balance at the origin. Consecutive pitches at least double.
3. At frequency ξ, [Uniform](Uniform.lean) bounds the contribution by

       4 aᵢ rᵢᵐ (L rᵢ)ʰ |ξ|ʰ min{ uᵢ, 1/uᵢ },     uᵢ = (L rᵢ |ξ|)ᵇ

   for ξ ≠ 0, with zero contribution at the origin. The product
   aᵢ rᵢᵐ (L rᵢ)ʰ equals D (1−2^(−q))/24 and uᵢ doubles at each step.
   Thus the sum of the minima is at most 6. This uses the geometric
   pulse argument in [FourierCritical](../FourierCritical/Pulses.lean)
   with a positive power b, allowing h below one.
4. [Separated](Separated.lean) and [Mass](Mass.lean) show that the
   source mass in cell i has to move at least vᵢ = c₀ L rᵢ with c₀
   fixed by the mesh. It cannot reach another cell or the origin
   more cheaply. Then vᵢᵖ aᵢ is a constant times D Lᵐ, hence a constant
   times D/√N. [TailSum](TailSum.lean) bounds the sum of the normalized
   tails at these thresholds by twice the p-th cost of any plan.
   [Examples](Examples.lean) combines the construction, and
   [Lower](Lower.lean) converts √N to the stated √H bound.
