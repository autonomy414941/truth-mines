# Critical sliced transport requires a loss under weak moment bounds

The Results entry points in `TruthMines.Results.SlicingSharpness` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let S denote the Haar average of the first Wasserstein distances of two
probabilities on ℝ^d after projection onto (d−m)-planes. Fix 0 < m < d
and a real q > 1. Set

    a = q/(q+m),      s = (m+1)a.

[MomentSlicing](../MomentSlicing/README.md) gives a single coupling with
a weak s-tail estimate proportional to S^a under a weak q-tail bound on
the inputs. Away from s it gives strong moment estimates. Can we control
the strong s-moment by the same power of S?

## Lower bound

[CriticalLoss.lean](CriticalLoss.lean), theorem `critical_loss`, shows
that a growing logarithmic factor is necessary. For each d, m, q and
reference m-plane V there are constants M,c > 0 and 0 < δ ≤ 1 such that
**for every prescribed S in (0,δ)** there are bounded-support Borel
probabilities μ,ν with

    R^q ρ{|x| ≥ R} ≤ M       for every R > 0 and ρ = μ,ν,
    average μ ν V = S,

and every probability coupling γ of μ and ν satisfies

    ∫ |x−y|^s dγ ≥ c S^a (log(1/S))^(1−a).

The Lean statement includes integrability of the cost. The definition
[`average`](../../Core/Analysis/TransportDual/UnboundedSliced.lean) rotates by a Haar orthogonal
transformation and projects onto Vᗮ. It uses the supremum over normalized
1-Lipschitz tests for projected W₁. Its identification with projected
optimal transport by Kantorovich–Rubinstein duality is external.

The support radii and ordinary q-th moments can grow as S tends to zero.
The result leaves open the corresponding question under a **uniform
ordinary q-th moment bound**. It also leaves a gap in the logarithmic
power for weak tails. Integrating the minimum of 1, the weak s-bound
and the q-tail bound gives an upper estimate of order S^a log(1/S)
for fixed parameters.

## Relation to the literature

[Zighem, §5](https://arxiv.org/abs/2612.02888) asks about comparisons on
unbounded supports with moment control. We take both the projected and
averaging orders equal to one. The critical moment s here depends on
the tail exponent. It is distinct from the critical case on a fixed ball
for the sliced distance of order two.

[Carlier–Figalli–Mérigot–Wang, §2](https://arxiv.org/abs/2510.16465)
use moment cancellation in vertical translates of a common transverse
law for compact examples with line projections. Zighem's Proposition
4.2(i) also gives sharp one-scale examples for lines. Here we implement
the cancellation with probability laws, prove an angular estimate at
every projection rank, and combine separated copies at many different
radii. It is the accumulation over those radii that gives the loss.

## Proof guide

### One band

Fix an axis e of length one, a radius R and a spacing 0 < h ≤ R.
Start with point masses at Re and (R+h)e. At each step replace each
law by the equal mixture of itself and the opposite law translated by
he, then add independent noise R(z−⟨z,e⟩e) with z uniform in the unit
ball. After 2m steps the two laws lie in the ball of radius (6m+2)R.
The axial coordinates lie in [R,R+(2m+1)h]. The source puts mass at
least 2^(−2m) at axial coordinate R, while the target starts at R+h.
See [Cloud](Cloud.lean) and [Bands](Bands.lean).

For a fixed projection let r be the norm of the component of e in
its kernel. Test the projected difference with an arbitrary translated
1-Lipschitz function. Its absolute value is at most h throughout the
recursion. When r > 0 we can also realize the projected shift by he
by shifting the noise variable z by a vector v in the kernel with
⟨e,v⟩ = −h/R and |v| = h/(Rr). Translation of the unit ball changes
a bounded average by at most 2(d+1)|v| times the sup norm, by comparison
with the common inner ball. Each step therefore gains a factor at most
(d+1)h/(Rr). See [Noise](Noise.lean), [Contrast](Contrast.lean),
[Shift](Shift.lean) and [Directional](Directional.lean).

Together the two bounds give the profile C h (1+(Rr/h)²)^(−m).
Its Haar average is at most C' h (h/R)^m. Indeed the profile decreases
radially, so its spherical average is bounded by the unit ball average.
Integrating in the m kernel coordinates gives the desired factor, since
(1+|u|²)^(−m) is integrable on ℝ^m. This is
[`band_average`](Angular.lean), using [CapIntegral](CapIntegral.lean).

### Equal contributions at all radii

For i = 0,…,N−1 take

    R_i = 2^i,      w_i = R_i^(−q) − R_(i+1)^(−q),
    κ = 1/(4(2m+1)),      L = κ^(m+1) 2^(−N(q−1)),
    h_i = (L R_i^(q+m))^(1/(m+1)).

Mix the bands with weights w_i and put the remaining mass at zero.
Since h_i ≤ κ R_i, the intervals of axial coordinates are separated.
Telescoping the weights gives a uniform weak q-tail bound with
M = (6m+2)^q. Convexity bounds the average projected cost by B N L,
since w_i h_i (h_i/R_i)^m = (1−2^(−q)) L. See
[DyadicWeights](../../Core/Analysis/TransportDual/DyadicWeights.lean), [DyadicLayers](../../Core/Analysis/TransportDual/DyadicLayers.lean), [Parameters](Parameters.lean), [Pile](Pile.lean) and
[PileBounds](PileBounds.lean).

On the other hand **no** target band meets the open interval of
radius h_i about R_i in the axial coordinate. The distance to the
complement of the union of these intervals, raised to s, is a single
continuous test against the source. It bounds the transport cost from
below even for plans moving mass between different bands. The i-th
band contributes at least

    2^(−2m) w_i h_i^s = 2^(−2m) (1−2^(−q)) L^a.

This is the lower bound in [Holes](Holes.lean) and
[PlanLower](PlanLower.lean).

### Prescribing S

Use the first positive N for which B N L ≤ S. For small S, minimality
gives S ≤ 2^(q−1) B N L and log(1/S) ≤ C N. Thus N L^a gives the stated
lower bound. To attain S exactly, move a fraction of the target to zero.
This preserves all the holes and the tail bound. When the entire target
is at zero the sliced distance is bounded below independently of N,
by the weak endpoint and the source mass at norm at least one.
Continuity in the fraction finishes the construction. See
[Logarithm](Logarithm.lean), [Anchor](Anchor.lean) and
[Adjustment](Adjustment.lean).
