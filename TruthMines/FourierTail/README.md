# Which distance distributions can a Fourier bound force?

Let μ and ν be Borel probability measures on the closed unit ball of
Euclidean space of dimension d ≥ 1. For a probability coupling γ set
Tγ(r) = γ{|x−y| ≥ r}. We describe the possible tails up to two fixed
changes of distance scale. In the converse direction we realize the
prescribed probabilities **exactly**, including at atoms, by a coupling
that minimizes every distance tail simultaneously.

## Statement

Put m = d/2. Fix real numbers 0 < a ≤ b with m+a > 1. A
[budget](Profile.lean) M is zero at 0, positive at positive radii, and
satisfies the ratio bounds

    (y/x)^a ≤ M(y)/M(x) ≤ (y/x)^b     for 0 < x ≤ y.

Let φμ(ξ) be the expectation of exp(i⟨x,ξ⟩) under μ. The pointwise
Fourier constraint is |φμ(ξ)−φν(ξ)| ≤ M(|ξ|). The weaker spherical
constraint bounds the root mean square of the difference on each
frequency sphere by the same number. We use normalized Haar rotations.

A [grid](Admissible.lean) is any sequence of positive numbers tᵢ with
t₀ ≤ 1 and 2tᵢ₊₁ ≤ tᵢ. Write W(r) = r^m / M(1/r). Call a sequence g
**admissible** on this grid if 0 ≤ g₀ ≤ g₁ ≤ … ≤ 1 and

    ∑ᵢ (W(tᵢ) gᵢ)² ≤ 1.

All infinite inequalities in the statement are bounds for every finite
prefix. The main theorem [`classification`](Classification.lean) gives
0 < c ≤ 1 ≤ C depending only on d, a and b. For **every** budget M the
following hold.

* For every pair satisfying the spherical constraint there is **one**
  probability coupling γ such that gᵢ = Tγ(C tᵢ) is admissible on
  **every** grid.
* Given any grid and any admissible g, there are probabilities μ, ν on
  the unit ball satisfying the **pointwise** constraint, and a probability
  coupling γ of these measures, such that Tγ(c tᵢ) = gᵢ for all i.
  The distance under γ lies almost surely in {0} ∪ {c tᵢ | i ≥ 0}.
  For **every** coupling η of these marginals and **every** real r,
  Tγ(r) ≤ Tη(r).

In [`upper`](Upper.lean) one may instead keep the distances unscaled,
drop t₀ ≤ 1, and use any multiplier D ≥ 0 on M. The bound for the
square sum then becomes K²D². The [realization theorem](Lower.lean) by
itself only needs a > 0. The restriction m+a > 1 enters the upper proof.
The result makes no assertion that arbitrary pairs have a coupling
minimizing all tails.

For instance, M(x) = D x^h with D,h > 0 gives the square condition
∑ᵢ(tᵢ^(h+m) gᵢ)² ≤ D². The theorem also applies to budgets whose logarithmic
slope switches between a and b at arbitrarily many scales. The test
at each distance uses the value of M at its reciprocal.

## How the upper proof works

[Growth](Growth.lean) and [Filter](Filter.lean) bound the pairing with a
test f smoothed at scale r by a constant times D ‖f‖₂ / W(r). After
rescaling to unit smoothing, the error is bounded on each frequency
sphere by a constant times D M(1/r) (1+|ξ|)^b. Decay of the smoothing
kernel absorbs this growth. The volume change gives r^(−m).

We use the [critical compact transport proof](../CriticalFourierDisk/README.md)
with independent lower and upper exponents p = m+a and q = m+b.
The spatial weight W has corresponding ratio bounds. The interpolated
transport dual and the cone argument now use the ℓ² norm of P(rᵢ)/W(rᵢ)
for the cost P, where rᵢ = 256^(−i−1). The positive lower growth margin
δ = (p−1)/2 gives summability of the spatial integrals of the squared
increments. The upper power q controls the cost of fixed dilations.

To recover a tail at distance t use the
[continuous cost](../CriticalFourierDisk/Threshold.lean)

    Pₜ(r) = W(t) min{ (r/t)^(p−δ), (r/t)^(q+δ) }    for r ≥ 0.

It dominates W(t) when r ≥ t. At all positive r its ratio to W(r)
is bounded by min{(r/t)^δ,(t/r)^δ}. Thus the matrix of ratios for two
geometric grids has uniformly bounded row and column sums. The
[simultaneous tests](../CriticalFourierDisk/Tests.lean) give the square
bound. Since W(Cr) ≥ C W(r) for C ≥ 1, expanding distances absorbs K.

## How the realization works

**Volume allocation.** Put u₀ = g₀ and uᵢ = gᵢ−gᵢ₋₁ for i > 0.
[Choose](Sizes.lean)

    sᵢ = max{ tᵢ, (W(tᵢ) gᵢ)^(1/m) },     rᵢ = tᵢ / sᵢ.

Then 0 < rᵢ ≤ 1, ∑ᵢ sᵢ^d ≤ 3 and uᵢ rᵢ^m ≤ M(1/tᵢ).
For one small κ > 0 put Lᵢ = κ sᵢ. We can
[pack](Packing.lean) the balls of radii Lᵢ with centers in the half
ball, pairwise center separation ≥ 4 max{Lᵢ,Lⱼ}, and distance to the
origin ≥ 4 Lᵢ. For each finite family we remove a smallest ball and
reinsert it by a volume bound. [Compactness](Cells.lean) passes only
the centers and their closed inequalities to the countable limit.

**Exact matching.** The [mesh theorem](../FourierTransport/Mesh.lean)
now tracks a [constant-distance coupling](../FourierTransport/Alignment.lean)
through every finite difference, translation and sign flip of the
Rudin–Shapiro recursion. At relative resolution rᵢ and order n = ⌈b⌉,
all matched pairs are at distance ρ rᵢ for ρ = 1/(2√d 2^(n+1)). Every
source point in the carrier is at least this far from every target point.
[Placing the mesh](Matches.lean) in ball i gives step κρ tᵢ and
[separation](Carriers.lean) from every other target as well.

Mix the joint probabilities with masses uᵢ and place the remainder at
(0,0). This is an actual [countable sum](Mixture.lean) of measures, so
[closed tail probabilities](Mass.lean) include the mass at the
threshold exactly. Almost surely each source point is matched to a
nearest point in one common full-measure target set. At any distance r,
the source points at least r from that set form a closed set. Its mass
is a lower bound for every coupling's tail and our coupling attains it.
See [Nearest](Nearest.lean) and [Plan](Plan.lean).

**Frequency control.** The contribution from ball i at frequency ξ has
modulus at most

    4 M(1/tᵢ) min{1, (κ tᵢ |ξ|)^(n+1)}.

For x = κ |ξ| > 0, the [ratio bounds](Band.lean) make this at most
4 M(x) min{(tᵢ x)^σ,(tᵢ x)^(−σ)} with σ = min{a,1}.
The sum of these geometric factors is bounded independently of x and
the grid. Since M(κ |ξ|) ≤ κ^a M(|ξ|), a [fixed small κ](Shrink.lean)
suffices. [Series](Series.lean) and [Frequency](Frequency.lean) pass
the bound to the full mixture.

## Comparison

The nearest-point condition is classical. In particular,
[Niles-Weed and Shkrob](https://arxiv.org/abs/2608.13374), Condition 1.2
and Lemma 3.1, use it for simultaneous optimality of power costs. Here
we build it into the Fourier construction while prescribing all the
masses and distances.

The sharp scalar estimate and Lorentz upper bound for a single power in
[CriticalFourierDisk](../CriticalFourierDisk/README.md) are the nearest
results here. Its lower construction gave a finite set of equally charged
scales with a common tail lower bound. It did not realize arbitrary
infinite distributions or prove simultaneous minimization. Replacing a
variable budget by bounding powers can lose unbounded factors across
scales. The power case now uses the general upper proof.

[Terzioğlu and Murray](https://arxiv.org/abs/2605.00375), Proposition 4.4
and Section 7, and [Mohammadi](https://arxiv.org/abs/2609.23163), Theorem 43,
study scalar transport estimates under Fourier or integral discrepancy
constraints. [Zhang](https://hexagonmath.org/2611.01367v1), Theorem 4.4,
gives regular dual tests for power costs of order at least two, as discussed
in the compact power case. The inverse question here asks which entire
tail sequences can be forced under a prescribed frequency bound.
