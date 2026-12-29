# Inverse sliced transport under polynomial tails

The Results entry points in `TruthMines.Results.MomentSlicing` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let μ and ν be arbitrary Borel probabilities on Euclidean space ℝ^d. Let S be
the mean first Wasserstein distance between their orthogonal projections
onto uniformly rotated (d−m)-planes, 1 ≤ m < d. Suppose that for some
real q > 1, all R > 0 and both ρ = μ, ν,

    R^q ρ{|x| ≥ R} ≤ M.

For instance either law can have an infinite q-th moment. Set

    a = q/(q+m),       s = (m+1)a,       1 < s < q.

## Theorem

[Endpoint.lean](Endpoint.lean), theorem `endpoint`, gives one probability
coupling γ of μ and ν. With D = |x−y|, simultaneously

* for every t > 0,

      t^s γ{D ≥ t} ≤ A,       A = C^s [q/(q−1)] M^(1−a) S^a,

  where C is an absolute constant, and

* for every real 0 < p < q other than s,

      ∫ D^p dγ ≤ C(m,q,p) M^((p−u)/q) S^u,
      u = min{p/(m+1), (q−p)/(q−1)}.

The switch occurs at p = s. The second bound is obtained by integrating
the first one together with the probability bound and
`t^q γ{D ≥ t} ≤ 2^(q+1) M`. The smaller-power estimate is exactly
`s/(s−p) A^(p/s)`. The constants for both regimes are in
[PowerTailScaling.lean](../../Core/Analysis/TransportDual/PowerTailScaling.lean). The critical estimate in this theorem
is a weak bound.

In particular, for line projections the first Wasserstein distance is at most

    C(q) M^((d−1)/(qd)) S^(1/d).

Indeed s ≥ 2q/(q+1), so the constant here can be taken independently of
dimension. The corollary `first_moment` specializes to an ordinary q-th
moment bound, using `Tails.of_moment`. The formal outputs are inequalities
on actual plans and include integrability. This implies the corresponding
upper bounds for infima over all plans.

[UnboundedSliced.lean](../../Core/Analysis/TransportDual/UnboundedSliced.lean) defines S as `average`. The formal
coordinates are a Haar orthogonal transformation followed by projection
onto the orthogonal complement of a fixed m-plane. Each projected distance
is the supremum of differences of integrals over 1-Lipschitz real functions
on the ambient space vanishing at zero. The definition uses the standard
Kantorovich–Rubinstein dual convention. The identification with the
infimum on the projected spaces is external. Restricting or composing with
the orthogonal projection preserves the relevant test class.

## Comparison

* [Zighem, §5](https://arxiv.org/abs/2612.02888) raises the unbounded-support
  extension under moment bounds and the dependence on dimension. Here we
  use first distances averaged over directions, including the case of
  line projections with both slice and averaging order one in Remark 3.6.
* [Letrouit–Mérigot, Theorems 1.8 and 3.1](https://arxiv.org/abs/2610.12029)
  prove a Hölder comparison under finite q-th moments. In particular for
  p = 1 on lines their exponent on S is (q−1)/(dq−1) in odd dimension and
  (q−1)/((d+1)q−1) in even dimension. The present exponent is 1/d under
  just the tail hypothesis. For p ≥ 1 the mean first distance is also
  controlled by the usual p-sliced distance.
* [Carlier–Figalli–Mérigot–Wang, Corollary 2.2](https://arxiv.org/abs/2510.16465)
  get 1/d in odd dimension under exponential moments with a logarithmic
  loss. Their Theorem 3.1 treats higher-dimensional projections on bounded
  supports. [Bobkov–Götze, Theorem 1.1](https://arxiv.org/abs/2412.10276)
  use the maximum over projections. The local estimates in
  [WeakSlicing](../WeakSlicing/README.md) concern compactly supported laws.
* For 1 ≤ p < q on lines the powers in the strong bounds cannot increase.
  The compact oscillation examples of [Zighem, §4](https://arxiv.org/abs/2612.02888)
  give W₁ of order ε and S of order at most ε^d, forcing u ≤ p/d. For the
  other restriction compare δ₀ with the law moving mass R^(−q) from
  zero to R times a fixed unit vector. Its q-th moment is one, its
  p-th transport cost is R^(p−q) and S ≤ R^(1−q). This forces
  u ≤ (q−p)/(q−1). These optimality comparisons explain the exponents
  and are external to the Lean upper bounds.

## Proof

1. **Separate the two radii.** For an auxiliary truncated law, mark the
   entire tail at a fixed boundary point after scaling the open input ball
   by the inverse of its radius. [Inverse.lean](Inverse.lean) allows the
   support radius of the test to be independent of that input radius.
   Along each discarded fiber the retained displacement is orthogonal to
   the fiber. Its presence does not enlarge the ball of integration needed
   for the test. The odd-codimension argument generalizes
   [WeakSlicing](../WeakSlicing/OneScale.lean). In even codimension,
   [Even.lean](Even.lean) identifies the radial smoothing law directly
   using an isometry, without the extra Abel integral.
2. **Remove the auxiliary truncation.** Given a reference length L, send
   the input radius U to infinity. [Extension.lean](Extension.lean) extends
   compact potential pairs to ambient Lipschitz tests. The error on the
   right is controlled by the two first-moment tails beyond U, which
   vanish. For a test f supported on the ball of radius 5R, and a geometric
   smoothing scale r, [Passage.lean](Passage.lean) gives

       |∫ smooth_r f(x/L) d(μ−ν)| ≤ 64^(m+1) (R/r)^m Lip(f) S/L.

3. **Choose the spatial cutoff afresh at every transport scale.** Take L
   so that `64^(m+1) S/L = M/L^q` for positive S and M. On the compact
   laws marked at L, estimate tests of size H and Lipschitz constant H/r.
   Take `R = r^((m+1)/(q+m))`, so r ≤ R ≤ 1. Apply step 2 after multiplying
   by a window equal to one on the ball of radius 2R. The difference
   costs at most twice H times the mass outside radius LR in each input
   law. Both the localized inverse and the tail error thus cost a constant
   times `H (M/L^q) r^(−s)`. See [Scale.lean](Scale.lean).
4. **Select the plan before selecting the threshold.** The dual potential
   construction of [WeakSlicing](../WeakSlicing/README.md) decomposes a
   continuous interpolant into smoothed pieces. [Sizes.lean](Sizes.lean)
   controls their size as well as their Lipschitz constant. The sum in
   [Funding.lean](Funding.lean) charges a cost function P by the sum of
   `P(r)/r^s` over the scales. [Plan.lean](Plan.lean) applies the
   simultaneous moment cone theorem to all these costs. For k = ⌈s⌉ we
   use a threshold test equal to `min(t^k r, r^(k+2)/t)` on r ≥ 0.
   Dividing by r^s gives a geometric sum on each side of t and costs at
   most `4q/(q−1) t^(k+1−s)`. Choosing k in terms of s bounds the
   construction constants by an absolute constant to the power s.
5. **Restore both tails.** [Restore.lean](Restore.lean) replaces marked
   coordinates with independent conditional draws from the omitted
   marginals. [Large.lean](Large.lean) uses the marked mass when t ≤ 2L,
   and the original radial tail bounds when t ≥ 2L. If S = 0 the argument
   works for every L. [Separation.lean](Separation.lean) then compares
   closed sets with their thickenings and uses the diagonal coupling.
   Finally [WeakMoment.lean](../../Core/MeasureTheory/WeakMoment.lean)
   integrates the tails to get all the noncritical powers on the same plan.
