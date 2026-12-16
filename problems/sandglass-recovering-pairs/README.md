# Simonyi's sandglass conjecture for recovering pairs

Status: open

## Target

For two families of subsets of an n-set, assume A∖B determines A and B∖A determines B over all pairs. Prove |𝒜| |ℬ| ≤ 2ⁿ or improve the best upper bound. See [problem and recent attempts](https://www.gokhanmergen.com/agentic-information-theory/problems/sandglass-conjecture.html), [Costa (2026)](https://arxiv.org/abs/2610.03851) and [Fang–Huang on cancellative pairs](https://arxiv.org/abs/2609.01483).

## Central gap

The sharp conjecture is attained by complementary subcubes. Costa obtained 2.23949ⁿ, and an unverified December 13 writeup claims 2.2257ⁿ via a pointwise entropy inequality optimized over conditioning on prefixes. The two-draw mask argument below proves 2.209ⁿ. Its key remaining gap is that it treats the residual projections of the same conditional family as arbitrarily efficient for every possible first draw.

## Ruled out

- Argument: an argument using only cancellativity cannot reach 2ⁿ, because Tolhuizen's symmetric construction reaches (2.25−o(1))ⁿ for the weaker property.

## Next

Explore constraints on the residual uncertainty that can be obtained by choosing the second draw dependently on the first. Also test simultaneous scaled laws at different mask odds, via relative entropy between them.

## Branch / PR

[PR #583](https://github.com/tomato414941/truth-mines/pull/583) on sandglass-noisy-union, merged. The full inequality, including empty families, is checked in Lean as TruthMines.Sandglass.recovering_pair_bound.

## Verified bound

Let C be a random subset of the vacant coordinates, thinning each with probability s=13/20. Weight (A,B,C) proportionally to u_A v_B λ^|C| for λ=s/(1−s), with A,B disjoint from C. Matrix scaling of (1+λ)^|vacant| gives uniform A and B marginals. Given C they are independent. Let a,b be the conditional probabilities that a coordinate is absent from A,B respectively. Write R=log |𝒜||ℬ| and K=H(A|C)+H(B|C).

1. Recoverability gives R+V ≤ H(A∖B)+H(B∖A), where V is the sum of the two conditional projection entropies H(B restricted to A | A,C) and its swap. For K−V, introduce a fresh A' given C. Since B∖A' recovers B, an encoder of B that has already sent B restricted to A needs only send the coordinates outside A and A'. Thus K−V ≤ ∑ E[a² h(b)+b² h(a)] by subadditivity. Likewise K ≤ ∑ E[a h(b)+b h(a)].
2. R=2H(C)+K−H(C|A)−H(C|B). The conditional entropies subtracted here are bounded below by the sum of the single-coordinate entropies conditioned on all other coordinates and the indicated set. On i outside C this costs a φ(λ b)+b φ(λ a) in expectation, where φ(z)=(1+z)log(1+z)−z log z, using the odds of adding i to C.
3. R ≤ H(C)+K+E|C| log λ−log(1+λ) ∑ Pr(i∉A)Pr(i∉B) by comparing the scaled law to independent uniform A,B.

Mix the difference bound, the identity and the independent comparison with weights .212,.488,.300. Use entropy tangents at .195 for differences and .307 for C, and linearize the product at 2/3 using the difference entropy curvature to absorb asymmetry. A numerical scan puts the maximum of the resulting two-variable function near log(2.20853). A 36-point mesh suffices for 2.209ⁿ in Lean. For each interval use a common entropy tangent and an insertion-cost secant. After these replacements the local inequality is separately convex, so it suffices to check pairs of endpoints. No numerical optimization is used in verification.

## Dependent draw proposal

In the two-draw argument choose A,A′ with the prescribed conditional marginals but negative correlations. Fix a member B₀ and reveal coordinates outside B₀ in order. With p the current conditional absence probability, perturb the independent conditional bit coupling by a density 1−U U′ where U is proportional to the centered bit, |U|≤1, E[U² | past]≤ρ=.36 and E[U bit | past]=r(p). Take r to be a smooth lower estimate on min(p,1−p,√(ρ p(1−p))). An induction on the revealed coordinates should trap the covariance of every function between −ρ and ρ² times its variance, and save (1+ρ)(E r(p))² on the upper side for each revealed bit. The entropy loss in replacing p by the marginal pays for the curvature of r. Since A∖B₀ determines A, the sum of these conditional entropies is exactly H(A). Averaging over B₀ and C, the prospective local objective has a numerical maximum below log(2.199). This would cross 2.2 by a new coupling argument.
