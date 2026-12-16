# Simonyi's sandglass conjecture for recovering pairs

Status: parked

## Target

For two families of subsets of an n-set, assume A∖B determines A and B∖A determines B over all pairs. Prove |𝒜| |ℬ| ≤ 2ⁿ or improve the best upper bound. See [problem and recent attempts](https://www.gokhanmergen.com/agentic-information-theory/problems/sandglass-conjecture.html), [Costa (2026)](https://arxiv.org/abs/2610.03851) and [Fang–Huang on cancellative pairs](https://arxiv.org/abs/2609.01483).

## Central gap

The sharp conjecture is attained by complementary subcubes. Costa obtained 2.23949ⁿ, and an unverified December 13 writeup claims 2.2257ⁿ via a pointwise entropy inequality optimized over conditioning on prefixes. The mask and antithetic second-draw argument below proves 2.199ⁿ. The analysis still uses the sum of individual bit entropies for the residual joint projection. It also ignores relationships between couplings with different odds.

## Ruled out

- Argument: an argument using only cancellativity cannot reach 2ⁿ, because Tolhuizen's symmetric construction reaches (2.25−o(1))ⁿ for the weaker property.

- Computation: a second mask of occupied coordinates, with the two sets of conditional entropy constraints below, did not improve the sampled optimization. This tests that particular relaxation only.

## Next

Test simultaneous scaled laws at different mask odds via relative entropy between them. If F(t)=max(H(A,B)−R+t E|vacant|) over couplings of uniform marginals, then F(t)≥F(s)+(t−s)E_s|vacant|. The current independent comparison uses only s=0. Seek a constraint on the joint efficiencies of residual projections or a new treatment of how their probabilities vary across masks.

## Branch / PR

[PR #583](https://github.com/tomato414941/truth-mines/pull/583) on sandglass-noisy-union, merged. The full inequality, including empty families, is checked in Lean as TruthMines.Sandglass.recovering_pair_bound.

[PR #589](https://github.com/tomato414941/truth-mines/pull/589) on sandglass-antithetic-draws, merged after approval. The Lean theorem TruthMines.Sandglass.Antithetic.recovering_pair_bound gives 2.199ⁿ. All 27 affected modules passed the compiled axiom audit.

## Independent second draw

Let C be a random subset of the vacant coordinates, thinning each with probability s=13/20. Weight (A,B,C) proportionally to u_A v_B λ^|C| for λ=s/(1−s), with A,B disjoint from C. Matrix scaling of (1+λ)^|vacant| gives uniform A and B marginals. Given C they are independent. Let a,b be the conditional probabilities that a coordinate is absent from A,B respectively. Write R=log |𝒜||ℬ| and K=H(A|C)+H(B|C).

1. Recoverability gives R+V ≤ H(A∖B)+H(B∖A), where V is the sum of the two conditional projection entropies H(B restricted to A | A,C) and its swap. For K−V, introduce a fresh A' given C. Since B∖A' recovers B, an encoder of B that has already sent B restricted to A needs only send the coordinates outside A and A'. Thus K−V ≤ ∑ E[a² h(b)+b² h(a)] by subadditivity. Likewise K ≤ ∑ E[a h(b)+b h(a)].
2. R=2H(C)+K−H(C|A)−H(C|B). The conditional entropies subtracted here are bounded below by the sum of the single-coordinate entropies conditioned on all other coordinates and the indicated set. On i outside C this costs a φ(λ b)+b φ(λ a) in expectation, where φ(z)=(1+z)log(1+z)−z log z, using the odds of adding i to C.
3. R ≤ H(C)+K+E|C| log λ−log(1+λ) ∑ Pr(i∉A)Pr(i∉B) by comparing the scaled law to independent uniform A,B.

Mix the difference bound, the identity and the independent comparison with weights .212,.488,.300. Use entropy tangents at .195 for differences and .307 for C, and linearize the product at 2/3 using the difference entropy curvature to absorb asymmetry. A numerical scan puts the maximum of the resulting two-variable function near log(2.20853). A 36-point mesh suffices for 2.209ⁿ in Lean. For each interval use a common entropy tangent and an insertion-cost secant. After these replacements the local inequality is separately convex, so it suffices to check pairs of endpoints. No numerical optimization is used in verification.

## Dependent second draw

In the two-draw argument choose A,A′ with the prescribed conditional marginals and a negative perturbation of successive conditional laws. Fix a member B₀ and reveal coordinates outside B₀ in order. With p the current conditional absence probability, perturb the independent conditional bit coupling by a density 1−U U′ where U is proportional to the centered bit, |U|≤1, E[U² | past]≤ρ=.36 and E[U bit | past]=r(p). Take r(p)=max(0, .3−(2/3)(p−.5)²−(9/4)dist(p,[1/3,2/3])²), a lower estimate on min(p,1−p,√(ρ p(1−p))). An induction on the revealed coordinates traps the covariance of every function between −ρ and ρ² times its variance, and saves (1+ρ)(E r(p))² on the upper side for each revealed bit. The entropy loss in replacing p by the marginal pays for the curvature of r. Since A∖B₀ determines A, the sum of these conditional entropies is exactly H(A). In notation from above the resulting bound is .594 H(A|C)+.203(H(B|C)−H(A∖B | A,C)) ≤ ∑ E[.594 b h(a)+.203(a²+ρ²a(1−a)−(1+ρ)b r(a)²)h(b)]. Combine both directions with the mask bounds using weights .203,.519,.278. Lean checks the exact bound 2.199ⁿ using a 35-node mesh and two further product interpolants.


## A second mask on the common intersection

Argument. Both differences determine the entire common intersection T, since A∖B determines A and hence A∩B, and conversely. Let D thin T with inclusion probability s. Then A,B are independent given D under the same scaled coupling as for C, by factoring (1+λ)^|vacant| as a row factor, column factor and (1+λ)^|T|. With I=I(A;B), h_D=H(D)−E|T|h(s), and V₀=H(T|A)+H(T|B), conditional independence implies K_D=R−I−h_D and V_D=H(T|A,D)+H(T|B,D)=V₀−h_D+I. Thus K_D−V_D=R−V₀−2I. One may impose all the projection bounds on the law after either kind of mask, keeping a common I, R and common expected bit totals.

Computation. A linear relaxation with independent arrays of posterior masses on the two grids, common expected bit totals, mask insertion bounds, the independent comparison, entropy tangents, and projection estimates was tested on a mesh of width 1/28. At s=.65 the optimum remained around 2.2084 for independent second draws, and around 2.1982 with the antithetic corrections. The second array can use strongly asymmetric marginals varying across masks. A useful next test would link the two arrays of posterior probabilities themselves or force a lower bound on h_D from the first array.

The result for the Boolean lattice remains open. A separate opportunity is Remark 3 of [Ahlswede–Simonyi (1994)](https://www.renyi.hu/~simonyi/sandglass.pdf#page=3) on arbitrary finite lattices. This is being pursued as a distinct question.
