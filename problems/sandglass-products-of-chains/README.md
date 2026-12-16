# Ahlswede and Simonyi's Sandglass Conjecture on products of chains

Status: open

## Target

For a product of finite chains of cardinalities mᵢ, show that every recovering pair has product of sizes at most ∏⌊(mᵢ+1)²/4⌋. This is the size product of the largest full sandglass. Here a∨b must determine a and a∧b must determine b. [Ahlswede and Simonyi (1994), Section 2](https://www.renyi.hu/~simonyi/sandglass.pdf#page=3) gave the statement and proved the case of two chains. [Csákány (2000)](https://doi.org/10.1016/S1571-0653(05)80131-3) proved the case of three chains and the case of sufficiently long chains for any fixed number of factors.

## Central gap

The exact result for all odd cardinalities and the continuous bound ∏((mᵢ+1)/2)² for arbitrary factors are proved. The gap is 1/4 per even-sized factor before multiplying the bounds. For even cardinalities genuine recovery is essential.

## Ruled out

- Argument: an approach using only fixed-opposite-message decoding cannot give the floor for all even sizes, since on the two-element chain Tolhuizen's construction attains the larger cancellative exponent 9/4.

- Argument: for every fixed even cardinality 2h, the relaxation used in the upper bound is sharp in exponential rate. Use two binary cancellative families of pn-sets with p=1/(2h+1) and rate h₂(p)−p per side, as in [PR #608](https://github.com/tomato414941/truth-mines/pull/608). In the first family send h−1 on the set, and one of the h letters h,...,2h−1 freely elsewhere. In the second send h on the set and one of 0,...,h−1 freely elsewhere. On the join, positions below h give the first difference. On the meet, positions at least h give the second difference. The decoder knowing the opposite input recovers the binary set and can read all extra letters off the join or meet outside its own set. Each rate is h₂(p)−p+(1−p)log₂ h=log₂(h+1/2), which beats the full sandglass product h(h+1) per coordinate.

## Next

For even sizes consider the structured class where letters outside the middle pair are private, as in the construction above. The decoder now has to succeed against every opposite set, including choices having different private locations. This is a weighted version of the Boolean question with extra private labels. A direct extremal argument for this class might identify the missing correction.

## Branch / PR

[PR #618](https://github.com/tomato414941/truth-mines/pull/618) on odd-chain-sandglass, Ready. All eight Lean modules passed local builds and compiled audit, static gate passed. TruthMines.ChainSandglass.odd_sandglass proves the exact maximum ∏(kᵢ+1)² for mᵢ=2kᵢ+1, including realization by the full sandglass at the midpoint. The theorem cancels_bound proves the continuous bound without parity assumptions.

## Projection tests

For one coordinate choose a cut between l and l+1 and a splitting parameter α in [0,1]. Give first letters up to l unit weight and l+1 weight α, and give second letters above l unit weight and l weight 1−α. All other weights vanish. For the join distribution with second input l, put mass α on l+1 and 1−α on l. For the meet with first input l+1 do the same. For higher second letters or lower first letters the corresponding output distribution is concentrated on the fixed input. All remaining distributions vanish. Multiplying the probabilities of the observed join and meet gives the product of the two weights. Also allow selecting any single pair of letters with weight one.

Tensor these distributions. The two probability matrices have column or row sums at most one by injectivity, and entrywise product equal to the outer product of the two word weights. A scaled AM–GM inequality gives a partition function product at most one.

To replace a coordinate by unit weights, write A,B for the two maximal slice weights and p,q for the total weights divided by the respective maxima. Singleton tests give AB≤K for the current budget K. The above cut tests give any weight sums u and m+1−u for 1≤u≤m. Take u=(m+1+q−p)/2, z=max(0,(p+q−m+1)/2). Since each missing unit costs at most the maximum, the two weighted sums are at least Az and Bz, giving ABz²≤K. Hence ABpq≤AB(z+(m−1)/2)²≤K((m+1)/2)². Induct on the replaced coordinates.
