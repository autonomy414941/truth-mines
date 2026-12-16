# Recovering sets in the Boolean lattice

Status: open

## Target

Determine the exponential rate for a family R of subsets of an n-set in which the unordered pairs of different members have unique unions and unique intersections. [Bidkhori and Huang (2011), Definition 2.2, Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p75/pdf/#page=3) give the entropy bound √3 · 2^(n h₂(1/4)/2), exponent approximately 0.40564 (printed as 0.4056). The literal four-distinct-member hypothesis also allows unrestricted families of size at most three.

## Central gap

[PR #624](https://github.com/tomato414941/truth-mines/pull/624) proves |R|≤√3 · 2^(0.4037 n) in Lean, including the small cases. A benchmark lower rate is 1/4. Use a binary Sidon set on 2d bits, namely the binary coordinates of (x,x³) in the field of size 2^d, then replace each bit by the pair (b,1−b). Each output determines the integer sums and hence the field sum and sum of cubes, determining the two distinct inputs via a quadratic. The exact rate remains open.

### Upper bound mechanism

Use nats. Resample two uniform words conditionally on earlier bits with density 1−UU′ relative to independent cell resampling, where U is half the centered next bit. The perturbation preserves marginals and previously exposed bits. If V is the mean conditional variance of the bit, its covariance δ across the two samples is at most 1/1024−0.265625 V². A new entropy transport inequality bounds the loss of joint entropy by V²/16+0.000016. The quadratic entropy tangent at one quarter handles biased marginals in the output estimates.

Summing gives for every coordinate subset S and uniform X in R

    2 ln |R| + 0.042 H(X∩S)
      ≤ ln 3 + (0.562345+1.0986/1024)n + 0.01583 |S|.

Apply this to a member and its complement. At most one of the two projections has a collision and each is injective away from the fixed member. One binary flag accounts for the possible loss across both estimates.

## Ruled out

- Argument: For two independent unbiased bits both the union and intersection have entropy h₂(1/4), so bounding just their separate marginal entropies cannot save anything at the balanced law.
- Argument and computation: Take all concatenations of a strongly cancellative middle-layer block, and give each concatenation an independent uniform balanced tail. The first moment test deleting one word per collision cannot exceed rate 1/4 for any paired block, or for any such block of even length at most ten. A type count for tail OR collisions and a Fourier convexity estimate give the paired obstruction. Two exhaustive searches agree that a middle-layer strongly cancellative block of length 2k≤10 with more than 2^(k−1) elements must be paired. Smaller blocks have too many unavoidable collisions from order reversal. This is exploratory evidence, with details and scope in the turn log.
- Computation: A random greedy search over 10,000 orderings each at block lengths 8, 10, 12 and 14 found no block beating the necessary first moment threshold. This does not exclude other larger blocks.

## Next

Try dependent tails exploiting the disjoint-direction rectangles that give collisions of paired prefixes. On the converse, use that both output observations recover the same pair to go beyond the separate marginal entropy estimates in the coupling proof. Keep distinct the Sidon problem on the shorter binary cube, whose pair sums give a sufficient construction but impose more structure.

## Branch / PR

[PR #624](https://github.com/tomato414941/truth-mines/pull/624) — boolean-recovering-sets, merged after independent approval and CI. All twelve modules passed local builds and compiled axiom checks. The Lean declaration is TruthMines.RecoveringSets.recovering_bound. The lower-bound investigations are in the turn log.

## Unrestricted lower bound in progress

Argument and numerical computation (pending formalization). Use k=31040m prefix bits each followed by their complements and a balanced tail of length t=137920m. Select independently with probability 2^(50431m−k−t). Allow many words per prefix. Delete for each of the following bad tuples of distinct words.

- Equal prefix and tail Hamming distance at most δt where δ=0.2829. Weight each tuple by 0.3945 to the power of the distance.
- Equal unions sharing a word, and tail distance of the other two at least δt. Those two prefixes must agree. On the tail, weight by 1.303 to the power of their distance times (1/2.303) to the power of the weight of the common word.
- Equal unions of disjoint pairs. Six ordered possibilities per paired bit. On the tail weight by 0.71667 to the power of total weight.
- Use complements for intersections.

The sums of weights per tail bit before imposing balance are respectively 2(1+0.3945), 4, and 1+(2u+u²)² with u=0.71667. Dividing by the minimum weights gives thresholds for the binary rate 0.2521769, 0.2521600 and 0.2521659. These beat the 1/4 benchmark with no restrictions on the problem. The earlier barrier for one word per paired prefix does not apply to the two-stage deletion. Check competing constructions for simultaneous union and intersection recovery before submission.
