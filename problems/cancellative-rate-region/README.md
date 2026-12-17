# Asymmetric nonadaptive zero-error region of the binary multiplying channel

Status: parked

## Target

Determine the nonadaptive zero-error region for Blackwell's binary multiplying channel, equivalently the possible pairs of exponential sizes of two cancellative families. For background see [Tolhuizen (2000)](https://doi.org/10.1109/18.841182), [Gu and Shayevitz (2021), Theorems 2 and 4](https://www.mdpi.com/1099-4300/23/11/1518), [Fang and Huang (2026)](https://arxiv.org/abs/2609.01483).

## Central gap

The product bound |𝒜| |ℬ| ≤ 2.25ⁿ settles the symmetric rate. The known inner bound uses weight p and q families cut by qn and pn independent parity checks, respectively, and time sharing. This leaves an asymmetric tradeoff open. The linear order as one rate tends to one is now settled, with the coefficient still between the inner bound and 101/42. At maximum sum the rate pair is unique and the loss under small required imbalance is quadratic up to constants.

## Ruled out

- Argument: closing the sum-rate bound alone does not determine the asymmetric region. At the endpoint with |ℬ| = 2ⁿ every coordinate must be visible to family ℬ, forcing |𝒜| = 1.

- Lean: a logarithmically divergent ratio of the first rate to the deficit of the second is impossible without feedback. The linear estimate holds even before taking the closure.

- Lean: a segment of unequal rates with maximal sum is impossible. The optimal loss for small prescribed imbalance d in nats is between d²/8 and 3d²/4, with the upper estimate on loss attained at every sufficiently large length.

## Next

The sharp endpoint coefficient, exact curvature at maximum sum and full region remain open. Consider a joint induction that uses the second decoding condition throughout. The one-sided generating polynomial upper bound also appears to have a matching asymptotic construction using random linear codes and their information sets.

## Branch / PR

`cancellative-rate-region`, [PR #595](https://github.com/tomato414941/truth-mines/pull/595) merged. All six scoped modules passed local build and compiled audit, static gate passed.

## Weighted induction

Varying the odds of a single mask leaves a singular entropy derivative at the one-way endpoint. A different approach gives a finite linear slope directly. Let X and Y be the generating polynomials of the two families. Assume only that for each fixed b in the second family, a ∖ b determines a. Split at a coordinate into slices of weights u,v and w,z, deleting that coordinate. The two slices on the first side each cancel against the zero slice on the second. When the second one-slice is nonempty it cancels against the entire first family with this coordinate deleted, with no duplicates. Thus, for t≥1, M=max(u,v), S=u+v, induction gives Mᵗw ≤ K and Sᵗz ≤ K. By convex interpolation of the two ratios (u+xv)/M and (u+xv)/S at S/M=1,2 we get

    X(x)^t Y(y) ≤ max(1+y, (1+x)^t(1+y/2^t))^n

for 0≤x≤1 and y≥0, even with separate coordinate weights. Use t=7/4, x=449/1600, y=1 for factor 2. Now impose cancellation in the other direction, giving 2^|a| |ℬ| ≤ 2ⁿ for every a. As x^6 ≥ 2^(-11), this implies 42 log₂ |𝒜| ≤ 101 (n−log₂ |ℬ|). Checked in Lean as `TruthMines.Cancellative.Decodes.weighted`, `corner_bound_nat` and `no_feedback_corner`.

## Fixed weight and weighted partition functions

Another major part of the rate question is the maximal product when both parties have exactly k silences among n positions. [Janzer (2018), Figure 1 and Uniform constructions](https://arxiv.org/abs/1708.02833) compares the known lower bound from Tolhuizen with upper bounds for arbitrary pairs. For symmetric families the correct exponential rate is already known by Frankl–Füredi. The entire density curve for different families is now established.

New strategy. For each coordinate use a common weight w for presence on either side, and weights x,y for absence on the two sides. Normalize w+x+y=2, all weights nonnegative, w≤1. Claim the product of the two partition functions is at most 1. At all w=1 this follows by assigning probability x of absence in the first projected word and y in the reverse projection. For each fixed opposite set the projected words have total probability at most one by injectivity. The two probabilities multiply to the product of the individual message weights because x+y=1. Use Cauchy–Schwarz.

For a coordinate with w<1, write the product as (wA+xB)(wC+yD). By induction BD≤1 and (A+tB)(C+(1−t)D)≤1 for every t in [0,1]. These are the boundary values and imply the same for all allowed w,x,y by interpolating along a line keeping one factor constant. This gives a fully elementary proof. Taking common inclusion activity z between 0 and 2 yields the sharp upper bound (1+z/2)^(2n), and optimizing for k-uniform families matches Tolhuizen to subexponential factors.

[PR #608](https://github.com/tomato414941/truth-mines/pull/608) on uniform-cancellative-pairs, merged after approval with all 13 affected modules verified. In Lean, TruthMines.Cancellative.Density.uniform_rate proves (ln cₖ(n))/n tends to 2(h(p)−p ln 2) for k/n tending to p and eventually 2k≤n. Here cₖ(n) is the maximum product for two k-uniform families. The finite error at the actual density is at most 2 ln(4(n+1)). The proof includes a count of the matching parity-check construction.

## Asymmetry near the maximum product

[PR #611](https://github.com/tomato414941/truth-mines/pull/611) on cancellative-rate-stability is Ready. All 13 affected modules passed local build and compiled audit, static gate passed. In Lean, TruthMines.Cancellative.Stability.quadratic_imbalance treats both directions. The precise constants here are for 0<d≤1/25 in natural units.

Use the noisy union at odds 2. At a coordinate absent from the random mask let a,b be the conditional probabilities that the coordinate is absent from the respective sets. Define φ(t)=(1+t)ln(1+t)−t ln t and g(t)=φ(2t)−h(t)−2t ln 2. In addition to a common mask term, the first direction contributes U(a,b)=b h(a)−a φ(2b)+2ab ln 2. Then U(a,b)+U(b,a)=−b g(a)−a g(b). Differentiating g(t)/t gives g(t)≥3t(1−2t)²/8. Another estimate gives U(a,b)≤b g(a)+2ab ln 2 (|1−2a|+|1−2b|).

For 0≤s≤1/25, completing squares and taking the quadratic upper tangent to mask entropy at 1/3 now gives (1+s)x+(1−s)y≤ln(9/4)+2s² for the two rates x,y. For x−y≥d take s=d/4. The other direction uses the unequal parity-check construction with p=1/3+3d/8 and q=1/3−3d/8. The first rate alone beats ln(3/2)+d/2, so the sharp product bound forces imbalance at least d.

Computation: a search over affine inner codes of at most five bits, followed by random parity checks charged for the shortfall in projection rank, gave no gain at the sampled weights over time division and the Tolhuizen curve. Numerical support maximization via one-step weighted projections matches the unoptimized-in-time noisy-union approach at the tested weights, with a gap of order s² above Tolhuizen.

## Full affine-coset obstruction (argument; small exact checks; not Lean)

For masks B given by a full affine coset Hb=beta with H of rank d, put c=H1+beta and let rho(c) be its coset leader weight. If Hu=c then 1+u belongs to B and A must inject into the coordinates of supp(u), giving |A|<=2^rho(c)<=2^d. Thus |A||B|<=2^n, attained by time division, for any full affine side. If B is covered by K affine cosets each lying in B, summing the bound gives |A||B|<=K*2^n. In particular approaching the known maximal sum needs at least (9/8)^{n-o(n)} full affine pieces on either side. This does not contradict Tolhuizen's use of fixed-weight subsets of cosets: full cosets are essential.

In the boundary case rho(c)=d, select any column basis. In this basis c is all ones, since otherwise its basis representation is shorter; and every nonzero column is a basis unit, since otherwise substituting it for its support makes a shorter representation. Thus B is a product of parity constraints on disjoint blocks, with the all-one pattern excluded in every constrained block. A's words may choose at most one position per constrained block and none of the unconstrained positions (by injectivity of the B projection). Two words of A are distinguished against every B mask iff their difference includes an entire constrained block. This can happen only on a singleton block (selection versus no selection) or on a size-two block (opposite singleton choices). If there are j blocks of those two sizes, the exact maximum for |A| is 2^j: for the upper bound map the empty choice on size-two blocks to one of the two singleton labels, and for attainment take all choices on the j blocks leaving the others empty. Exhaustively checked by subspace and coset enumeration followed by independent maximum-clique search at n=1..5: 277 cosets satisfying rho(c)=d, including 71 with j<d.

The obstruction is to using full affine information-set codes to improve the asymmetric endpoint, not to arbitrary cancellative pairs. Next step would need a structural substitute for the all-one information projection after fixed-weight truncation, or a joint weighted induction exploiting the second decoder. No new general rate bound or PR.
