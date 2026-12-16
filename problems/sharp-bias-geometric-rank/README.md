# Sharp bias versus geometric rank

Status: open

[Chen–Zhao §7.3](https://arxiv.org/pdf/2607.21015#page=15) ask how analytic and geometric rank depend on order. The diagonal over the binary field already disproves order-independence in one direction. Aim for the sharp dependence in that direction.

## Order three

Lean. [PR 668](https://github.com/tomato414941/truth-mines/pull/668) proves for every trilinear tensor of geometric rank at least r over the field of q elements that bias ≤ ((2q−1)/q²)^r, equivalently AR ≥ log_q(q²/(2q−1)) r. Equality is attained by the diagonal for every q and r. This determines the optimal factor in [Cohen–Moshkovitz Proposition 4.1](https://arxiv.org/pdf/2102.04657#page=12). All 19 modules passed compiled verification and static checks.

Lean. For the contraction M(x) the proof bounds E binom(max(0,r−rank M(x)),k) ≤ binom(r,k)q^(−k) for every 0≤k≤r. A folded Koszul complex and elementary descent show that a bilinear system on k by b variables over an algebraically closed field with no nontrivial zero generates every polynomial of bidegree (1,k). For b=r−k+1 restrict the second space to a generic b-plane, and the first to a generic k-plane for elimination only. The geometric-rank condition makes this restriction nonsingular by transcendence degree. Count degree k functions on the kernels in the b-plane. The dimension in the fiber of x is at least binom(r−rank M(x),k), whereas elimination reduces the x-coordinate functions to n−k of them and Frobenius allows exponents below q. This avoids computing multiplicities of determinantal loci.

Computation. Exhaustive checks of the moments and the bias bound on all 397,442 tensors of format 2 by 2 by 2 over fields of orders 2, 3 and 5 passed. Rank two in this format requires an injective pencil with nonzero determinant polynomial, and any remaining nonzero tensor has geometric rank one.

## Next target

Argument to test. For order d seek bias ≤ (1−(1−1/q)^(d−1))^r with equality for the diagonal. Investigate simultaneous elimination along flags in the d−2 free blocks. The required kth moment bound on the remaining matrix would have a factor (1−(1−1/q)^(d−2))^k in place of q^(−k). A direct attempt to condition on the geometric rank of just one contracted block appears to encounter pencils with more exceptional values than their expected codimension.

Computation. One candidate inequality for iterating the pencil proof fails. Take a binary 6 by 3 pencil on five variables, with coefficient matrices given by rows
    000 000 000 000 000 000
    000 000 000 011 100 000
    100 000 000 000 000 100
    000 000 001 000 100 000
    010 000 001 000 000 100
The sum of matrix ranks over all 32 points is 68. For j from 1 to 5 restrict to 6−j generic variables and consider multiplication on polynomial vectors from degree j−1 to j. Computation over the field of 256 elements witnessed rank lower bounds 5,19,27,15,3 summing to 69. Thus the sum of ranks cannot always pay for these interpolation spaces. This leaves the conjectured sharp bias open.

Argument to test. Aim first at the order of growth in the exponent. Seek a uniform GR/AR bound of 2^O(d), improving exp(O(d log log d)) from [Moshkovitz–Zhu](https://arxiv.org/pdf/2411.03412) and the large-field estimate, and matching the binary diagonal on this scale. Use multiplicity interpolation of products on a small extension. Evaluate all slots at one common ground-field vector, allowing up to a 1/q fraction to vary recursively. Low-order vanishing on the grid then forces polynomial identity. Simultaneous zero probability can only increase under slotwise linear restrictions. For large fields use homogeneous Koszul descent and Frobenius counting as in the trilinear proof.

Lean. A single-exponential comparison now compiles. With s inputs the uniform bound is GR ≤ 2 (3s)^(4(1+floor(log₂ s))) 4^s AR. The proof includes the upper rate (for each k, the kth power of the displayed factor is ≤ 2^((2k+1)s) for s ≥ 2^(10+16k)) and the binary diagonal on 2^(s−1) coordinates with GR ≥ 2^(s−1), AR ≤ 1 even with rounding. The diagonal is elementary. The substantive target is the upper bound. Rechecking prior art on multiplication testers before submission.

Lean. Generic homogeneous section followed by folded Koszul descent, total-degree then residual-coordinate reduction gives point count ≤ q^(N−r) binom(sr,r). An extension to field size between (3s)^2 and (3s)^4 suffices if q is small. A nonzero degree m polynomial on a vector space over q elements has a nonzero Taylor coefficient of degree ≤ m/q at some grid point. Apply to a sum of products of m linear forms. Test each subset of ≤ m/q active slots recursively, freezing all other slots to the same grid point. This uses ≤ (extension field size)^(1+floor(log₂ s)) 4^s ground-field tests. Simultaneous zero probability can only increase on slotwise additive restrictions, by translating a nonempty fiber back into the corresponding zero fiber one slot at a time.

Prior art by argument. [Bshouty, Dense Testers, Corollary 40](https://arxiv.org/pdf/1412.5889#page=35) gives ground multilinear testers of size polynomial in s times 2^(1.659946s) times extension degree in the worst case q=2. Together with the tester–multiplication equivalence and rank transfer this already implies a stronger bound than the first 4^s calculation. Do not submit that estimate. Pursue a strictly smaller exponential rate or an independent stronger result.

Computation and argument to formalize. Use a cubic extension of the binary field. For five slots label the trace forms by (z,t) in the twofold product of the order-seven multiplicative group. Apply Tr(zx), Tr(zx), Tr(ty), Tr(ty), Tr(z³t²w) to the five different arguments with these multipliers. Project the product of traces to the character given by the product of the multipliers. The Frobenius exponent differences are 0,1,3. Their pair sums omit 5 mod 7. A nonzero last difference forces the first or the second pair sum to be 5, so only the unshifted product survives. Checked all 243 possibilities. Cost 49 per five slots from F₂ to F₈. Then use 9 per eight from F₈ to F₆₄ and a refined multiplicity estimate over fields of size ≥64. This should beat the prior exponent 1.659946.

Lean. Completed the improved transfer, using the checked 49-term character identity and then the quadratic rules of costs 9 per 8 slots and 65 per 64 slots. Above field size 4096 the Taylor recursion admits the subset weight 1/4096, giving cost ≤ (3s)^(4(1+floor(log₂ s))) (401/400)^s including the choice of extension. For every other nonbinary field use weight 1 directly for base 3. Thus GR ≤ 57330 (3s)^(4(1+floor(log₂ s))) (307/100)^s AR uniformly. The prefactor is formally subexponential, and a two-sided statement with a ceiling on AR includes the binary lower bound.

Computation. Verified the product reconstruction separately on all 32,768 input tuples of five elements of the binary cubic field represented modulo X³+X+1. The previous tester construction has limiting binary base 3.16004657. Replacing the first stages by the character rule and using the old construction starting at q=8 gives 3.06569314 by argument. The self-contained uniform Lean bound rounds to 3.07 using two explicit quadratic steps followed by weighted interpolation.

Lean. [PR 675](https://github.com/tomato414941/truth-mines/pull/675) is Ready after the scoped build, all 45 compiled module checks and the static gate. The precise optimal exponent is still open.

Next. Investigate the other direction of Chen–Zhao §7.3. [Baily and Lampert, Theorem 2.5(2)](https://arxiv.org/pdf/2410.00248v3#page=4) give AR ≤ (d−1) GR over finite fields. Seek families with AR/GR unbounded or a field-uniform improvement. Consider multilinear nonsingular maps whose extension zero set has components not seen on the ground field.

Argument to check. Use s = 2k slots and L = kn vertices per slot, with weights n, n−1, …, 1, 0, …, 0. Take tuples of total weight ≥ L as edges. Removing fewer than L vertices still leaves an edge by taking a maximum remaining weight per slot. Each vertex stands for a variable in the degree L extension. For every edge impose vanishing of the product of those variables with separately chosen Frobenius twists. Over the ground field this costs ≥ L²−2kL units of AR by the cover condition and a union bound. Over the splitting field the variables split into L conjugate coordinates. Twist each edge cyclically to cover all L outputs by the first w coordinates at each vertex of weight w. These coordinates cost only L(n+1) units of GR. This would force asymptotic ratio ≥ (d−1)/2 even over fixed fields. Also check for oscillation of analytic rank on extensions of relatively prime versus divisible degrees, in light of [Chen–Ye, Theorem 4.3](https://arxiv.org/pdf/2409.04034#page=14).
