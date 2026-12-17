# Symmetric zero-error capacity with feedback on the binary multiplying channel

Status: parked

## Target

Determine if the symmetric point of Shannon's independent-input region, near 0.61695 bits per use in each direction, is achievable with fixed-length zero-error feedback. See [van Overveld (1991), pp. 97–98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) on whether Shannon's inner bound can be achieved with zero error.

## Central gap

[PR #579](https://github.com/tomato414941/truth-mines/pull/579) rules out the full region by an unequal point. For the symmetric question, [PR #575](https://github.com/tomato414941/truth-mines/pull/575) gives a universal 0.623 converse via path weights and history classes. [PR #593](https://github.com/tomato414941/truth-mines/pull/593) achieves 0.5972 by constant-weight silences and adaptive list refinement. [PR #600](https://github.com/tomato414941/truth-mines/pull/600) handles endpoint behavior only. [PR #605](https://github.com/tomato414941/truth-mines/pull/605) achieved 0.605380. [PR #697](https://github.com/tomato414941/truth-mines/pull/697) now proves log₂ α ≈ 0.6154999996 with α³−3α+1=0, α>1.

## Ruled out

- Computation: symmetric optimization of a common one-step rule at fixed power 1.05 on a grid including 0.01 and 0.98 gives a bound near 0.633. Limiting constraints come from pairs of nearly deterministic private classes with one or both highly active. This is diagnostic evidence, not a continuous impossibility certificate.
- Argument: restricting fixed zero sets as in cancellative pairs omits dependence on common output histories.

- Argument with numerical estimates: the marking-and-list cost analysis below, even iterated, cannot reach 0.61. This obstruction concerns the cost formula alone.

## Next

Argument and rational computation after #697: replacing the last tests by *any* exact nonadaptive exchange for all disjoint k-sets on i+2k points cannot reach even .61694 under the same worst-list price. For i≥.468m, L uses require .61694 L ≥ E(i,k)−.193i−O(log m), E the binary binomial entropy. Encoder fibers have bounded size by average intersection, every input has at least log₂ binom(i+k,k) ones, and the latter count of possible neighbors is at most φ^L by a two-sided path budget. See the accompanying log for constants and quantifiers. This leaves adaptive exchange, short residual lists, exploiting which pairs actually survive, or a different disclosure cost. Pairing positions and optimizing small local strategies numerically gave no gain at the critical density.

Investigate the constraints on jointly reachable private history classes. The one-step bound treats arbitrary correlations as free. Can temporal or structural constraints improve the bound enough to exclude the symmetric independent point? On the constructive side, seek a way to reuse positions in which both sides are silent. They survive every iteration of the current rule.

## Branch / PR

[PR #605](https://github.com/tomato414941/truth-mines/pull/605) on zero-error-payload-exchange, merged after approval. All 14 affected modules passed the local build and compiled axiom audit.

## Disjoint-set approach

The old free-correlation bound has a structural difficulty even when grouping steps. A product of adverse one-use distributions over pairs of active fractions is available to the adversary if the bound still allows arbitrary private-class correlations at the start of each block. This motivates returning to achievability.

After one use per coordinate, with each party silencing m of the N positions, let U be the publicly observed union. On U the complements of the two silence sets are disjoint P,Q of equal sizes. Put p=|P|/|U|. The previous protocol spends min(1,(1−p)h₂(p/(1−p))/r) uses per coordinate to exchange these sets, either by testing for gaps everywhere or by list coloring at rate r. Improving this choice around p between 1/3 and 0.39 may close the gap. A numerical two-stage test with fresh independent local labels and a single common query rule for each coordinate did not improve the direct gap query at p=1/3. Investigate larger local trees and variable transcript lengths with weighted residual list bounds.

## Two rounds with an extra payload

The new construction proves the lower bound log₂ α ≈ 0.605380, where α³ = α+2. The old lower bound had two mutually exclusive strategies, intersection or private labels. Here both are used in each hard branch.

Each party selects m silences among n positions and has an additional n bits of payload. The first output gives the union, with size 2m−i where i counts shared silences. Inside it the complements are disjoint j-subsets with j=m−i. Let k=max(⌊m/2⌋−i,0). Mark j−k of the j positions by zeros, leaving k unmarked. Choosing the unmarked subset encodes up to binom(j,k) extra labels. One AND on each union position reveals all marked locations. Each terminal knows their ownership since the two j-sets are disjoint. The remaining list has at most binom(i+k,k) times the ceiling of 2ⁿ/binom(j,k) candidates. Resolve by the list coding argument of #593.

The crucial ratio binom(i+k,k)/binom(j,k) is binom(m,i)/binom(m,i+k). Thus at price r in nats, writing x=exp r, the second-stage cost excluding the n-bit payload is at most m ln(x(x+1)/2)+O(ln m), including i above one half by AM–GM. Choosing m by averaging the binomial expansion of (1+2/(x(x+1)))ⁿ gives a strict upgrade for x³<x+2. The Lean theorem TruthMines.BMC.Payload.cubic_lower proves the full inequality, and zero_error_lower verifies the rounded bound 0.60538.

## Repeated marking cost

For this calculation all logs are base 2. Normalize m to one and put a=i/m, b=1−a. Charge r bits per use in each direction and h further whole marking rounds. After each round the marked positions are gone, while all a common silences remain. Let k be the remaining unmarked mass per user at the end. Write E(x,y)=(x+y)log(x+y)−x log x−y log y and S=∑_{d=1}^h 2^(−2rd). Minimizing over the distribution of times of first marking gives the cost

    r h a − (b−k)log S − E(k,b−k) + 2r h k + E(a,k).

Indeed, for each unit marked at time d one pays 2rd and credits entropy of the mark time. The Gibbs probabilities are proportional to 2^(−2rd). Final list resolution costs E(a,k). The derivative in k is log(S 2^(2rh)(a+k)/(b−k)).

At r=.61 take a=.45. Zero rounds cost .992774, one optimized round .938274. With h≥2 the derivative is positive, so k=0 is optimal. Two rounds cost .936590, and each additional round adds at least .61a−b log(1+2^(−4r))>.14. All costs exceed −log(2^r−1)=.926155, the threshold even after optimizing the starting silence weight. The overlap a=.45 is feasible for every opening weight at most 1/1.55, in particular near the optimal opening weight. These are exploratory scalar evaluations, with no universal upper bound on protocols claimed.


## Early disclosure

Lean: [PR #697](https://github.com/tomato414941/truth-mines/pull/697), merged after unanimous approval, all 23 selected modules passed builds and the compiled audit. In the first union choose j−k marked locations as above, but disclose the marks and short index by list coding *before* testing for the unmarked locations. Given one's own silence set the opposite marks lie in just m positions. After exchange only i+2k tests remain. Ignoring logarithmic overhead, the net cost in nats is

    log binom(m,i) − log binom(i+k,k) + (i+2k) R.

Put x=exp R, z=1/x², H=x+1−1/x and S(i,j)=∑_{k=0}^j binom(i+k,k) z^k. Pascal gives S(i,j)=S(i−1,j)+z S(i,j−1) in the interior. By induction binom(m,i)x^i ≤ H^m S(i,j) since x S(i−1,j)+S(i,j−1) ≤ H S(i,j). Choosing the largest available term handles all truncations and gives worst cost m log H with logarithmic overhead. The resulting 1+1/H ≤ x gives the new cubic for the operational capacity in TruthMines.BMC.Payload.Trim.early_disclosure_lower.

Computation: an extra predictor exponent on the private input histories in the one-step converse did not improve the optimized value near .62292 on sampled grids. Small decision trees with weighted worst list costs also did not reach .61695. For further progress, study a richer form of disclosure or a converse charging the cost of building the private correlations. The gap to the symmetric Shannon point is now about .00145 bits per user.

## Structural audit of post-#697 constructive and converse extensions

- **Argument (double-counting optimality of Stage-1 mark ratio):** Fix one terminal's silence set A (|A|=m) and overlap i = m - j. For any Stage-1 scheme mapping the opposite private j-set S = A \ B in binom(A, j) and payload to at least N_marks mark sets M subseteq S of size j - k, every (j-k)-subset of A lies in binom(m-(j-k), j-(j-k)) = binom(i+k, k) choices of S, so the receiver's candidate pool U(A) satisfies |U(A)| / N_marks >= binom(m, j) / binom(i+k, k) = binom(m, i) / binom(i+k, k), with equality in [PR #697](https://github.com/tomato414941/truth-mines/pull/697).
- **Argument and computation (hybrid early/tested/late marks, W-modulation, and asymmetric openings):**
  - Splitting U \ A (|U \ A| = j) into (j-k) early-disclosed marks, (k-s) tested marks (0 on W), and s active unmarked positions (1 on W, disclosed by a second ResolveLabels call inside the observed AND=1 set I union T_A of size i+s) yields net branch cost ln binom(m, i) - ln binom(i+k, k-s) + (i+2k) r; at the optimal interior ratio m_2/(i+m_2) = exp(-2r) (m_2 = k-s), the s-derivative at s=0+ is 2r + ln(1 - exp(-2r)) approx +0.298 > 0, so s = 0 (#697) is uniquely optimal.
  - Modulating W = I union K_A union K_B by silencing s positions of I union K_B satisfies the exact finite partition identity sum_u binom(i+k-s, i-u) sum_{s_B} binom(s, s_B) binom(k-s+u, u-s_B) binom(s_B+k, s-u+s_B) = binom(i+k, i) binom(i+k, s), whose continuum worst-case ambiguity strictly exceeds the ln binom(i+k, s) payload credit throughout a in [0.45, 0.50].
  - Time-sharing asymmetric opening silence weights (p_A, p_B) with branch-optimal (k_A, k_B) achieves its unique maximum at symmetric p_A = p_B = (1 + H)^(-1) approx 0.34730.
  - On W with k <= i (including the critical branch a approx 0.467, k approx 0.347), zero-error one-sided k-matching disclosure followed by opposite singleton attachment deterministically forms k (I, K_A, K_B) triples and i-k pure-I leftovers for every overlap t in [0, k], but the two sequential list bounds peak at distinct overlaps (t=36 vs t=22 at m=200, i=94, k=69), costing +0.010m to +0.031m more sum-nats than direct AND testing on W (which already earns approx 0.6735 bits/use from side information).
- **Computation (exact small-block Talk n zero-error optima and 3-step Petersen resolution):** Exact twin-reduced backtracking cross-checked with Z3 gives maximum zero-error product sizes |A||B| for Talk n: n=1 -> 2 (2x1), n=2 -> 4 (2x2), n=3 -> 9 (3x3; 4x3=12 and 5x2=10 impossible), n=4 -> 20 (5x4; 5x5=25 and 6x4=24 impossible), and at n=5, 7x7=49 is achievable while 8x7=56 and 9x8=72 are impossible. On the finite disjointness graph D(5, 2) (i=1, k=2, w=5, Petersen graph), an asymmetric 6-subset non-coordinate root query resolves all 30 ordered disjoint pairs in d = 3 steps (strictly beating the w - 1 = 4 coordinate-testing threshold), whereas fixed-order 2-coordinate adaptive trees on macroscopic W give zero minimax gain over r under adversarial homo-type pair concentration.
- **Argument and computation (rectangle-wise converse barrier at 0.62292):** Asymmetric Holder exponents (p, q) != (2, 2) strictly worsen the symmetric rate bound, and at d = 17/16 = 1.0625 the tight pairs split between the interior opening density (0.653, 0.653) and off-diagonal deterministic pairs (0.95, 0.00) vs (0.95, 0.95). Any code of rate R < 0.620 can embed a singleton message b_0 staying silent (y=0) for (1-R)n steps before activating (y=1) for the final R n steps, explaining why single-rectangle Overlap(h, k) inductions cannot push below approx 0.6229; further converse progress must bound the coupled {00, 10, 01}^{t_0} L-shaped union jointly rather than rectangle-by-rectangle.
