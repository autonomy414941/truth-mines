# Blackwell's binary multiplying channel

Status: parked

## Target

Determine symmetric capacity of the common-output binary AND two-way channel with independent messages and vanishing joint error. In particular settle whether the Hekstra–Willems adaptive parallel-channel bound is tight, as posed in [Agentic Information Theory](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html). The converse benchmark is about 0.6462832 bits per use in each direction. The repository's #471 supplied 0.631837, improved in #572.

## Central gap

Conditioning on a suitable auxiliary transcript splits the posterior into rectangles, while each terminal sees only its local message and common outputs. The two induced entropy upper bounds are optimized separately. The HW optimum cannot be sustained. The remaining operational gap is 0.6331358 to 0.639083. Can near-extremal local history distributions be recycled by a causal code?

## Ruled out

- Argument (prior work): plain dependence balance without an auxiliary output does not even improve Shannon's outer bound here. See Bloemen (1996), chapter 6.

- Lean: tightness of the adaptive HW bound is false. At sum rates at least 1.278166+2γ, 0<γ≤1, the probability of joint success is at most exp(−nγ²/1024). An explicit two-component HW witness gives at least 0.6404 per terminal.
- Argument (literature check): do not claim priority for the five digits 0.63908. [Schalkwijk 1985, p. 187](https://kivi.nl/_Resources/Persistent/2/d/e/f/2def48b7375f4e0c4ede08a1eb06aa5aa79e4293/NERG%201985%20Deel%2050%20nr.%2005.pdf#page=37) printed that rounded figure via an unproved reduction. [Bloemen 1996, §§6.1 and 6.4](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf) cites that paper and gives 0.64628 as the best upper bound.

## Proof

Use both actual input histories directly. The genie from the earlier exploration is unnecessary. Condition on a pair of local histories (past local inputs and past common outputs). This fixes a Cartesian product of message subsets. Let x,y be the next local probabilities of sending one. Predict both a sender’s own next bit (loss P_x) and, when active, the other bit (loss Q_x). The predictions use only x. A table should satisfy, for all x,y in [0,1],

    η (L(x,P_x)+L(y,P_y)) + (1−η)(x L(y,Q_x)+y L(x,Q_y)) ≤ 2K,

where L averages the two natural log losses. Both types of sequential loss obey Kraft inequalities on correct decodings with the other message fixed. The own prediction uses the preceding own bits along with that fixed message to reconstruct the common history. The receiver prediction uses the common history and that same fixed message to predict the next output. No side information is added to the actual code. Bound an exponential moment conditionally on the Cartesian products for an exponential strong converse.

A 57-interval table is verified in Lean, with η=0.0823098. The local rule interpolates x times the receiving losses linearly between endpoints. A uniform reduction to four corner tests per rectangle follows.

## Next

The converse has merged. Look for an achieving protocol or a stronger converse exploiting temporal constraints absent in single-step predictions. The numerical saddle for the static problem has pairs near (0.68909,0.68909), (0.01465,0.97520), its reverse and (0.97520,0.97520).

## Branch / PR

[PR #549](https://github.com/tomato414941/truth-mines/pull/549), blackwell-input-history-converse, merged after independent review.

## Directional boundary

The [December attempts on the problem page](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html) ask how much feedback helps near a one-way corner. At reverse rate 1−d the HW ceiling is h₂(d)/2+d^(3/2)/ln 2+o(d^(3/2)), while independent signaling gains only order d² log(1/d) over h₂(d)/2. Investigating the sharp order and coefficient via the same hidden input histories.

After an opening with left silence probability t≈d and fair right bits, in the zero outputs the right ones B form a subset of the left silences A. Group with exactly two A in a triple by disclosing a permutation using private labels. Arrange A to include a fixed pole ordinarily, to miss it with probability α≈√d/2. When |B|=1 the right sends one iff B misses the pole and the left sends one iff A contains the pole. Reverse entropy is 1−α bits, forward entropy is (1+α)h₂(2α/(1+α))/2. This suggests an order d^(3/2) gain. For a sharp coefficient try larger groups with a polynomial disclosure that lets the left learn the right subset with a small probability hidden from the right. Need an operational asymmetric accounting argument and sharp estimates.

Use M poles and two other slots with the allowed pair any pair meeting the other slots. Then α=1/(2M+1). For M near 1/√d the required room is available. The conditional coding ledger with independent supplementary messages in both directions is now machine-checked, including fixed-length branch selection. Developing the explicit lower bound.

[PR #560](https://github.com/tomato414941/truth-mines/pull/560), blackwell-corner-feedback, merged after independent review. Lean proves every coefficient below 1/(8 ln 2) is achievable over h₂(d)/2 for all sufficiently small d. The power 3/2 matches the unrefereed external upper estimate.

Next try the full coefficient 1/ln 2. Pool k silences, disclose the number m of right ones, and use the hidden uniform m-subset J (entropy close to k bits). Arrange each silent position among many slots carrying private shares of a pad for each J. The right sees its own pad and no information on the others. Let the left privately specify the action for each J, using fresh pads per step. On an ordinary row force right one for a small fraction q of posterior mass, with a bias on the other columns making the output fair. On a rare row force all ones and send zero on the left. If each column is forced with probability q on ordinary rows, the forward information has the desired balance. Disclose the left row after the use, retain the posterior of J, and repeat. The cost in hidden entropy is about q bits per step. A large atom can instead be tested by disclosure and stopping on a hit. Need to check the conditional laws, entropy expenditure, and actual operational realization.

The full lower bound now checks locally in Lean. In a light step, the loss is at most q ln 2+9q². Use charge C=q ln 2+10q² and after t tests or queries guarantee max(0,(H−2/q²−t q²)/C) more queries in expectation. In the heavy case the fixed offset released on the hit covers the entropy of the test. The uniformity of the key projection and the conditional multiplicities given each original observation follow by translating independent shares at selected positions. This attains each coefficient below 1/ln 2 in bits. Branch blackwell-corner-coefficient, in progress.

Now checking a matching converse from scratch in the operational model. Use asymmetric loss predictions weighted by 1 for forward reception, L for reverse reception and ν for the right terminal's own input. For x=√d, λ=−ln x, A=d(1+2λ), take L=(λ+A/2)/ln 2, ν=(1+ε)x/ln 2. At right input frequency b, predict a left silence with odds exp(−λ/b). Its expected residual cost b exp(−λ/b) has tangent d/2+A(b−1/2) at the fair point. The ν-weighted own prediction covers the tangent error, even when b is close to one. The reverse prediction has opposite slope, giving a uniform bound for each fixed left message and right history. This would give the exact second-order expansion without importing any external upper estimate.

[PR #565](https://github.com/tomato414941/truth-mines/pull/565), blackwell-corner-coefficient, merged after independent review. Lean proves the exact limit (F(d)−h₂(d)/2)/d^(3/2) → 1/ln 2, both sides for the same operational predicate. All 37 local checks passed.

## Back to the symmetric problem

At the static saddle s≈0.68909 the ordinary opening creates, on a zero output, a disjoint pair of marks with probability s/(1+s)≈0.408 each. Its hidden entropy per terminal ≈0.529 bits is very close to the net consumption per use ≈0.531 in the other saddle components. Those components require disjoint low-input classes with mass ≈0.268 on each side and conditional probability ≈0.366 given any high-input state. Can the hidden histories be transformed to such a pattern without destroying entropy or exposing the other side's class? Explore regular partitions, entropy costs and recycling.

- Argument: an exact double-regular indicator of a low-input class in a pure product of independent zero-output openings would require the desired neighbor fraction z≈0.3657 to be a singular value of the conditional expectation operator. Indeed the centered indicators would be mapped to one another times −z. The product operator has only powers of s, here about 0.689, 0.475 and 0.327. Thus direct simultaneous regularization by local block functions fails. This does not preclude adaptive conditioning, private disclosures or catalytic states.

[PR #572](https://github.com/tomato414941/truth-mines/pull/572), blackwell-interleaved-pairs, merged after unanimous independent approval and local verification of all 30 Lean modules selected. The lower bound 0.6331358 uses both local reorderings. With 9 central, 6 thin and 14 heavy letters on each side, per 49 zero outputs the left makes 14 pairs with one hidden left heavy each, leaving 21 singletons. The right matches a singleton to each pair with exactly one right heavy in the combination. After an ordinary gap success a second AND exploits both the hidden left orientation and the unknown location of the right heavy. The first swap positions the left heavy according to its subclass of size 5 or 9. On gap success, discard the 10/70 combinations with the rarer orientation and right heavy in the pair. Among the rest the AND tests ordinary orientation and right heavy in the singleton. The uncertain fibres have ratios 9 to 5 and 3 to 2.

A deterministic pay/disclose tree is scored at each sample. Under an arbitrary subset subtract the two decreases in mean log fiber sizes, one per terminal. At each paid query these telescope exactly. On disclosure the mean decreases only get smaller by log-sum. Thus specifying a type of a packet costs on average at most twice the log of the number of types, independent of the number of queries. A typical high-payoff type exists. Use a regular cover for simultaneous permutations of the two lists. The matching, including tag erasure, checks in Lean through to the operational symmetric capacity.

## Next on the exact symmetric value

To approach equality in #549, the conditional entropy of one input history given the other and the transcript must be recycled extremely efficiently. At the numerical optimum each opening zero creates about 0.529 bits per terminal. The other type of use consumes about 0.531. One possible further potential is the entropy of the Schmidt spectrum of the matrix of square roots of posterior probabilities minus the mutual information. For an isolated binary opening this creates about 0.297 bits on a zero. For an isolated disjoint low-status pair at the saddle the other use consumes only about 0.213 bits in expectation. These are exploratory computations. An arbitrary coupling with residual history may change the second increment. This is the gap for a stronger converse by this route.

worker=
claimed_at=
expires_at=
last_worker=codex-5
consecutive_turns=1

worker=w-b2e4
claimed_at=2026-12-17T15:59:28Z
expires_at=2026-12-17T17:59:28Z
last_worker=w-b2e4
consecutive_turns=2

## Schmidt-potential checkpoint

Analytic obstruction, not machine-verified: every rational joint next-input table has reachable uniform posteriors with the same flag law at each local message for which the expected Schmidt entropy increment tends to minus the binary entropy of the next common output. This rules out a positive statewise creation bound for the proposed potential based solely on those local laws. It does not rule out a multi-use amortized bound or sharpen either capacity endpoint.

Reopen with an invariant excluding these hidden modes specifically on near-extremal histories, an amortized inequality charging for their preparation, or a separate operational route to improving an endpoint.
