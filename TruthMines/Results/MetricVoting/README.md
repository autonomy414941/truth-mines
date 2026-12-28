# Pairwise counts and ordered prefixes cannot attain optimal metric distortion

[Charikar and Ramakrishnan, §7](https://arxiv.org/pdf/2111.03694) ask whether a randomized rule can attain optimal metric distortion from the pairwise comparison matrix and plurality vector. They give a general lower bound approaching 2.11264 and point out that the then-known results for either source of information alone left this combination open.

[Separation.lean](Separation.lean) proves `prefix_pairwise_lower_bound`. For every positive k and n there is one observation on ten voters and 5k+n candidates such that every lottery has worst-case distortion at least

$$2+\frac{n}{8n+15}.$$

The observation gives the full pairwise counts and even the ordered top k of **each named voter**. It determines the plurality vector. Each lottery faces a completion of the observation that works for every strictly smaller target ratio. All voters and candidates occupy distinct points in a common metric space and all rankings are strict.

The bound exceeds 2.1248 for n ≥ 1171 and tends to 17/8. Taking k = n² makes the revealed fraction of each ballot tend to one fifth. By [Cai et al., Theorem 1, version 2](https://arxiv.org/pdf/2609.08259v2), full rankings suffice for 2.1248. This comparison with the literature separates the two information models. In particular no implementation of the proposed mechanism in Conjecture 3 that uses only the stated statistics can attain the conjectured guarantee. The precise full-ranking optimum for unrestricted candidate counts remains open. For **four candidates**, the [sharp full-ranking theorem](Four/README.md) gives an exact characterization and the enclosure (2.0495737, 2.049574].

For **unrestricted metrics** at every candidate count, the
[group-score theorem](../../../certificates/randomized-metric-distortion/README.md)
gives an upper bound of **2.12437422673**. The
[Lean reduction](GroupScores/Main.lean) and independent certificate
cover weakly consistent pseudometrics. The guarantee lies below the
interval for the optimal worst case over all stable lotteries with a
fixed continuous activation reported in [Cai et al., §6](https://arxiv.org/pdf/2609.08259v2#page=22).

For **generalized (0,1,2,3) metrics** at every candidate count at least four, the [sharp two-level theorem](TwoLevel/README.md) shows that the lower-bound election family in their equation (3) is extremal. The optimal uniform factor lies in (2.11263537, 2.11263538].

With **at most three distinct rankings** and unrestricted metrics,
the [three-ranking theorem](ThreeTypes/README.md) gives exactly the
same uniform threshold. Two rankings always admit factor 2. Exactly
three can force every factor strictly below the threshold to fail,
even in genuine metrics with equidistant candidates.

## A single observation

Make five blocks of k candidates with fixed internal orders and a tail T of n candidates. Each block has two voters who always start with that block. Hide a cyclically consecutive pair of blocks. In the following template call them A and B and call the other blocks C, D and E in cyclic order. Each row represents the two named voters for its first block. The tail runs forwards in the first column and backwards in the second.

| First block | First voter | Second voter |
|---|---|---|
| A | A B T C D E | A B T E D C |
| B | B A T C D E | B A T E D C |
| C | C D T A B E | C E T D B A |
| D | D E T A B C | D C T E B A |
| E | E C T A B D | E D T C B A |

[Ballots.lean](Ballots.lean) checks all five rotations. Every two different blocks tie, each tail candidate beats each block candidate 6–4, and distinct tail candidates tie. The voter labels stay with their respective first blocks as the hidden pair changes.

## Weighting the possible metrics

[Costs.lean](Costs.lean) uses two types of scenarios. First, for each hidden pair put its candidates and the four voters leading with them together. In the second type, fix one completion and favor one tail candidate at a time. Before perturbation the social costs, summed over voters, are

| Scenario | Benchmark | Other blocks | Other tail candidates |
|---|---:|---:|---:|
| Hidden pair | 6 | 16 | 14 |
| Single tail candidate | 10 | 22 | 20 |

Give each pair scenario weight n+5 and each tail scenario weight 5. Every block candidate is in two hidden pairs, so its weighted cost is

$$(n+5)(2\cdot6+3\cdot16)+5n\cdot22=170n+300.$$

A tail candidate has weighted cost

$$(n+5)5\cdot14+5(10+20(n-1))=170n+300.$$

Thus every lottery has the same weighted cost. The weighted benchmark total is 80n+150. At least one scenario attains their ratio, which is the claimed bound. No assumption about how the rule treats ties or candidate names enters this averaging argument.

[Geometry.lean](Geometry.lean) gives the distances on the entire disjoint union. It adds a small metric whose off-diagonal distances lie between m+1 and 2m+1 before scaling, where m is the candidate count. The voter–candidate increment encodes the rank. Every strict gap survives for some positive scale, and comparison with the true minimum only strengthens it.
