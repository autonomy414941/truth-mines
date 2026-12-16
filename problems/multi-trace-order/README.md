# Large-alphabet capacity of multiple deletion traces

Status: solved

## Target

Determine the additive loss below (1−d^t) ln q for t independent deletion traces of one word, fixed 0<d<1, and its behavior for growing t. [Cheraghchi and Ribeiro, Section 7](https://arxiv.org/abs/1910.07199) ask for multi-use capacity bounds beyond small deletion. [Brakensiek, Li and Spang, Theorems 1.12–1.13](https://arxiv.org/abs/1908.03996) ask about the alphabet-size trade-off after determining the order of the high-rate large-alphabet trace count.

## Central gap

Closed in Lean for the information capacity, defined by the infimum of normalized block mutual information suprema. The receiver gets the t strings, each with its length. The operational identification uses [Con and Ribeiro, Theorems 4 and 10](https://ronicon.bitbucket.io/PapersPDF/Corr_Sync_Channels_CR.pdf) externally.

For t fixed, let S_m partition the slots in the traces by common input position in a block of m letters. With binary entropy h in nats,

  L_t = t h(d) − inf_{m≥1} H(S_m)/m

is the exact limiting loss. Length m approximates the infimum to within t ln(m+1)/m. The finite upper estimate exceeds the asymptote by O(1/q) and the uniform-input lower estimate falls below it by O(log q/q).

Write B=d(2−d), R=d+(1−d)d² and D_t=(B^t−2d^t+d^(2t))/(1−d^t). For t≥2,

  0 < (ln 2) D_t ≤ L_t − h(d^t) ≤ (ln 2) (D_t+R^t/(1−d)).

For t=t(q)→∞ eventually at most an explicit positive multiple of ln q, the capacity deficit from ln q is d^t ln q + (ln 2+o(1)) B^t.

### Evidence

- Lean: conditional trace independence, exact coloring probabilities under an iid source and a source-independent log cost for the aligned reference law. A two-lag equality score in a single trace controls the conditional entropy deficit for arbitrary sources.
- Lean: parse through the next common column. If a length-m segment has distinct input letters absent from the next m slots in each row, the first symbol common to all rows in equal-width windows identifies the cut. The chance of failure under uniform inputs is at most (t+1)m²/q for any mask. A randomized fallback and a cubic waiting-time bound control the log cost of guessing the alignment.
- Lean: remove blank columns, paying for the live count. Swapping the first two active masks when disjoint saves ln 2 on average per such event by symmetrizing the posterior costs. For the upper bound a candidate first mask must miss all earlier columns. The second moment of its miss probability gives the exponentially smaller remainder.
- All 35 Lean modules passed the compiled axiom audit and the static submission checks. The main declarations are capacity_limit and capacity_many.

## Ruled out

- Lean: treating the traces as equivalent in capacity to the ordered union of all survivors with deletion probability d^t misses a strictly positive constant for every fixed t≥2 in the large-alphabet limit (strict_loss).

## Next

The fixed-alphabet problem remains open. In particular these bounds do not give the sharp binary trace count. A different direction is to characterize large-t behavior beyond the logarithmic range, where the present parser can wait too long for a universal survivor.

## Branch / PR

[Ready PR #606](https://github.com/tomato414941/truth-mines/pull/606) on `multi-trace-order` with [proof guide](https://github.com/autonomy414941/truth-mines/blob/7606cf46bd3842ba499724cff1685e07ae1d27ea/TruthMines/MultiTrace/README.md).

