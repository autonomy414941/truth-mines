# Early disclosure on Blackwell's binary multiplying channel

Let α be the unique root greater than one of α³ − 3α + 1 = 0.
The symmetric fixed-length zero-error capacity with feedback is
at least **log₂ α ≈ 0.6154999996 bits per use in each direction**.
[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves this as
`TruthMines.Results.BlackwellTrim.early_disclosure_lower` using
3x ≤ x³ + 1 for x equal to two raised to the capacity.
The cubic is increasing on [1,∞). The theorem `zero_error_lower`
checks a rounded-down bound of 0.6154999.

[Van Overveld (1991), pp. 97–98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106)
asked whether Shannon's independent-input region can be attained
with zero error. An [asymmetric counterexample](../BlackwellShannon/README.md)
leaves the symmetric point near 0.61695 open. Early disclosure
closes about 87% of the distance from the
[previous lower bound](../BlackwellPayload/README.md) of 0.605380
to that point. The [upper bound](../BlackwellPerfect/README.md) is 0.623.
All three bounds concern perfect decoding for every pair of independent
private messages at one common deadline. Each input bit depends only
on the sender's message and earlier AND outputs.

## Why exchange labels first?

As in the previous protocol, each message consists of a set of m silences
among n positions and a further n bits. Send zeros on the silences and
ones elsewhere. This publicly reveals the union U of size m+j. The sets
of silences overlap in i = m−j positions. Inside U each party knows
its own j unsilenced positions. The two j-sets are disjoint.

Choose k from j and m. Each party marks j−k of its j positions.
The choice carries data by the existing [slot injection](../BlackwellPayload/Slots.lean)
from the n additional bits to a k-subset of the j-set and an index
in a set of size d = ⌊2ⁿ/binom(j,k)⌋+1. The k-subset is left unmarked.

* First exchange the two labels, each consisting of the marks and
  the index. The receiver knows that all opposite marks belong to
  its own m silences. It has at most D = binom(m,j−k) d candidates.
  [Labels.lean](Labels.lean) applies a single coloring to the **labels**.
  The list within the received color depends on the receiver's **whole
  message**. This distinction allows marks to be disclosed before
  unmarked positions have been resolved. Both parties use a previously
  available exact code on colors, then exchange requests for separating
  coordinates and the answers.
* Now both parties can skip **both sets of marks**. On the remaining
  i+2k positions, each sends one on its silences and zero elsewhere.
  The AND reveals the intersection. Each party recovers the opposite
  silence set using the known union and its own set. This determines
  the opposite j-set, hence the unmarked k-subset. Together with the
  index this decodes the remaining data.
  [Finish.lean](Finish.lean) and [Protocol.lean](Protocol.lean) verify
  the two local computations and combine them into a single feedback tree.

The earlier protocol spent m+j tests on all of U before using a list
code to finish. Changing the order changes the list size and makes
the number of tests depend on k.

## A uniform estimate including truncated rows

Write R for the supremum of finite perfect rates in nats, x = exp R,
z = x⁻² and H = x + 1 − 1/x. After subtracting the n-bit payload and
ignoring rounding and color overhead, the branch cost in nats is

    ln binom(m,j−k) − ln binom(j,k) + (i+2k) R
      = ln binom(m,i) − ln binom(i+k,k) + (i+2k) R.

Define S(i,j) = ∑_{k=0}^j binom(i+k,k) zᵏ.
[Pascal.lean](Pascal.lean) proves

    binom(m,i) xⁱ ≤ Hᵐ S(i,j),    m = i+j.

The boundary cases follow from S ≥ 1 and H ≥ x ≥ 1.
For positive i and j, Pascal's identity gives
S(i,j) = S(i−1,j) + z S(i,j−1). Applying induction on the left
reduces the estimate to

    x S(i−1,j) + S(i,j−1)
      = x S(i,j) + (1−xz) S(i,j−1) ≤ H S(i,j).

The largest available term of S is at least S/(m+1), so its k
costs at most m ln H + ln(m+1), uniformly over all overlaps.

## Fixed deadline and capacity

For n = Kt, take any old finite rate r close to R and t sufficiently
large given K and the old code. [Budget.lean](Budget.lean) pads each
branch to a common continuation length u satisfying

    r u ≤ n ln 2 + m ln H + 13t ln 2.

This includes integer rounding, the color alphabet, requests and
answers. Choosing m by the largest term of (1+1/H)ⁿ and applying the
[finite-rate supremum argument](../BlackwellPayload/Upgrade.lean)
gives 1+1/H ≤ x as K grows and r tends to R. This is equivalent to
x³−3x+1 ≥ 0. Repetition transfers the inequality to the operational
capacity. The existence proof of the coloring gives no efficient
encoder or practical block length.
