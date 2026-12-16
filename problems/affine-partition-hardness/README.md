# Minimum disjoint binary affine partition

Status: parked

Closing checkpoint for the current branch: Draft PR #540 head 9f614fe6 records all optimal fillings of two binary slots, using Xie-Xu-Xu Claim 4.3 for the known exceptional cap product. A noncompletable hole has exactly 105 optimal four-piece partitions, one per perfect matching of its cap labels. A completable hole has 1, 3, or 2^(d+1)-1 optimal two-piece fillings according to the common direction dimension. Static gate passed. This is a written discrete-geometry result, not a general circuit lower bound.

The draft remains available for independent review; the quadratic/cubic encoding gap is unchanged. The next active research branch should directly address general NP circuit lower bounds rather than continue nearby geometry variants.

## Handoff

- Argument: Draft PR #540 gives the written discrete-geometry result above; it does not establish a general circuit lower bound.
- Computation: the static submission gate passed for the recorded draft revision. This is not a full proof review.
- Unresolved: the quadratic versus cubic encoding gap and independent proof review remain open. The current team is not continuing this side problem; another team may pick it up.
