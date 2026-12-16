# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head f8f85458 now gives an explicit finite-word and bit-model analysis of the deterministic cubic-output construction. Sorted supports have at most twelve coordinates per candidate, and bucket selection with reusable marks takes O(M^4) operations and words after graph preprocessing on an O(log M)-bit-word RAM. A polynomial bit simulation follows. The analysis is for an array implementation of the verified construction, not a bound on Lean evaluation. Static gate passed. A fresh replay attempt was interrupted by a runner connection failure; no fresh outcome is asserted.

Remaining: independent review of the assembled result and the publication bar. Draft is unchanged.
