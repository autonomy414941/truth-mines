# Binary 2-Gapped Deck Reconstruction

Formalizes a quadratic lower bound on collision length for reconstructing binary words
from their 2-gapped subsequence decks (nonadjacent subsequences of length at most $k$).

## Formalized Claim

The claim specification lives in [Statement.lean](Statement.lean) and is proved in
[Solution.lean](Solution.lean):

- `Claim.gapped_deck_reconstruction`: for $n \ge 3$ and $k \ge 3$ satisfying
  $32 (n - 1 - 2(k - 1))^2 \le k^4$, any two binary words of length $n$ with identical
  2-gapped decks up to cutoff $k$ agree at every position $i < n$.

## Proof Structure

- [Model.lean](Model.lean), [Cards.lean](Cards.lean), [Weights.lean](Weights.lean):
  card-weighted polynomial moment equations from deck equality.
- [Endpoints.lean](Endpoints.lean), [Annihilate.lean](Annihilate.lean),
  [Boundary.lean](Boundary.lean): endpoint recovery and induction to ordinary polynomial
  moment annihilation.
- [Kernel.lean](Kernel.lean), [Peak.lean](Peak.lean), [Tail.lean](Tail.lean),
  [Collision.lean](Collision.lean): Chebyshev divided-difference kernel concentrated at
  the first discrepancy and telescoping tail estimate.
