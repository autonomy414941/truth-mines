# Superdiffusive Spin Transport in the Infinite XXX Heisenberg Chain

Proves a power-law obstruction to diffusive spin transport in the open-chain thermodynamic
limit of the isotropic quantum XXX Heisenberg chain at infinite temperature. For the Pauli
$z$-spin two-point function $C(x, t)$, at arbitrarily late dyadic times $t = 2^j$, the
second moment of the positive part of $C(d, t) + C(-d, t)$ grows at least as fast as
$t^{6/5} / (2^{50} (\log_2 t)^2)$, ruling out diffusive growth of the absolute second moment.

## Formalized Claim

The claim specification lives in [Statement.lean](Statement.lean) and is proved in
[Solution.lean](Solution.lean):

- `Claim.superdiffusive_moment` (proved as `superdiffusive_moment` in [Solution.lean](Solution.lean)): for every $r \ge 100$, there exists $j \in (r, 10r]$ such that
  $(2^r)^2 \cdot 2^j \le 2^{50} r^2 \cdot \mathrm{positiveMoment}(2^j)$.

## Proof Structure

- [Hilbert.lean](Hilbert.lean), [Pauli.lean](Pauli.lean), [Flow.lean](Flow.lean),
  [Local.lean](Local.lean), [Words.lean](Words.lean): normalized Hilbert–Schmidt inner
  product, Pauli product basis, Heisenberg evolution, and current/contact identities.
- [Barrier.lean](Barrier.lean), [Linked.lean](Linked.lean), [Locality.lean](Locality.lean),
  [Comparison.lean](Comparison.lean), [Bulk.lean](Bulk.lean), [Decay.lean](Decay.lean):
  fixed-time boundary independence, thermodynamic limit `bulk`, and exponential spatial decay.
- [Blocks.lean](Blocks.lean), [Boundary.lean](Boundary.lean), [Shift.lean](Shift.lean),
  [Smoothing.lean](Smoothing.lean), [Overlap.lean](Overlap.lean), [Moments.lean](Moments.lean),
  [Increment.lean](Increment.lean), [Scales.lean](Scales.lean), [Doubling.lean](Doubling.lean),
  [Product.lean](Product.lean), [Fluctuation.lean](Fluctuation.lean): bilocal quasi-conserved
  charge, four-strip shift estimate, and high-moment product fluctuation lower bound.
- [Profile.lean](Profile.lean), [Rotation.lean](Rotation.lean), [Transfer.lean](Transfer.lean),
  [Displacement.lean](Displacement.lean), [SumRule.lean](SumRule.lean): transfer to the
  infinite-chain spin variance and conservation sum rule.
