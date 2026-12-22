# Gosset–Mozgunov finite-size spectral-gap threshold

**Foundation track:** quantum-many-body-info, spectral theorems for
frustration-free local Hamiltonians.

[Gosset–Mozgunov, Theorem 3](https://arxiv.org/pdf/1512.00088#page=5)
relates the positive spectrum of a translation-invariant periodic
nearest-neighbor projector Hamiltonian to the gap of a short open chain.
For an open \(n\)-site gap lower bound \(\epsilon\geq0\), \(n>2\), and a
ring of length \(m>2n\), the theorem proves that every positive periodic
eigenvalue is at least
\[
 \frac56\,\frac{n^2+n}{n^2-4}\left(\epsilon-\frac6{n(n+1)}\right).
\]
The bound is independent of \(m\) for fixed \(n\). It is strictly
positive as soon as the local lower bound exceeds \(6/(n(n+1))\).
When the Hamiltonian is nonzero, the bound applies to its smallest
positive eigenvalue. If the Hamiltonian is zero, the bound on every
positive eigenvalue is vacuous; no smallest positive eigenvalue is
asserted. Equivalently, the empty positive spectrum has extended gap
`+∞`.

## Public statements

- `gosset_mozgunov_gap` ([Lean source](../GossetMozgunov.lean)) asserts
  both zero ground energy and the lower bound on each positive
  eigenvalue. The frustration-free assumption gives a common kernel
  vector for the physical edge projections.
- `gosset_mozgunov_gap_certificate` exposes the operator form
  \(H^2-\gamma H\succeq0\) for the same \(\gamma\). The lower bound on
  the positive eigenvalues of a positive semidefinite Hamiltonian is
  equivalent to this certificate.
- [PhysicalWindow.lean](PhysicalWindow.lean) puts the local hypothesis
  on the isolated \(n\)-site space, not the full ring. The active set
  has exactly \(n\) sites by `openSites_card`. The original
  open-window sum equals its tensor lift, and the gap certificate is
  equivalent before and after tensoring by the spectator identity.

The matrices, exact tensor-factor support, and spectator embedding
reuse the [Core spin framework](../../LiebRobinson/SpinSupport.lean).
The physical translation is the permutation of the spin sites,
implemented by Mathlib's permutation matrix. The spectral statements
use Mathlib's complex Hermitian eigenvalues and positive semidefinite
order.

## Proof

1. For \(\ell=n-1\), use the quadratic weights
   \(w_j=(j+1)(\ell-j)\), \(0\leq j<\ell\). [Weights.lean](Weights.lean)
   proves the exact ordinary and square sums and the decrease of the
   overlap coefficients. For offset \(k\), substituting \(s=\ell-k\)
   reduces the overlap to the square sum for the shorter window plus
   \(k(\ell+1)\) times its ordinary sum.
2. [CycleCounts.lean](CycleCounts.lean) and [UpperBound.lean](UpperBound.lean)
   expand the sum of the weighted window squares using their exact
   cyclic coefficients. Nonadjacent edge projections commute because
   they act on disjoint tensor factors. Their products are positive,
   while adjacent terms have matching coefficients and cancel in the
   upper comparison with \(H^2\).
3. In [WindowBound.lean](WindowBound.lean), let \(Q_j\) project onto
   the positive spectrum of the open-window sum \(A_j\). Its local
   gap gives \(A_j-\epsilon Q_j\succeq0\). The weighted sum \(B_j\)
   vanishes on the kernel of \(A_j\) by positive operator domination.
   With \(S=\sum_i w_i\), the sum of the square
   \((\ell B_j-\epsilon S Q_j)^2\) and
   \(\epsilon S^2(A_j-\epsilon Q_j)\) is positive. Applying the exact
   window sums in [Chain.lean](Chain.lean) supplies the lower
   comparison. Translation transports the single local hypothesis to
   every window.
4. Combining the two comparisons and evaluating the exact weight
   sums gives \(\gamma\). No upper or lower operator comparison, or
   scalar version of either, is assumed by the theorem.

## Related formalizations

[TNLean's finite-range Knabe comparison](https://github.com/LionSR/TNLean/blob/main/TNLean/MPS/ParentHamiltonian/Gap/Comparison/FiniteRangeKnabeGap.lean)
proves a different threshold for finite-range MPS parent Hamiltonians.
The endpoint here is the optimized deformed-window threshold
\(6/(n(n+1))\).

[Omega Principia's Knabe arithmetic](https://github.com/drakestapleton/omega-principia/blob/main/proofs/QuantumSpinKnabeLaw.lean)
has the optimized scalar formula and the square method under integer
hypotheses. Its weighted theorem assumes the two energy expansions,
the coefficient comparison, the square bound, and local-gap comparison.
Here these statements are proved for the actual complex spin matrices
and the isolated open-chain spectrum.

[Hughes's four-site and conflict-graph formalization](https://github.com/mathdiscoveries/optimal-frustration-free-gap-thresholds)
gives a sharper four-site threshold and applies without translation
invariance in that case. It addresses the fixed window size \(n=4\)
and a different family of conflict-graph estimates, rather than the
Gosset–Mozgunov criterion for arbitrary \(n>2\).
