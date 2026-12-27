# Monogenic ideal-zeta averages

Canonical definitions and exact local/global averaged reduced ideal-counting identities extracted
from the verified `HigherRankBeyondEndoscopy` result (PR #1813).

* `Basic.lean`: Steinberg polynomial, monogenic order, actual local and global finite-index
  ideal counts, intrinsic index ideal, Möbius reduction and Gaussian binomial polynomial.
* `NakayamaPeriodicity.lean`, `LocalPolynomialIdeals.lean`, `MonicShiftReduction.lean`,
  `ColonChildFiber.lean`, `ColonMarkovZeta.lean`: finite quotient, residue-class periodicity,
  colon-filtration and exact weighted fiber counting through the power-series identity.
* `LocalIdealZeta.lean`: `all_rank_local_averaged_monogenic_ideal_zeta_holds`, for every
  DVR with finite residue field and every rank at least two, on the half-plane Re(z)>0.
* `GlobalDecomposition.lean`, `GlobalIdealZeta.lean`, `GlobalConvergence.lean`:
  unique finite-module index, Chinese remainder decomposition and absolute convergence of
  the averaged Euler product.
* `AveragedSeries.lean`: `all_rank_global_averaged_monogenic_ideal_zeta_holds`, for every
  number field and rank at least two on Re(z)>1/2, with index-ideal existence and uniqueness.

This is the ideal-zeta arithmetic input studied in Yun (arXiv:1303.2420, Remark 2.4)
and Deng–Espinosa (arXiv:2608.22431v1, Proposition 10.3 and §1.5). The full result
and its prior-art comparison are retained in
[HigherRankBeyondEndoscopy](../../../../Results/HigherRankBeyondEndoscopy/README.md).
This consolidation does not assert individual orbital integrals, a trace formula,
or new global functoriality.
