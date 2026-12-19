# Refined BMV lower bound, case (3,3): three-cycle certificates

Exploratory scripts for the lower half of Open Quantum Problems 40 (Hägele, arXiv:2611.00129):
E_{3,3}: tr A^3B^3 + 2 Re tr A^2BAB^2 >= 3 tr (AB)^3 for A, B >= 0, which implies L_{3,3} via
Araki–Lieb–Thirring. Nothing here is formalized.

Paper result (proof in the problem card `refined-bmv-lower-bound` on the notes branch):
E_{3,3} holds in every dimension whenever A (or B) has at most three distinct eigenvalues.
The proof uses an explicit three-cycle Gram certificate.

- `verify_identities.py`: exact symbolic checks of the identities used in the proof, plus a
  rational spot-check of the bound Phi >= 2x (sympy).
- `certificate_three_values.py`: numerical check of the exact certificate identity in random dimensions.
- `per_spectrum_sdp.py`: per-spectrum SDP for the same certificate type with p >= 4 distinct
  eigenvalues. Feasible in all tests; a general explicit solution is the open step.
- `grid_kernel_sdp.py`: homogeneous-kernel version on geometric grids, with a discriminating
  false-inequality control.
- `cycle_identity_check.py`: the identity V + 2E - 3C = tr(ZAZ*B) + 4tr(ZZ*SBS) + (2/3)tr W^3.

Turn 2 (no formalized claim; findings recorded on the problem card):
- `turn2_slack.py`, `turn2_slack2.py`: minimise (E - C)/Q with Q = tr(Z*AZB), Z = [A,B]. The minimum is
  about -5.77e-4 in d = 3, 4, 6 and 0 in d = 2, so E_{3,3} (which needs >= -1/4) has a large margin.
- `turn2_trop.py`, `turn2_tropsearch.py`: exponent bookkeeping in the regime A = U x^alpha U*, B = V x^beta V*,
  x -> 0, comparing min-cost closed walks (word side) with lambda_min(n alpha + m O beta O*) (exponential side).
- `turn2_feat.py`, `turn2_feat2.py`, `turn2_ou.py`: finite feature kernels (powers, sqrt(1+4u), logs, OU factors)
  with diagonal slack; residuals never reach 0 and grow with the ratio span.
- `turn2_grid.py`, `turn2_mintrace.py`, `turn2_markov2.py`: grid SDP variants (rank-one blocks, minimum trace)
  and a semiseparable ansatz.

## Turn 2, late: the (3,3) case is settled externally; a certificate route for (5,5)

**Correction.** The inequality E_{3,3}, tr A^3B^3 + 2 Re tr A^2BAB^2 >= 3 tr (AB)^3, already holds in every dimension. It is machine-checked in Lean in the public repository anshM123/OQP-40 (October 2026). Correia's Zenodo record 10.5281/zenodo.25361586 (December 2026) also claims every bidegree with min(n,m) <= 3, and (4,4), in every dimension. The three-eigenvalue Lean formalization made in this turn is therefore subsumed. It is kept on the fork branch `archive/refined-bmv-33-three-values` and not proposed for merge.

**(5,5), the open case with the fewest letters.** The scripts `turn3_*.py` test a per-middle Gram certificate for E_{5,5}: A_{5,5}(A,B) >= tr (AB)^5.

- `turn3_sdp55_basic.py`: the bracelet-class bookkeeping and an unscaled feasibility SDP for three eigenvalues.
- `turn3_sdp55_scaled.py`: the correlation-scaled SDP, with targets in 50-digit arithmetic. Its `__main__` compares the upper-half and E_{5,5} certificates along the Cha–Lee spectrum {0, 2x, 1}.
- `turn3_sdp55_general.py`: the scaled SDP for p distinct eigenvalues. Usage: `python3 turn3_sdp55_general.py p N E seed`.
- `turn3_sdp55_identity_check.py`: checks the certificate identity against direct word averages for random B.
- `turn3_chalee_check.py`: direct evaluation of tr A^5B^5 and A_{5,5} on the Cha–Lee pair.

**How the certificate works.** Write B = Y Y^*. For a middle index m and index pairs (a,b), (c,d), the vectors X_{ab} = Y^* P_a B P_b B P_m satisfy tr(X_{ab}^* X_{cd}) = tr(P_m B P_b B P_a B P_c B P_d B). A positive semidefinite matrix G^(m) indexed by pairs therefore gives a nonnegative combination of 5-cycle traces. If these combinations match the target coefficient on every bracelet class, E_{5,5} follows for every B, in every dimension and with every multiplicity of A's eigenvalues. On classes of the form (m,b,a,a,b), whose traces are nonnegative, the match only needs to hold as an inequality.

**Results.**
- Three distinct eigenvalues (this covers every 3x3 A): feasible on 24 random spectra and on a 66-point grid.
- Four distinct eigenvalues: feasible on 10 random spectra.
- Five distinct eigenvalues: feasible on the samples run.
- Control: the same certificate for the false upper half fails at the Cha–Lee spectrum for x <= 0.003, as it must.
