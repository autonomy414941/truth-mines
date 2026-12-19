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

### Structure of the (5,5) certificate

- **`turn3_sdp55_apex_rule.py`** restricts which middles may carry off-diagonal shares. The rules are:
  - `all`: no restriction;
  - `ext`: the global maximum or minimum of the 5-cycle;
  - `near`: a local extremum.

  The optional `exact` flag demands equality on the (m,b,a,a,b) classes as well.
- **Results.**
  - Exact matching is feasible, so the certificate is an exact identity.
  - The (3,3)-style rule `ext` is feasible at p = 3, 4 but fails at p = 5.
  - Letting every rank except the median carry shares (ranks 0, 1, 3, 4) is feasible on all tested p = 5 spectra.
  - The unrestricted certificate stays feasible at p = 6 and 7 without a decaying margin.
- **`turn3_ratkernel55.py`** tests smooth dimension-free kernels for every spectrum at once: polynomial PSD kernels divided by powers of the cycle total s = x1 + ... + x5. **`turn3_ratkernel33.py`** runs the same class at (3,3).
  - Both are infeasible.
  - At (3,3) the inequality is known, and the known proof uses an order-dependent kernel.
  - So a dimension-free (5,5) certificate has to be piecewise in the ordering of the eigenvalues.
- **`turn3_polya_p3_55.py`** tests a parametric certificate for three eigenvalues. Write them as a, a+b, a+b+c with a, b, c >= 0. Then G^(m)(a,b,c) (a+b+c)^k is sought as a sum of monomials times PSD matrices; the slack variant is selected with `slack`. **`turn3_polya_p3_33.py`** is the (3,3) analogue.
  - Both are infeasible for k <= 2 at (5,5) and for k <= 4 at (3,3).
  - The three-eigenvalue (3,3) case is true, and its known certificates use square roots or harmonic means of the diagonal entries.
  - So a parametric certificate at three eigenvalues needs algebraic or tailored rational entries, not polynomial ones.
- **`turn3_sdp55_nblock.py`** groups the pairs P by n(P), the number of their values above the middle. The middle rank of an entry (P,Q) is then 4 - n(P) - n(Q).
  - Allowing every block except (0,2) is feasible at p = 5 and 6, with unrestricted margins.
  - The block-diagonal pattern fails at p = 5.
  - Median-free certificates exist for each spectrum, but they cannot come from a kernel in the eigenvalue values. Cluster many eigenvalues and take a Schur complement: if the (1,1) block were diagonal, the couplings to the other blocks would be forced to zero, leaving the extremes-only pattern, which fails at p = 5.
- **`turn3_sdp55_pairtype.py`** refines the n-blocks by reading each pair along its arm, from the middle m to the near value b to the far value a. The types are:
  - 0: both values below m;
  - N: near above, far below;
  - F: far above, near below;
  - 2: both above.

  With off-diagonal shares allowed only in the blocks 00, 22, 0N, N2 and NN, every tested spectrum at p = 5, 6 and 7 is feasible. This pattern is compatible with a kernel in the eigenvalue values, so it is the proposed target for an explicit dimension-free certificate.
