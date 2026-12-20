# Exact Minimum of the Second Higher Mahler Measure (`TruthMines/HigherMahlerMeasure`)

Machine-checked Lean 4 resolution of the open problem posed in **Remark 17 (p. 267)** of M. N. Lalín and K. Sinha, *"Higher Mahler measure for cyclotomic polynomials and Lehmer's question"*, *Ramanujan Journal* **26** (2011), 257–294 ([DOI: `10.1007/s11139-010-9278-6`](https://doi.org/10.1007/s11139-010-9278-6), [`arXiv:1106.1304`](https://arxiv.org/abs/1106.1304)), together with the sharp non-reciprocal base in **Theorem 4 (p. 259)** for all even higher Mahler measures $m_{2h}(P)$, modulo the finite exact-integer SOS and 5D K-d tree cover premise `hCert : SubgoldenFourTermCoverHolds` (discharged in exact 128-bit / 256-bit integer arithmetic by [`certificates/higher-mahler-measure/`](../../certificates/higher-mahler-measure/)).

## Main Theorems ([`TruthMines/HigherMahlerMeasure.lean`](../HigherMahlerMeasure.lean))

For $P \in \mathbb{Z}[X]$ and $k \in \mathbb{N}$, the $k$-th higher Mahler measure is
$$m_k(P) := \frac{1}{2\pi} \int_0^{2\pi} \bigl(\log \|P(e^{i\theta})\|\bigr)^k \, d\theta.$$

- **`circleAverage_log_norm_eval_sq_ge_X_sq_sub_X_sub_one`**:
  Given `hCert : SubgoldenFourTermCoverHolds`, for every integer polynomial $P \in \mathbb{Z}[X]$ that is not a monomial $c X^r$ (`¬ ∃ (c : ℤ) (r : ℕ), P = C c * X ^ r`),
  $$m_2(X^2 - X - 1) \le m_2(P),$$
  with equality if and only if $P(X) = \varepsilon_1 (X^{2k} + \varepsilon_2 X^k - 1) X^m$ for some $m \in \mathbb{N}$, $k \ge 1$, and $\varepsilon_1, \varepsilon_2 \in \{1, -1\}$, where
  $$m_2(X^2 - X - 1) = (\log \varphi)^2 + \frac{1}{2}\sum_{n=0}^{\infty} \frac{(\varphi^{-4})^{n+1}}{(n + 1)^2} \approx 0.3073627834, \qquad \varphi = \frac{1 + \sqrt{5}}{2}.$$
- **`intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_le`** & **`intHigherMahlerMeasure_two_eq_golden_iff`**:
  Global lower bound $m_2(X^2 - X - 1) \le m_2(P)$ and golden-trinomial equality classification for every non-monomial $P \in \mathbb{Z}[X]$ (`¬ IsMonomialPoly P`).
- **`intHigherMahlerMeasure_even_ge_golden_pow`**:
  For every non-monomial $P \in \mathbb{Z}[X]$ and every $h \ge 1$, $m_2(X^2 - X - 1)^h \le m_{2h}(P)$, with equality only on the golden trinomial family $P(X) = \pm(X^{2k} \pm X^k - 1) X^m$ ($k \ge 1$).

## Module Layout & Certificate Verification

- `Defs.lean`, `OuterPolynomialRigidity.lean`, `OuterBoundaryExclusion.lean`, `OuterDilogBound.lean`, `CircleFourierVariance.lean`, `NonReciprocalLowerBound.lean`, `UnitMahlerAndPowerSub.lean`: higher Mahler measure definitions, outer polynomial factorization on the unit disk, Parseval–dilogarithm variance identity $m_2(P) = (\log M(P))^2 + \frac{1}{2}\sum_{n \ge 1} |p_n|^2 / n^2$, reciprocal lower bound $m_2(P) \ge \pi^2 / 12$, non-unit-endpoint exclusion, and super-golden rigidity ($M(P) \ge \varphi$).
- `NewtonGirardEdgeIdentity.lean`, `EdgeGapSchwarzPick.lean`, `SchurDilogIdentity.lean`, `SchurOuterAndParityWindow.lean`, `FejerRieszAndSchurDeflation.lean`, `TrinomialMomentBound.lean`: symmetric Newton–Girard edge identities, Schwarz–Pick and Schur-deflation dilogarithm bounds, and unconditional resolution of all unit trinomials ($\sum c_j^2 = 3$) across arbitrary degree ratios.
- `SubgoldenFourTermBound.lean`, `SubgoldenFourTermVerifier.lean`: complete Lean 4 reduction of subgolden unit-endpoint polynomials with $\sum c_j^2 \ge 4$ to the exact-integer trigonometric SOS and 5D K-d tree checker (`compileFullCert`, `checkGroupedCertMeta`, `SpineProofSigma`) defining `SubgoldenFourTermCoverHolds`, verified via `python3 -E -B -O tools/verify_certificates.py certificates/higher-mahler-measure --tier all`.
