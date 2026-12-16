# Twin Prime Conjecture ($H_1 = 2$) and Selberg Parity Barrier

- **Branch / Draft PR**: `twin-prime-parity-barrier` (Draft PR #472 on `tomato414941/truth-mines`)
- **Current Verified HEAD**: `d222594222` (49 compiled Lean 4 modules under `TruthMines/TwinPrimeParityBarrier/`, 0 `sorry`, 0 `native_decide`, standard axioms only)
- **Active Turn Focus (Addressing Early Draft Feedback #26)**:
  1. Prove the verbatim endpoint-to-prefix bridge from Pintz's original endpoint hypotheses (`arXiv:1004.1067`, Eqs. (1.2) and (1.4) evaluated at endpoint $N$ with main term $N/\varphi(q)$) to `PintzTwoSequenceLogWeightedBV` and the `121/200 = 0.605` two-sequence conditional twin-prime reduction.
  2. Prove the relative-error Fundamental Lemma bound for `rosserPreSieveTotientSum` at the actual pre-sieve ratio $\log D_{\mathrm{pre}} / \log G(0) \approx 1 / (2 \varepsilon_P)$ and substitute it into `sum_iwaniecBaseLowerWeight_div_totient_eq_eulerProd_sub_defect` to certify that the pre-sieve main-term defect fits strictly inside the $8 \varepsilon_P$ allowance.
  3. Clarify the exact boundary between `IsOneBoundedPascadiTripleConvolution` modulus factorization and Pascadi (`arXiv:2505.00653`, Proposition 4.4 & Section 5.2) prime equidistribution with arbitrary cutoff $D_{\mathrm{cap}}$.
