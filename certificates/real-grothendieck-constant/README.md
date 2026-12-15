# Real Grothendieck Constant Head-Contraction Certificate

Reproducible fixed-point polynomial contraction certificate discharging the closed finite integer premise
`TruthMines.RealGrothendieckConstant.HeadContractionSoundness.HeadContractionSurplusCertified`,
which combines with the Lean 4 formalization in `TruthMines/RealGrothendieckConstant/` to prove

$$K_G^{\mathbb{R}} < \frac{1779685}{1000000} = 1.779685$$

(`realGrothendieckConstant_lt_1779685_div_1000000` in
`TruthMines/RealGrothendieckConstant/CubicHyperplaneMixtureUpperBound.lean`).

## Discharged Lean Proposition

`HeadContractionSurplusCertified` (`OuterRowNormSumsCertified` $\land$ surplus floor) asserts the six outer row $\ell^1$-norm sum upper bounds (`OuterRowNormSumsCertified` in `HeadContractionErrorSoundness.lean`: $\sum_a L(a) \le 180\cdot 2^{32}$, $\sum_a L(a)^2 \le 30\cdot 2^{64}$, and degree-weighted $\sum_a w(a) L(a)^2 \le 14000\cdot 2^{64}$ for both `outerUeInt` and `outerUoInt`) together with the $2^{108}$-scaled integer surplus inequality

$$\texttt{miniBandIntSeq}(0, 633, 0) - \sum_{j=0}^{1470} |\texttt{miniBandIntSeq}(0, 633, j + 1)| \ge 182347218012278997599555888637495,$$

where `miniBandIntSeq` (`HeadContractionIntSeq.lean`) is the exact $2^{108}$-scaled integer
contraction of the rank-$104$ quantized Hermite–Fourier factor tables across all $\binom{633+1}{2} = 200{,}661$
upper-triangle inner frequency pairs $(n_A, n_B)$ ($0 \le n_A \le n_B < 633$) and $1{,}472$ odd Mehler degrees
($m = 2k + 1 \le 2943$) under the degree-$81$ odd polynomial preprocessor `pengPreprocessorPoly`.

The exact computed values at scale $2^{108}$ are:

- $c_0 = \texttt{miniBandIntSeq}(0, 633, 0) = 182348835165056464382635438133689$
- $\sum_{k=1}^{1471} |c_k| = 1617152112441976295588084368$
- $c_0 - \sum_{k=1}^{1471} |c_k| = 182347218012944022406339850049321$
- Certified floor: $182347218012278997599555888637495$ (strict positive margin $+665024806783961411826$)

In `HeadContractionErrorSoundness.lean` and `HeadContractionSoundness.lean`, Lean proves unconditionally that the
total $\ell^1$ fixed-point rounding error between `miniBandIntSeq 0 633 / 2^108` and `exactMiniBandPoly 0 633`
is at most $206171000 / 2^{54}$, yielding
`cTableApprox 1 - ∑_{j=0}^{2942} |cTableApprox (j + 2)| ≥ 88263153 / 100000000`
and hence $K_G^{\mathbb{R}} < 1.779685$.

## Verification Pipeline

1. **SHA-256 & Lean Constant Lock (`verify.py`)**:
   Verifies SHA-256 digests of all 14 Lean factor-table source files in `TruthMines/RealGrothendieckConstant/`
   and checks that `certifiedHeadRawSurplusFloor108` in `HeadContractionSoundness.lean` matches the witness floor.
2. **Independent Pure-Python Causal Cross-Check (`verify.py`)**:
   Evaluates `miniBandIntSeq 0 1` for degrees $k = 0 \dots 7$ directly in arbitrary-precision Python `int`
   arithmetic using causal polynomial truncation $\bmod\, u^8$ (no NTT, no fixed-width integers) and checks exact
   agreement with the witness and C++ verifier.
3. **Exact 2-Prime 62-Bit NTT C++20 Verifier (`verify.cpp`)**:
   Evaluates all $200{,}661$ quartic inner-pair convolutions exactly over $\mathbb{Z}$ via two 62-bit lazy
   Harvey DIF/DIT Montgomery NTT primes ($P_0 = 4611686018427322369$, $P_1 = 4611686018427289601$,
   $P_0 P_1 > 2^{123.99} \gg 2 \cdot 2^{110}$, with runtime $2^{118}$ CRT headroom checks and `--naive-spot-check`
   against textbook $O(K^2)$ 256-bit arithmetic) and 256-bit final accumulators.
4. **Negative Controls (`manifest.toml`)**:
   Verifies that perturbing a single `(0, 1)` coefficient by $+1$ or raising the required floor to
   `surplus_exact + 1` causes `verify.py` to fail with exit code `1`.

## Running Locally

```bash
python3 -E -B -O tools/verify_certificates.py certificates/real-grothendieck-constant --tier all
```
