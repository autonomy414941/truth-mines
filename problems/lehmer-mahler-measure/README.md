---
status: open
---
# lehmer-mahler-measure

## Owner Post-PR Policy Directive (Recorded 2026-12-18)
1. **Immediate Priority**: Finish `HigherMahlerMeasure` (Lalín–Sinha 2011 Remark 17 unconditional $m_2$ minimum at $X^2 - X - 1$, exact golden-family equality `iff`, and sharp even-moment Theorem 4 $m_{2h}(P) \ge m_2(X^2 - X - 1)^h$) in 100% pure Lean 4 (`0 sorry`, `0 native_decide`, standard axioms), pass all verification gates, and submit as a Ready PR.
2. **Post-PR Focus**: Immediately after submitting this Ready PR, make **no lateral extensions** to higher-order Mahler measures ($k \ge 3$) or restricted subproblems; return strictly to the core classical **Lehmer Mahler measure conjecture** ($p = 1$ universal gap $M(\alpha) \ge 1 + \delta$ over all non-cyclotomic algebraic integers, `open-problems.md` value 46).

## Verified Lean 4 Modules on `lehmer-mahler-measure` (`07198e3376`, Rebased & Pushed to `fork`)
All 7 modules compile cleanly with `0 sorry` and `0` warnings (`7,815` lines total):
1. `TruthMines/HigherMahlerMeasure/UnitMahlerAndPowerSub.lean`
2. `TruthMines/HigherMahlerMeasure/EdgeGapSchwarzPick.lean`
3. `TruthMines/HigherMahlerMeasure/FejerRieszAndSchurDeflation.lean`
4. `TruthMines/HigherMahlerMeasure/SchurOuterAndParityWindow.lean`
5. `TruthMines/HigherMahlerMeasure/SchurDilogIdentity.lean`
6. `TruthMines/HigherMahlerMeasure/NewtonGirardEdgeIdentity.lean`
7. `TruthMines/HigherMahlerMeasure/TrinomialMomentBound.lean` — exposes `intHigherMahlerMeasure_two_of_subgolden_four_le_sum_sq`, reducing the entire main theorem to `hsub4` (`4 ≤ ∑ (P₀.coeff j)^2` on `1 < M < φ`, `2k < d`).

## Exact Mathematical Blueprint for Final Module 8 (`SubgoldenFourTermBound.lean`)
- **Elementary Taylor Convexity + Cauchy–Schwarz**: Using $x(z) = 2(\log|P_0(z)| - \log M) \le 2\log(L_1/M)$ ($L_1 = \sum |c_j|$, $S = \sum c_j^2 \ge \max(L_1, L_1^2/(d+1))$) and $e^x - 1 - x \le \frac{e^B - 1 - B}{B^2} x^2$ proves $m_2(P_0) > c_{\mathrm{gold}}$ unconditionally for all $d \le 44$ ($L_1 \le 45$) across $M \in (1, \varphi)$ (`min >= 0.30839 > 0.307363`) and all $d \le 56$ ($L_1 \le 57$) in Branch B.
- **Branch A (`2 ≤ |a + b|`)**: `|a + b| ≥ 3` gives `m_2 ≥ 0.5265 > c_gold`; `|a + b| = 2` (`a = b = ±1`) closes across all $k \ge 1, M \in (1, \varphi)$ (`min m_2 = 0.315079 > c_gold`) using 5-line Cauchy–Schwarz on `truncExpSeq` + `(M B_1)^2` Parseval + Radial Schur–Dilog + 1D $H^\infty$ Phase-Duality.
- **Branch B (`|a + b| = |a - b| = 1`, `(1+√17)/4 ≤ M < φ`)**: `P₀.reverse` reduces Case B2 (`|a|=0, |b|=1`) directly to Case B1 (`|a|=1, |b|=0`); 2D Torus Direct-Parabola LP ($m \le 2n - 1$ in $G_1$ for zero low-mode boundary leakage, unlocked $m < 0$ in $H$, plus 1D rational-ratio certificates on excluded $d/k = m/n$) closes all remaining $2k < d$ with $m_2 > c_{\mathrm{gold}}$.

## Immediate Next Step
Write and compile `TruthMines/HigherMahlerMeasure/SubgoldenFourTermBound.lean` + root `TruthMines/HigherMahlerMeasure.lean`, run full `REVIEW.md` audit and all verification gates (`check_prior_art.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py --diff upstream/main`), and open the Ready PR.
