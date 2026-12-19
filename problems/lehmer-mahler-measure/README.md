---
status: open
---
# lehmer-mahler-measure

## Owner Post-PR Policy Directive (Active)
1. Finish `HigherMahlerMeasure` (Lalín–Sinha 2011 Remark 17 unconditional $m_2$ minimum at $X^2 - X - 1$, exact golden-family equality `iff`, and sharp even-moment Theorem 4 $m_{2h}(P) \ge m_2(X^2 - X - 1)^h$) in 100% pure Lean 4 (`0 sorry`, `0 native_decide`, standard axioms), pass all verification gates, and submit as a Ready PR.
2. Post-PR: Make **no lateral extensions** to higher-order Mahler measures ($k \ge 3$) or restricted subproblems; return strictly to classical **Lehmer's Mahler measure conjecture** ($p = 1$ universal gap, value 46).

## Verified Lean 4 State (`07198e3376`, 7 Modules, 7,815 Lines, `0 sorry`)
1–7 compiled and pushed to `fork/lehmer-mahler-measure` (`TrinomialMomentBound.lean` exposes `intHigherMahlerMeasure_two_of_subgolden_four_le_sum_sq`, reducing Remark 17 strictly to `hsub4`). Note: 2 new commits landed on `upstream/main` (`#844`, `#847`); rebase cleanly before final gate check.

## Completed Algebraic & Rational-Certificate Architecture for Module 8 (`SubgoldenFourTermBound.lean`)
1. **Tight `c_gold` Rational Bound**: `intHigherMahlerMeasure 2 (X^2 - X - 1) < 30737 / 100000`.
2. **Low/Mid-Degree Elementary Taylor Convexity + Cauchy–Schwarz (`20 lines`)**: Kills all $d \le 44$ across $M \in (1, \varphi)$ and all $d \le 56$ in Branch B (`min >= 0.30839 > 0.30737`).
3. **Branch A1 (`|a + b| ≥ 3`, `25 lines`)**: `max(|a|, |b|) ≥ 2` + Parseval `(h_k + a)^2 <= M^2 - 1 - H_low` + 0-param `outerPowerSumEnergy_ge_realDilog` gives `min m_2 = 0.49654 > 0.30737`.
4. **Universal 6-Line Reversal Cauchy–Schwarz Identity (`2 * dh_k^2 <= E_low * (H_low + sqrt(H_low^2 - sigma_k^2))`)**: Decomposing $v = (h_{k-1},\dots,h_1) = v_+ + v_-$ into symmetric/antisymmetric parts (`||v_±||^2 = (H_low ± sigma_k)/2`) and using $(r/k)^2 + ((k-r)/k)^2 \le 1 \implies ||u_±||^2 \le E_{\mathrm{low}}/2$ eliminates all spurious simultaneous `(dh_k, sigma_k)` extremes across all $k \ge 1$.
5. **Polynomial Square-Root Elimination (`4 * p_4(r) * q_4(r) = 1 + r^6/72 + r^8/576 >= 1`) + `T_3(2 * pk0 * sin α)` + Finite-Mode `U(|m|<=8, |n|<=4)`**:
   - Eliminates `|Z|` algebraically in 1 `ring` line, reducing 3D `(α, β, x)` verification to finite 1D `x`-slices of 2D Fourier single-square `fft2(sqrt(D_l))` + `l1` tail (`0` SDP solver!), covering Branch A2 (95.4% covered in first 3 certs!) and Branch B (`P₀.reverse` reduces B2 to B1) + finite rational slopes $d/k = p/q$.

## Immediate Execution Plan on Next Turn
1. Generate the compact exact rational certificate table in Python (<60s) and write `TruthMines/HigherMahlerMeasure/SubgoldenFourTermBound.lean` + `TruthMines/HigherMahlerMeasure.lean`.
2. Rebase onto `upstream/main`, run `REVIEW.md` audit (zero unused side-lemmas), run `check_prior_art.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py --diff upstream/main`, push, and open the Ready PR.
