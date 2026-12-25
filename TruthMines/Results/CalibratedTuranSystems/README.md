# Calibrated Asymmetric Turán `(r + ρ, r)`-Systems and Covering Code Records (`TruthMines.Results.CalibratedTuranSystems`)

Pure-kernel Lean 4 formalization of **calibrated asymmetric bipartite order-statistic constructions** for hypergraph Turán $(r + \rho, r)$-systems (`math.CO` / `cs.IT`), yielding:

1. **Closed-form non-recursive finite & asymptotic Turán upper bounds (`calibratedDensity`)** valid for all $n \ge r + \rho$ and all asymmetric block sizes $\rho \le k_2 \le k_1 \le r$ with $k_1 + k_2 \le r + \rho$, refining the symmetric two-block order-statistic formula $2 / (1 + \binom{\lfloor(r + \rho)/2\rfloor}{\rho})$ of Gao, Kuang, Pikhurko, and Wang (`arXiv:2608.23967v1`, August 2026, Theorem 1.1 and Proposition 5.1) whenever $r + \rho$ is odd ($r \ge \rho + 1$, $\rho \ge 1$, $n \ge r + \rho$; a lower-order $O(1 / r^2)$ gain over $4 / (r + 2)$ at $\rho = 1$, where specialized small-$r$ constructions such as Giraud's $t(5, 4) \le 5 / 16$ can be tighter) and strictly improving the leading asymptotic constant for all sufficiently large $r$ of either parity when $\rho \ge 2$.
2. **Universal fixed-shift asymptotic dominance (`muStar`) for every $\rho \ge 2$**: proving
   $$\limsup_{r \to \infty} \binom{r + \rho}{\rho} t(r + \rho, r) \le \mu_\rho^* := \frac{(w_\rho + 1)^{\rho + 1}}{w_\rho^\rho}, \qquad e^{w_\rho - 1} = w_\rho^\rho \quad (w_\rho > \rho),$$
   and establishing $\mu_\rho^* < \mu_\rho^{\mathrm{Pik}}$ (Pikhurko, *Advances in Mathematics* **464**, 2025) and $\mu_\rho^* < 2^{\rho + 1}$ (Gao–Kuang–Pikhurko–Wang, 2026) unconditionally for **every** $\rho \ge 2$, together with explicit rational upper-bound records for $2 \le \rho \le 6$.
3. **Growing-shift exponent sharpening in the Liu–Pikhurko Theorem 2(ii) regime (`growing_shift_turan_bound`)**: proving that for every $\varepsilon > 0$, there exist $\rho_0 \in \mathbb{N}$ and $\delta > 0$ such that for all $\rho \ge \rho_0$, $\rho \le \delta r$, and $n \ge r + \rho$,
   $$\binom{r + \rho}{\rho}\frac{T(n, r + \rho, r)}{\binom{n}{r}} \le \exp\!\left(\frac{(1 + \varepsilon)\rho^2}{r}\right)(1 + \varepsilon)\,\rho \ln \rho.$$
   In the moderate growing-shift regime of Liu and Pikhurko (*Electronic Journal of Combinatorics* **33**(1), 2026, #P1.4, Theorem 2(ii), $\rho \le \sqrt{18 r \ln r}$ with $\rho^2 / r = O(\ln \rho)$), this sharpens the exponential factor $\exp(18\rho^2 / r)$ to $\exp((1 + \varepsilon)\rho^2 / r)$ (whereas for faster-growing shifts $\rho^2 / r \gg \ln \rho$, Liu–Pikhurko Theorem 2(i), $(1 + \varepsilon)\,\rho \ln \binom{r + \rho}{\rho}$, and Sidorenko's bound dominate).
4. **Improved asymptotic upper bounds for asymmetric binary covering codes $K^+(n, \rho)$ and $(r + \rho, r)$-insertion covering codes** for every $\rho \ge 2$ (`asymmetricCoveringCode_le_muStar`, `insertionCoveringDensity_lt_muStar`), including $K^+(n, 2) \le (\frac{7448}{125} + \varepsilon)\frac{2^n}{n^2}$ ($59.584 < 64$) and $K^+(n, 3) \le (\frac{2808}{5} + \varepsilon)\frac{2^n}{n^3}$ ($561.6 < 673.71$).

## Mathematical Context and Comparison with Literature Benchmarks

An $r$-uniform hypergraph $\mathcal{G} \subseteq \binom{[n]}{r}$ is a **Turán $(n, s, r)$-system** if every $s$-subset of $[n]$ contains at least one edge of $\mathcal{G}$. Let $T(n, s, r)$ (`turanNumber n s r`) denote the minimum cardinality of a Turán $(n, s, r)$-system, `turanRatio n s r` $:= T(n, s, r) / \binom{n}{r}$, and $t(s, r) := \lim_{n \to \infty} T(n, s, r) / \binom{n}{r}$ (`turanDensity s r`).

### Fixed-Shift Asymptotic Constants $\limsup_{r \to \infty} \binom{r + \rho}{\rho} t(r + \rho, r)$ ($\rho \ge 2$)

Gao, Kuang, Pikhurko, and Wang (`arXiv:2608.23967v1`, Proposition 5.1) coupled two symmetric order-statistic blocks of size $k = \lfloor (r + \rho) / 2 \rfloor$ over a cyclic shift group to obtain $T(n, r + \rho, r) / \binom{n}{r} \le \frac{2}{1 + \binom{\lfloor (r + \rho)/2 \rfloor}{\rho}}$, which approaches $2^{\rho + 1} / \binom{r + \rho}{\rho}$ as $r \to \infty$ (improving Pikhurko 2025 only at $\rho = 2$, where $8 < 9.2674$, while growing exponentially for $\rho \ge 3$). Pikhurko (*Adv. Math.* **464**, 2025, Theorem 1.2) coupled an asymmetric block with an uncoupled Poisson-like tail to obtain $\mu_\rho^{\mathrm{Pik}} = (c_0 + 1)^{\rho + 1} / c_0^\rho$ where $e^{c_0} = (c_0 + 1)^{\rho + 1}$.

By introducing an **asymmetric bipartite calibrated threshold map** $\tau : [Q_1] \to [Q_2]$ between unequal order-statistic initial and final blocks of sizes $k_1 \ge k_2 \ge \rho$ ($k_1 + k_2 \le r + \rho$) with block bin counts $N_1 = \binom{k_1}{\rho} \ge N_2 = \binom{k_2}{\rho} \ge 1$, and solving the resulting discrete variational profile in closed form at $t_0 = (N_2 / N_1)^{1 / (N_1 - 1)}$, we obtain:

$$F(N_1, N_2) := (1 - t_0) + t_0\,\frac{2 N_1 N_2 - N_1 - N_2}{N_1 (N_1 N_2 - 1)} < \frac{2 + \ln(N_1 / N_2)}{N_1} \qquad (N_1 \ge 2,\ 1 \le N_2 \le N_1).$$

When $N_1 = N_2 = N$, $F(N, N) = \frac{2}{N + 1}$ recovers Gao–Kuang–Pikhurko–Wang exactly (`calibratedDensity_diag`). Optimizing the aspect ratio $k_1 / k_2 \to w > 1$ yields the profile $\Phi_\rho(w) = (2 + \rho \ln w)(1 + 1 / w)^\rho$, uniquely minimized at $w_\rho > \rho$ solving $e^{w_\rho - 1} = w_\rho^\rho$, where $\mu_\rho^* = \Phi_\rho(w_\rho) = (w_\rho + 1)^{\rho + 1} / w_\rho^\rho$ strictly dominates **both** prior benchmarks for every $\rho \ge 2$ (four-decimal values for $\mu_\rho^{\mathrm{Pik}}$ and $\mu_\rho^*$ in the tables below are unverified numerical approximations for illustration; the machine-checked Lean theorems are the universal strict inequalities `muStar_lt_pikhurko` and `muStar_lt_gkpw` and the exact rational upper bounds in the fifth column):

| Shift $\rho$ | Gao–Kuang–Pikhurko–Wang (2026) $2^{\rho + 1}$ | Pikhurko (*Adv. Math.* 2025) $\mu_\rho^{\mathrm{Pik}}$ (numerical approx.) | New Calibrated Constant $\mu_\rho^*$ (numerical approx.) | Certified Rational Upper Bound | Lean Theorem |
| :---: | :---: | :---: | :---: | :---: | :--- |
| $2$ | $8$ | $\approx 9.2674$ | $\approx 7.4470$ | **$< \frac{931}{125} = 7.448$** | `muStar_2_lt` |
| $3$ | $16$ | $\approx 14.0356$ | $\approx 11.6939$ | **$< \frac{117}{10} = 11.7$** | `muStar_3_lt` |
| $4$ | $32$ | $\approx 19.1124$ | $\approx 16.4108$ | **$< \frac{821}{50} = 16.42$** | `muStar_4_lt` |
| $5$ | $64$ | $\approx 24.4346$ | $\approx 21.4519$ | **$< \frac{1073}{50} = 21.46$** | `muStar_5_lt` |
| $6$ | $128$ | $\approx 29.9599$ | $\approx 26.7429$ | **$< \frac{669}{25} = 26.76$** | `muStar_6_lt` |
| All $\rho \ge 2$ | $2^{\rho + 1}$ | $(c_0 + 1)^{\rho + 1} / c_0^\rho$ | $(w_\rho + 1)^{\rho + 1} / w_\rho^\rho$ | **$\mu_\rho^* < \min(2^{\rho + 1}, \mu_\rho^{\mathrm{Pik}})$** | `muStar_lt_gkpw`, `muStar_lt_pikhurko` |

### Asymmetric Binary Covering Codes $K^+(n, \rho)$

`IsAsymmetricCoveringCode n ρ D` requires every $y \in \{0, 1\}^n$ to cover some $x \in D$ with $x \le y$ coordinatewise and $\mathrm{wt}(y) \le \mathrm{wt}(x) + \rho$; bitwise complementation $v \mapsto \mathbf{1} \oplus v$ gives a cardinality-preserving bijection with the dual convention ($y \le x$, $\mathrm{wt}(x) \le \mathrm{wt}(y) + \rho$) of Cooper–Ellis–Kahng (2002) and Gao–Kuang–Pikhurko–Wang (Section 2), so `minAsymmetricCoveringCodeSize n ρ` equals $K^+(n, \rho)$ identically. Via the weight-band decomposition (Cooper–Ellis–Kahng 2002; Gao–Kuang–Pikhurko–Wang, Lemma 2.1), any upper bound $\binom{w}{\rho}\,\mathrm{turanRatio}(n, w, w - \rho) \le \mu + o(1)$ yields $K^+(n, \rho) \le (\rho!\, 2^\rho \mu + o(1))\frac{2^n}{n^\rho}$:

| Radius $\rho$ | GKPW (2026) Coefficient $\rho!\, 2^{2\rho + 1}$ | Pikhurko (2025) Coefficient $\rho!\, 2^\rho \mu_\rho^{\mathrm{Pik}}$ (numerical approx.) | New Certified Coefficient | Lean Theorem |
| :---: | :---: | :---: | :---: | :--- |
| $2$ | $64$ | $\approx 74.1389$ | **$\frac{7448}{125} = 59.584$** | `asymmetricCoveringCode_rho2_le` |
| $3$ | $768$ | $\approx 673.7093$ | **$\frac{2808}{5} = 561.6$** | `asymmetricCoveringCode_rho3_le` |
| All $\rho \ge 2$ | $\rho!\, 2^{2\rho + 1}$ | $\rho!\, 2^\rho \mu_\rho^{\mathrm{Pik}}$ | **$\rho!\, 2^\rho \mu_\rho^*$** | `asymmetricCoveringCode_le_muStar` |

## Module Structure and Key Declarations

| Module | Key Declarations | Mathematical Role |
| :--- | :--- | :--- |
| `TruthMines/Core/Combinatorics/OrderStatisticTuran.lean` | `IsTuranSystem`, `turanNumber`, `turanRatio`, `turanDensity`, `tendsto_turanRatio_turanDensity`, `initialSegment`, `finalSegment`, `calibratedOrderGraph`, `isTuranSystem_calibratedOrderGraph`, `turanRatio_le_calibrated_discrete` | Reusable hypergraph Turán foundation, Katona–Nemetz–Simonovits monotonicity, order-statistic cut-uniqueness surgery, and discrete calibrated bipartite double-counting bound. |
| `FiniteBounds.lean` | `turanRatio_le_continuous_profile`, `calibratedDensity`, `calibratedDensity_diag`, `turanRatio_le_calibratedDensity`, `turanNumber_le_calibratedDensity_mul_choose`, `turanDensity_le_calibratedDensity`, `calibratedDensity_lt_two_add_log_div`, `calibratedDensity_lt_diag_of_gt`, `turanRatio_lt_gkpw_of_odd`, `turanDensity_lt_gkpw_of_odd` | Layer-cake identity, closed-form non-recursive `calibratedDensity N₁ N₂`, logarithmic bound $(2 + \ln(N_1 / N_2)) / N_1$, and odd-$(r + \rho)$ refinement of the symmetric two-block GKPW bound. |
| `AsymptoticRecords.lean` | `calibratedProfile`, `calibratedRoot`, `muStar`, `muStar_le_calibratedProfile`, `pikhurkoRoot`, `muPikhurko`, `muStar_lt_pikhurko`, `muStar_lt_gkpw`, `muStar_2_lt` .. `muStar_6_lt`, `turanDensity_le_muStar`, `turanRatio_le_muStar`, `eventually_turanRatio_lt_gkpw`, `growing_shift_turan_bound` | Global variational optimality of `muStar ρ`, strict dominance over Pikhurko (2025) and GKPW (2026) for all $\rho \ge 2$, rational bounds for $2 \le \rho \le 6$, and growing-shift exponent sharpening in the Liu–Pikhurko Theorem 2(ii) regime. |
| `CoveringCodeApplications.lean` | `IsAsymmetricCoveringCode`, `minAsymmetricCoveringCodeSize`, `minAsymmetricCoveringCodeSize_le_band_sum`, `asymmetricCoveringCode_le_muStar`, `asymmetricCoveringCode_rho2_le`, `asymmetricCoveringCode_rho3_le`, `IsInsertionCoveringCode`, `minInsertionCoveringCodeSize`, `minInsertionCoveringCodeSize_le_turanNumber`, `insertionCoveringDensity_lt_muStar` | Hoeffding-band Turán transfer to binary asymmetric covering codes $K^+(n, \rho)$ and symmetric permutation blow-up transfer to $(r + \rho, r)$-insertion covering codes. |
| `Statement.lean` / `Solution.lean` | `CalibratedOddShiftTuranImprovement`, `CalibratedUniversalAsymptoticTuranDominance`, `CalibratedGrowingShiftTuranSharpening`, `CalibratedCoveringCodeRecords`, `ScaledFixedShiftTuranLimitQuestion` | `@[open_question]` records for the four settled theorem families and one open problem on the existence of normalized fixed-shift hypergraph Turán density limits. |

## Verification

All modules compile under Lean `v4.35.0` with `set_option autoImplicit false`, zero `sorry`, zero custom axioms, and zero `native_decide` (`propext`, `Classical.choice`, `Quot.sound` only).

## References

1. Jun Gao, Peiru Kuang, Oleg Pikhurko, and Yan Wang, *An improved bound on the minimum size of Turán $(r + 1, r)$-systems*, `arXiv:2608.23967v1` (25 August 2026), <https://arxiv.org/abs/2608.23967>.
2. Oleg Pikhurko, *Constructions of Turán systems that are tight up to a multiplicative constant*, Advances in Mathematics **464** (2025), 110148, <https://arxiv.org/abs/2406.07443>.
3. Xizhi Liu and Oleg Pikhurko, *A note on the minimum size of Turán systems*, Electronic Journal of Combinatorics **33**(1) (2026), #P1.4, <https://arxiv.org/abs/2501.15457>.
4. Dominique de Caen, *Extension of a theorem of Moon and Moser on complete subgraphs*, Ars Combinatoria **16** (1983), 5–10.
5. Joshua N. Cooper, Robert B. Ellis, and Andrew B. Kahng, *Asymmetric binary covering codes*, Journal of Combinatorial Theory, Series A **100**(2) (2002), 232–249, <https://arxiv.org/abs/math/0309081>.
6. Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii, *New bounds for the optimal density of covering single-insertion codes via the Turán density*, IEEE Transactions on Information Theory **71**(6) (2025), 4260–4266, <https://arxiv.org/abs/2409.06425>.
7. Andreas Lenz, Cyrus Rashtchian, Paul H. Siegel, and Eitan Yaakobi, *Covering codes using insertions or deletions*, IEEE Transactions on Information Theory **67**(6) (2021), 3376–3388.
8. Gyula Katona, Tibor Nemetz, and Miklós Simonovits, *On a problem of Turán in the theory of graphs*, Matematikai Lapok **15** (1964), 228–238.


## Open Question (Prose)

The unproved open frontier definition `ScaledFixedShiftTuranLimitQuestion` from legacy `Questions.lean` (whether `lim_{r → ∞} C(r + ρ, ρ) * t(r + ρ, r)` exists for every fixed `ρ ≥ 2`) is omitted from `Statement.lean` and retained here as prose.
