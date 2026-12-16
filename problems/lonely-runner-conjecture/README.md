# Classical Wills–Goddyn Lonely Runner Conjecture

Status: open
Branch: lonely-runner-conjecture

## Target

Classical Wills–Goddyn Lonely Runner Conjecture (Wills 1967; Cusick 1973; Goddyn 1998):
for every `k >= 1` and every `k` distinct positive integer speeds `0 < v_1 < ... < v_k`
(`k + 1` total runners including stationary runner `0`), does there exist `t in R` such that
`distInt (t * v_i) >= 1 / (k + 1)` for all `1 <= i <= k`?

## Prior-Art Frontier Audit (2026-12-16)

- `[computation]` Audited latest literature and formalizations across classical LRC sub-directions:
  - Runner count: `N <= 15` (`k <= 14`) on arXiv (`arXiv:2609.02604v2`, Allikvere); `N <= 19` (`k <= 18`) in unrefereed Zenodo/GitHub releases (`doi:10.5281/zenodo.24641893`, `doi:10.5281/zenodo.24822931`, `silverdavi/lonely-runner` `main` and `k18`, pure Lean 4 kernel through `k <= 7` and parameterized assembly conditional on `H5` for `k <= 18`). `N >= 20` (`k >= 19`) is open.
  - Inductive finite-checking bounds (`Perarnau-Serra 2025 Problem 5`): Malikiosis-Santos-Schymura (`arXiv:2411.06903v2`, `Forum Math. Sigma 2025`) proved `sum v_i <= C(k+1, 2)^(k-1) ~ (k^2 / 2)^k`; Allikvere (`arXiv:2609.02604v2`, Theorem 3.6 and Remark 3.7) obtained `sum v_i < (k+1)! k! / 2^k` via Minkowski's second theorem and a KZ Gram-Schmidt flag bound when `c_{i+1} / c_i > 4/3`.
  - Universal loneliness gap (`Perarnau-Serra 2025 Problem 2`): Hu-Jing (`arXiv:2610.23790v1`) proved `ML(V) > (1 + c) / (2k)`; Uyar (`doi:10.5281/zenodo.24852175`, `aliuyar1234/verified-math-bounds/161-lonely-runner-gap`, 119 Lean 4 files) machine-checked `g(V) > 2^(-117)` and `2k * ML(V) - 1 > 1 / (2^117 - 1)`.
  - Linearly bounded speeds `[1, 2k]` (`Tao 2018`; `Perarnau-Serra 2025 Problem 6`): `v_k <= 1.9 k` for all `k` and `[1, 2k+2]` when `2k+1` or `2k+3` is prime (`silverdavi/lonely-runner` `BoundedLRC.lean`, `BoundedBeyond2K.lean`); `k <= 126` via hitting-set certificates (`doi:10.5281/zenodo.24189338`); `[1, (2 + eps) k]` for `k >= k_0` with astronomical/ineffective `k_0` (`arXiv:2612.20846v1` Peng; `hexagon:2612.01658v1` / `bogdan27182/lr-2n` Dumitru-Nacu). Unconditional `[1, 2k]` for all `k` remains open from `k = 129`.
  - Modifications of `[k]` & tight instances (`Perarnau-Serra Problem 1`; `arXiv:2608.13599v3` Zhang): Silver (`doi:10.5281/zenodo.24641893` `THEOREMS.md` Theorems B-D) formalized `DeletionLRC.lean` (Zhang Q8.4) in Lean 4 and gave prose+C-census proofs of arbitrary 2-modifications, `O(k log k)` tight 2-modifications (Q8.2 for `|R|=2`), and Q8.1 up to `k <= 510,509 = 17# - 1`.
  - Short relations, sum-free & dissociated sets (`arXiv:2610.40694v3` Yi-Gill-Kim-Bu; `TruthMines/LonelyRunnerSpectralGap`): `Questions.lean` declares three open frontiers: `LonelyRunnerConjectureFrom16Runners`, `UniformPositiveLonelinessForDissociatedSpeeds` (Question 21.1), and `BarelyLonelySumFreeConjectureFrom8Speeds` (Conjecture 1.20, `k >= 8`; note that even classical LRC `ML(V) >= 1/(k+1)` for sum-free sets is open for general `k`).

## Verified Findings & Ruled-Out Routes

1. **Asymptotic `k^(2k)` Barrier for KZ Flag & Higher-Codimension Fourier Box Bounds (`Problem 5`)**:
   - `[computation]` + `[argument]` Allikvere's KZ ratio condition `min_i (c_{i+1} / c_i) > 4/3` fails for all `k >= 26` (`1.333531` at `k = 25`, `1.157686` at `k = 50`). Under pairwise `t_{i+1} >= (3/4) t_i` alone, `t_i = B_{k-1} (3/4)^(i-1)` degrades to `exp(Theta(k^2))`; under full KZ/Minkowski Hermite-constant block inequalities `prod_{i=a}^b t_i >= (t_a / gamma_{b-a+1})^(b-a+1)`, a multi-scale dyadic cascade (`L/2, L/4, ...` with `sum m / 2^m = 2`) proves worst-case `(prod t_i)^(-1/2) = Omega(C^(-k) k^(2k))`, matching a proved backward block-extraction upper bound.
   - `[argument]` Iterating `arXiv:2610.40694v3` Theorem 19.1 (Fourier second-moment box bound) on `(s + 1)`-dimensional subtori `T_{s+1}` annihilated by `Lambda^* cap span(b_1, ..., b_s)^perp` (choosing `<m^(j), b_j> != 0` to force independent dual relations) hits a sharp covering-radius wall: short relations `||m^(j)||_2 = O(1)` (e.g. `sqrt(3)`) force `t_j = ||b_j||_2^2 >= 1 / ||m^(j)||_2^2 >= 1/3` by Cauchy-Schwarz, so by `s = 3` the rounding radius `eps_s = (1/2) sqrt(t_1 + ... + t_s)` exceeds `1/2 - 1/(k+1)` and collapses the Fourier window `h_s <= 0` (matching Kravitz's `(1, ..., k-1, k s)` example).

2. **Two-Reflection Threshold & Prime-Offset Orbit Growth on `[1, 2k]` (`Problem 6`)**:
   - `[argument]` Full audit of `arXiv:2612.20846v1` Sections 4-5 shows `Lemma 5.1` requires interval size `N >= A/8 > 128! ~ 3.85e215` and `A / s >= 10^5` (propagating to `M = K! ~ (10^58)!` in `Lemma 2.5`), ruling out direct parameter tightening down to `k <= 126`.
   - `[argument]` + `[computation]` At `c = 3` (`D = 2k + 5` prime), `blockerSet(k+1, 3, y) cap [1, 2k]` is non-empty only at `y = 1` (blocker `k+1`, shifted witness `1/(k+1)`) and `y = 4` (blocker `2k-1`, shifted witness `(2k+3)/(4(k+1))`), forcing any set escaping `a/D` and `a/D + 3/(y(k+1)D)` to satisfy `E_{0,good} = {2, k+2}` and `(c_z = 0) <=> (c_{fold(2z)} = 2)` on `U \ {2, k+2}`; however, valid `c`-profiles along doubling cycles still grow exponentially (`1, 4, 4, 16, 52, 66, 336, 884` for `k = 4, 6, 7, 9, 12, 13, 16, 18`), and for `c = 2m + 1 >= 5` blocker count `3m - 1` exceeds `|E_{0,good}| >= m + 1`.

3. **BNV Dyadic-Grid Conjecture (`arXiv:2211.08749` Conj. 3; `Perarnau-Serra 2025` Conj. 30)**:
   - `[argument]` + `[computation]` Proved unconditionally for all non-tight sets (`ML(V) > 1/(k+1)`) and all `(k+1)`-unmultiplied sets (covering all known primitive tight instances), reducing Conjecture 30 strictly to LRC plus absence of primitive tight instances containing a multiple of `k+1` whose lonely times all carry an odd prime-power denominator factor `p^e nmid (k+1) v_k`.

4. **Asymptotic Separation of Sum-Free vs. Dissociated Speeds (`arXiv:2610.40694v3` Conj. 1.20 & Question 21.1)**:
   - `[computation]` High-resolution 1D greedy minimax searches (`k <= 60`, speeds `<= 1200`, `24,000`-grid) and 2D Kronecker-projected beam searches (`k <= 25`) show that unlike dissociated sets (whose best known `ML` stays `> 0.184`), distinct-pair sum-free sets achieve `ML(V) -> 0` as `k -> infinity` (e.g. `ML ~= 0.1936 < 29/147` at `k = 8` on `{1,2,4,9,19,26,40,48}` and `ML ~= 0.0483 < 1/20` at `k = 60`), while `k * ML(V)` grows monotonically (`~1.55` at `k = 8` to `~2.90` at `k = 60`, consistent with `Theta(sqrt(k))`).
   - `[argument]` Multi-scale sum-free intervals `bigcup_{j=0}^{r-1} M_j {s+1, ..., 2s+1}` cannot push `ML` below `1/k`: geometric scales `M_j = (4s+3)^j` leave fixed point `t = 1/(4s+2)` at distance `>= 1/4`, while decoupled scales leave Lebesgue measure `~ e^(-2) > 0` uncovered at `delta = 1/k`.

## Next Concrete Attack Routes

1. **All-`k` / Large-`k` LRC and Barely-Lonely Bound (`ML(V) >= 1/k` or `1/(k+1)`) for Sum-Free Speed Sets (`Questions.lean` `BarelyLonelySumFreeConjectureFrom8Speeds`, `arXiv:2610.40694v3` Conjecture 1.20)**: neither `ML(V) >= 1/k` (`k >= 8`) nor classical LRC `ML(V) >= 1/(k+1)` (`k >= 19`) is proved for sum-free sets. Attack via additive-energy / Freiman-Ruzsa structure of sets with large Type-I/Type-II Bohr-overlap deficit combined with third-moment Fourier sum-freeness `int |f|^2 Re(f) <= k - 1` (or Pisier/Sidon subset extraction inside sum-free sets).
2. **All-`k` Bounded-Defect Modifications `|V \ [k]| <= r` & Cooperative Tight Modifications**: test whether classical LRC `ML(V) >= 1/(k+1)` (and `O_r(k log k)` tight speed bounds) can be proved in Lean 4 across all `k` for general bounded-defect modifications of `[k]`, or whether cooperative non-Goddyn-Wong tight modifications exist above `17# = 510,510`.
