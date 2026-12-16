# Classical Wills–Goddyn Lonely Runner Conjecture

Status: open
Branch: lonely-runner-conjecture

## Target

Classical Wills–Goddyn Lonely Runner Conjecture (Wills 1967; Cusick 1973; Goddyn 1998):
for every `k >= 1` and every `k` distinct positive integer speeds `0 < v_1 < ... < v_k`
(`N = k + 1` total runners including stationary runner `0`), does there exist `t in R` such that
`distInt (t * v_i) >= 1 / (k + 1)` for all `1 <= i <= k`?

## Prior-Art Frontier Audit (2026-12-16)

- `[computation]` Audited latest literature, registries (arXiv, Palomar, Zenodo, Hexagon, Formal Conjectures), and repository modules:
  - Runner count: `N <= 15` (`k <= 14`) on arXiv (`arXiv:2609.02604v2`, Allikvere); `N <= 19` (`k <= 18`) in unrefereed Zenodo/GitHub releases (`doi:10.5281/zenodo.24641893`, `doi:10.5281/zenodo.24822931`, `silverdavi/lonely-runner`, unconditional Lean 4 through `k <= 7` and parameterized assembly conditional on `H5` for `8 <= k <= 18`). `N >= 20` (`k >= 19`) is open (`LonelyRunnerConjectureFrom16Runners` covers `k >= 15`).
  - Bounded-defect / tight modifications of `{1, ..., N - 1}` (`Perarnau-Serra Problem 1`; `arXiv:2608.13599v3` Zhang Questions 8.1-8.4): **RULED OUT AS PRIOR ART** — Peng (`doi:10.5281/zenodo.24363090`, Lean 4, `0 sorry`) already settled Zhang's fixed-`r` polynomial speed bound (Question 8.2), deletion strictness (Question 8.4), and `1 in R` (`N >= 4r`); Alvarez (`PALOMAR-2026-12-13-000014`, `Gusanidas/lonely-runner-classification` v2, Lean 4) already proved LRC and exact Goddyn-Wong partner classification for all `r`-replacements up to linear edit fraction `29 r <= N`. Do not re-formalize fixed-`r` or small-fraction modifications of `[N - 1]`.
  - Inductive speed-sum & relation-rank bounds (`Perarnau-Serra Problem 5`): Malikiosis-Santos-Schymura (`arXiv:2411.06903v2`) proved `sum v_i <= C(k+1, 2)^(k-1)`; Allikvere (`arXiv:2609.02604v2`) obtained `(k+1)! k! / 2^k`; Peng (`doi:10.5281/zenodo.24372259` v2) formalized in Lean 4 that `ML(v) <= 1/(k+1)` forces `>= k/2 - 100 k / log k` independent relations of Euclidean norm `O(sqrt(k) (log k)^2)`, and gave a prose + partially-hypothesized Lean reduction to `log ||v||_2 <= (3/4) k log k + O(k log log k)` assuming lower-dimensional LRC.
  - Linearly bounded speeds `[1, 2k]` (`Tao 2018`; `Perarnau-Serra Problem 6`): `max V <= 1.9 k` and `[1, 2k+2]` when `2k+1` or `2k+3` is prime (`silverdavi/lonely-runner`); `k <= 126` (`doi:10.5281/zenodo.24189338`); `[1, (2 + eps) k]` for `k >= k_0` (`arXiv:2612.20846v1` Peng; `doi:10.5281/zenodo.25114713` Wu-Peng; `PALOMAR-2026-12-15-000071` Dumitru-Nacu); unformalized numerical-certificate report claiming `2.00005 N` (`doi:10.5281/zenodo.25183000` Ren).
  - Universal loneliness gap (`Perarnau-Serra Problem 2`): `ML(V) > (1 + c) / (2k)` (`arXiv:2610.23790v1` Hu-Jing; `g > 2^(-117)` in Lean 4, `doi:10.5281/zenodo.24852175` Uyar; unformalized `0.504 / k` claim in `doi:10.5281/zenodo.25183000`).
  - Short-relation-free, sum-free & dissociated sets: Yu (`doi:10.5281/zenodo.24811992`, unformalized) proved `ML(V) >= 1/k` absent `<= 3`-speed relations with coefficients `|c_i| <= 100 k^2` (does NOT cover sum-free sets, which allow `2a = b` and `a + b = 2c`). Both `BarelyLonelySumFreeConjectureFrom8Speeds` (`arXiv:2610.40694v3` Conjecture 1.20, also open in `google-deepmind/formal-conjectures#9796`; even beating `(1 + c) / (2k)` or proving classical LRC `ML(V) >= 1/(k+1)` for sum-free sets is completely open!) and `UniformPositiveLonelinessForDissociatedSpeeds` (`arXiv:2610.40694v3` Question 21.1, linked to the Lopez-Ross / Ramsey-Wells Bohr-density open problem for quasi-independent Sidon sets) have **zero** external solutions or preprints.

## Verified Findings & Ruled-Out Routes

1. **Asymptotic `k^(2k)` Barrier for KZ Flag & Higher-Codimension Fourier Box Bounds (`Problem 5`)**:
   - `[computation]` + `[argument]` Allikvere's KZ ratio condition `min_i (c_{i+1} / c_i) > 4/3` fails for all `k >= 26`. Full Hermite-constant KZ block inequalities admit a feasible dyadic cascade (`sum m / 2^m = 2`) with `(prod t_i)^(-1/2) = Omega(C^(-k) k^(2k))`.
   - `[argument]` Iterating `arXiv:2610.40694v3` Theorem 19.1 on `(s + 1)`-dimensional subtori hits a covering-radius wall at `s = 3` because short dual relations `||m||_2 = sqrt(3)` force primal lifts `||b_j||_2^2 >= 1/3`.

2. **Two-Reflection Threshold & Prime-Offset Orbit Growth on `[1, 2k]` (`Problem 6`)**:
   - `[argument]` `arXiv:2612.20846v1` Lemma 5.1 requires `N > 128!` and `M = K! ~ (10^58)!`, ruling out direct threshold tightening to `k <= 126`. At `c = 3` (`D = 2k + 5` prime), valid doubling-orbit profiles still grow exponentially (`884` at `k = 18`).

3. **BNV Dyadic-Grid Conjecture (`arXiv:2211.08749` Conj. 3; `Perarnau-Serra` Conj. 30)**:
   - `[argument]` Proved unconditionally for all non-tight sets and all `(k+1)`-unmultiplied sets, reducing Conjecture 30 strictly to LRC plus absence of primitive tight instances containing a multiple of `k + 1` with purely non-dyadic odd-prime lonely-time denominators.

4. **Sum-Free Energy-Riesz Dichotomy & LP-Duality Obstruction (`TruthMines/LonelyRunnerSpectralGap/Questions.lean` `BarelyLonelySumFreeConjectureFrom8Speeds`, `arXiv:2610.40694v3` Conj. 1.20)**:
   - `[computation]` Exact enumeration of distinct-pair sum-free sets shows `min ML(V) = 1/4` (`k = 4`, `{1,2,6,11}`), `2/9 ~= 0.2222 > 1/5` (`k = 5`, `{1,3,7,12,17}` on `[1,22]`), and `7/34 ~= 0.2059 > 1/6` (`k = 6`, `{1,4,9,11,17,23}` on `[1,24]`); 1D greedy minimax up to `k = 60` shows `ML(V) -> 0` (`0.0483` at `k = 60`) while `k * ML(V)` grows monotonically (`1.00 -> 1.55 -> 2.90`, scaling as `Theta(sqrt(k))`). By contrast, bitwise-exact greedy minimax on dissociated sets plateaus above `0.224` (`k = 10`, `{1,2,6,11,24,55,100,238,448,890}`) because dense subset-sum saturation forces exponential growth where Peres-Schlag / Yi-Gill-Kim-Bu Proposition 21.2 enforces a uniform positive floor.
   - `[argument]` + `[computation]` Single-polynomial symmetric Fourier LPs on `T^k` (`arXiv:2610.40694v3` Corollary 18.6, stalling below `1/8` at `k = 5`) fail because pointwise `hat(Psi)(m) >= 0` outside `{+-(e_a + e_b - e_c)}` dualizes to positive-definite measures `nu` on `T^k` whose Fourier support violates **sublattice closure** `L = v^perp <= Z^k`. Weighting instead by the adaptive nonnegative energy density `W_V(t) = |F_V(t)|^2 (k - Re F_V(t)) >= 0` (which satisfies `int W_V dt = k^2 - |V cap 2V| >= k^2 - k + 1` for distinct-pair sum-free `V` and subtracts `>= a_1 E(V)` on the first harmonic!) drives the expected bad-runner count at `delta = 1/k` strictly below `1` on high-additive-energy sum-free sets (`0.666` at `k = 8`, `0.536` at `k = 16` on `[k..2k-1]`), leaving only low-additive-energy sum-free sets (`E(V) << k^3`).

## Next Concrete Attack Routes

1. **Close the Additive-Energy vs. Riesz/Bohr Dichotomy for Sum-Free Speed Sets (`BarelyLonelySumFreeConjectureFrom8Speeds` / Classical LRC `ML(V) >= 1/(k+1)` or super-`(1/2k)` gap `ML(V) >= c / k` with `c > 1/2` or `omega(1)/k` for sum-free sets)**:
   - Currently **no** bound better than the generic `(1 + 2^(-117)) / (2k)` is known in the literature for sum-free sets (`k >= 19`). Combine the `W_V(t) = |F_V(t)|^2 (k - Re F_V(t))` high-energy estimate (controlling `r >= 2` harmonics `r v_j = v_a - v_b + v_c` via `|{r v_j in V + V - V}|` / multiplicative-additive energy) with Balog-Szemeredi-Gowers + Riesz-product / Bohr-overlap bounds in the low-energy regime to establish an unconditional all-`k` theorem on sum-free speeds (targeting `ML(V) >= 1/k`, `ML(V) >= 1/(k+1)`, or the first asymptotic `omega(1/k)` / large-constant `c/k` loneliness lower bound for sum-free sets).
2. **Dissociated Torus Covering vs. Uniform Floor (`UniformPositiveLonelinessForDissociatedSpeeds`, Question 21.1)**:
   - Via the exact lattice duality `1/2 - ML(T_Lambda) = dist_infty((1/2,...,1/2), Lambda^#)` for saturated sublattices `Lambda <= Z^k` satisfying `lambda_1^(infty)(Lambda) >= 2`, test whether hierarchical multi-block clusters (having unbounded dyadic block density `|[x, 2x) cap V| -> infinity` as required by Corollary 21.3(b)) can push `ML < 1/6` or whether dyadic martingale / Banaszczyk-type slicing proves an unconditional positive floor `c > 0` (resolving Question 21.1 and Bohr non-density of quasi-independent sets).
