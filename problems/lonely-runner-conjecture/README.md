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
  - Bounded-defect / tight modifications of `{1, ..., N - 1}` (`Perarnau-Serra Problem 1`; `arXiv:2608.13599v3` Zhang Questions 8.1-8.4): **RULED OUT AS PRIOR ART** — Peng (`doi:10.5281/zenodo.24363090`, Lean 4, `0 sorry`) settled Zhang's fixed-`r` polynomial speed bound (Question 8.2), deletion strictness (Question 8.4), and `1 in R` (`N >= 4r`); Alvarez (`PALOMAR-2026-12-13-000014`, `Gusanidas/lonely-runner-classification` v2, Lean 4) proved LRC and exact Goddyn-Wong partner classification for all `r`-replacements up to linear edit fraction `29 r <= N`.
  - Inductive speed-sum & relation-rank bounds (`Perarnau-Serra Problem 5`): Malikiosis-Santos-Schymura (`arXiv:2411.06903v2`) proved `sum v_i <= C(k+1, 2)^(k-1)`; Allikvere (`arXiv:2609.02604v2`) obtained `(k+1)! k! / 2^k`; Peng (`doi:10.5281/zenodo.24372259` v2) formalized in Lean 4 that `ML(v) <= 1/(k+1)` forces `>= k/2 - 100 k / log k` independent relations of Euclidean norm `O(sqrt(k) (log k)^2)`.
  - Linearly bounded speeds `[1, 2k]` (`Tao 2018`; `Perarnau-Serra Problem 6`): `max V <= 1.9 k` and `[1, 2k+2]` when `2k+1` or `2k+3` is prime (`silverdavi/lonely-runner`); `k <= 126` (`doi:10.5281/zenodo.24189338`); `[1, (2 + eps) k]` for `k >= k_0` (`arXiv:2612.20846v1` Peng; `doi:10.5281/zenodo.25114713` Wu-Peng; `PALOMAR-2026-12-15-000071` Dumitru-Nacu); unformalized numerical-certificate report claiming `2.00005 N` (`doi:10.5281/zenodo.25183000` Ren).
  - Universal loneliness gap (`Perarnau-Serra Problem 2`): `ML(V) > (1 + c) / (2k)` (`arXiv:2610.23790v1` Hu-Jing; `g > 2^(-117)` and `sparse ML > 1.19018 / (2k)` when `#{(u,v) : u < v, v/gcd(u,v) <= 64k} <= k^2 / 64` in Lean 4, `doi:10.5281/zenodo.24852175` Uyar; unformalized `0.504 / k` claim in `doi:10.5281/zenodo.25183000`).
  - Sum-free & dissociated sets (`TruthMines/LonelyRunnerSpectralGap`): `BarelyLonelySumFreeConjectureFrom8Speeds` (`arXiv:2610.40694v3` Conj. 1.20, open in `google-deepmind/formal-conjectures#9796`; `k = 7` required `14.77M` 4-row normal vectors) and `UniformPositiveLonelinessForDissociatedSpeeds` (`arXiv:2610.40694v3` Question 21.1) have zero external solutions; `SupercriticalWeightSurplus.lean` already formalizes `Delta W = 1 / (16 k (k - 1)^2)` (`Delta delta = Theta(k^(-7/2))`) under `NoOddSignedRelation`.

## Verified Findings & Ruled-Out Routes

1. **Asymptotic `k^(2k)` Barrier for KZ Flag & Higher-Codimension Fourier Box Bounds (`Problem 5`)**:
   - `[computation]` + `[argument]` Allikvere's KZ ratio condition `min_i (c_{i+1} / c_i) > 4/3` fails for all `k >= 26`. Full Hermite-constant KZ block inequalities admit a feasible dyadic cascade with `(prod t_i)^(-1/2) = Omega(C^(-k) k^(2k))`. Iterating `arXiv:2610.40694v3` Theorem 19.1 on `(s + 1)`-dimensional subtori collapses at `s = 3` (`||b_j||_2^2 >= 1/3`).

2. **Two-Reflection Threshold & Prime-Offset Orbit Growth on `[1, 2k]` (`Problem 6`)**:
   - `[argument]` `arXiv:2612.20846v1` Lemma 5.1 requires `N > 128!` and `M = K! ~ (10^58)!`. At `c = 3` (`D = 2k + 5` prime), valid doubling-orbit profiles grow exponentially (`884` at `k = 18`).

3. **BNV Dyadic-Grid Conjecture (`arXiv:2211.08749` Conj. 3; `Perarnau-Serra` Conj. 30)**:
   - `[argument]` Proved unconditionally for all non-tight sets and all `(k+1)`-unmultiplied sets, reducing Conjecture 30 to LRC plus absence of `(k+1)`-multiplied primitive tight instances with purely odd-prime lonely-time denominators.

4. **Triangle-Free Graph Construction `ML -> 0`, Spectral/Riesz Barriers & `DensePairs` Spike Obstruction on Sum-Free Sets (`Conjecture 1.20`)**:
   - `[argument]` For triangle-free `G = ([N], E)` with `chi(G) > M`, `V_G = {4^b - 4^a : {a, b} in E, a < b}` is strictly sum-free with `ML(V_G) <= 1 / chi(G) = O(k^(-1/3) sqrt(log k)) -> 0`, and pseudorandom `G` gives `-sum_{V_G} cos(2 pi r v t) = O(k^(7/8)) = o(k)` for every fixed harmonic `r`, ruling out linear finite-harmonic repulsion. Similarly, `int_0^1 C(t)^3 dt <= (3/4) k` does not bypass `V_G`.
   - `[computation]` + `[argument]` Unweighted `W_1(t) = prod (1 - cos(2 pi v_j t))` fails at `k = 81` (`V = {3} U S`, `40` even + `40` odd `== 1 mod 3` in `[502, 1700]`, exact `M = 200,003` quadrature gives `R(V, 1) = 1.000000` via `(3/2)^80` spike at `t = 1/3`).
   - `[argument]` Exact uncovered-measure identity `|U_delta| = E[(N_delta - 1)_+] - (2 delta k - 1)`: `SparsePairs` gives `|U_{1/(2k)}| > 0.066830` hence `ML > (1+c)/(2k)`, but under `DensePairs` (`V subseteq [1, 64k]`) a spike `N_{1/(2k)} = k` on `[-1/(2k v_max), 1/(2k v_max)]` absorbs `Omega(1)` pairwise overlaps at `O(1/k)` cost in `E[N_{1/(2k)} - 1]`, and sum-freeness alone does not bypass Green-Walker for density-`1/64` subsets of `[1, 64k]`.
   - `[computation]` Simulated annealing for `k = 8` distinct-pair sum-free sets in `[1, 60]` found `min ML ~= 0.2000` (`k * ML ~= 1.60`). For `k in {10, 20, 40}`, odd, upper-half `[k+1, 2k]`, and greedy sum-free sets in `[1, 10k]` all gave `|U_{1/(2k)}| >= 0.249` and `|U_{1.1/(2k)}| >= 0.219`.

5. **Barriers on `Question 21.1` (`NoOddSignedRelation` & `IsDissociated`)**:
   - `[argument]` Multi-scale odd-multiple cascades preserve `ML >= 1/4` by nested intervals (`Q_{r+1} > sum S_{<= r}`). Any dissociated graph-difference encoding `V_G = {f(b) - f(a) : {a, b} in E}` forces `G` to be a forest (`chi(G) <= 2`). By `arXiv:2610.40694v3` Thm 1.19(b), `{-1, 0, 1}^k`-supported polynomials cannot beat `(1/pi) arctan(k^(-1/2))` even under full `IsDissociated`.
   - `[computation]` Greedy-min-`ML` dissociated search at `k = 12` in `[1, 50000]` gave `ML ~= 0.2982`.

## Next Concrete Attack Routes

1. **Non-`{-1,0,1}^k` / Dyadic-Cluster Analysis for `Question 21.1` (`UniformPositiveLonelinessForDissociatedSpeeds`)**:
   - Investigate whether `IsDissociated` + `2`-adic chain / Peres-Schlag dyadic-cluster decomposition can separate shifted-lacunary clusters (`{2^m + 2^j}`) or whether an explicit non-difference dissociated construction can push `ML` below `0.1` for `k >= 30`.
2. **Classical LRC & Sum-Free `Conjecture 1.20`**:
   - Look for structural reductions beyond Green-Walker / `{-1,0,1}^k` LP on `LonelyRunnerConjectureFrom16Runners` or `BarelyLonelySumFreeConjectureFrom8Speeds`.
- `[argument]` Any set `V subseteq [2^r, 2^(r+1))` trivially satisfies `ML(V) >= 1/3` at `t = 1 / (3 * 2^r)` (`v * t in [1/3, 2/3)`).
- `[computation]` Disjoint-bit shifted-power-of-2 multi-cluster dissociated set (`k = 15`) gave `ML ~= 0.2598`, and 1-per-dyadic random set (`k = 20`) gave `ML ~= 0.1862`.
