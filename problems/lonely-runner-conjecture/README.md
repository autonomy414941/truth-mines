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
  - Inductive speed-sum & relation-rank bounds (`Perarnau-Serra Problem 5`): Malikiosis-Santos-Schymura (`arXiv:2411.06903v2`) proved `sum v_i <= C(k+1, 2)^(k-1)`; Allikvere (`arXiv:2609.02604v2`) obtained `(k+1)! k! / 2^k`; Peng (`doi:10.5281/zenodo.24372259` v2) formalized in Lean 4 that `ML(v) <= 1/(k+1)` forces `>= k/2 - 100 k / log k` independent relations of Euclidean norm `O(sqrt(k) (log k)^2)`, with a partially-hypothesized reduction to `log ||v||_2 <= (3/4) k log k + O(k log log k)` under lower-dimensional LRC.
  - Linearly bounded speeds `[1, 2k]` (`Tao 2018`; `Perarnau-Serra Problem 6`): `max V <= 1.9 k` and `[1, 2k+2]` when `2k+1` or `2k+3` is prime (`silverdavi/lonely-runner`); `k <= 126` (`doi:10.5281/zenodo.24189338`); `[1, (2 + eps) k]` for `k >= k_0` (`arXiv:2612.20846v1` Peng; `doi:10.5281/zenodo.25114713` Wu-Peng; `PALOMAR-2026-12-15-000071` Dumitru-Nacu); unformalized numerical-certificate report claiming `2.00005 N` (`doi:10.5281/zenodo.25183000` Ren).
  - Universal loneliness gap (`Perarnau-Serra Problem 2`): `ML(V) > (1 + c) / (2k)` (`arXiv:2610.23790v1` Hu-Jing; `g > 2^(-117)` and `sparse ML > 1.19018 / (2k)` when `#{(u,v) : u < v, v/gcd(u,v) <= 64k} <= k^2 / 64` in Lean 4, `doi:10.5281/zenodo.24852175` Uyar; unformalized `0.504 / k` claim in `doi:10.5281/zenodo.25183000`).
  - Sum-free & dissociated sets (`TruthMines/LonelyRunnerSpectralGap/Questions.lean`): Both `BarelyLonelySumFreeConjectureFrom8Speeds` (`arXiv:2610.40694v3` Conjecture 1.20, open in `google-deepmind/formal-conjectures#9796`; even beating `(1 + 2^(-117)) / (2k)` or proving classical LRC `ML(V) >= 1/(k+1)` for sum-free sets is open for general `k`, while `k = 7` in `arXiv:2610.40694v3` Supplement C required `14.77M` 4-row normal vectors) and `UniformPositiveLonelinessForDissociatedSpeeds` (`arXiv:2610.40694v3` Question 21.1, linked to Lopez-Ross / Ramsey 1995 Bohr-cluster open problem) have zero external solutions.

## Verified Findings & Ruled-Out Routes

1. **Asymptotic `k^(2k)` Barrier for KZ Flag & Higher-Codimension Fourier Box Bounds (`Problem 5`)**:
   - `[computation]` + `[argument]` Allikvere's KZ ratio condition `min_i (c_{i+1} / c_i) > 4/3` fails for all `k >= 26`. Full Hermite-constant KZ block inequalities admit a feasible dyadic cascade with `(prod t_i)^(-1/2) = Omega(C^(-k) k^(2k))`. Iterating `arXiv:2610.40694v3` Theorem 19.1 on `(s + 1)`-dimensional subtori collapses at `s = 3` (`||b_j||_2^2 >= 1/3`).

2. **Two-Reflection Threshold & Prime-Offset Orbit Growth on `[1, 2k]` (`Problem 6`)**:
   - `[argument]` `arXiv:2612.20846v1` Lemma 5.1 requires `N > 128!` and `M = K! ~ (10^58)!`. At `c = 3` (`D = 2k + 5` prime), valid doubling-orbit profiles grow exponentially (`884` at `k = 18`).

3. **BNV Dyadic-Grid Conjecture (`arXiv:2211.08749` Conj. 3; `Perarnau-Serra` Conj. 30)**:
   - `[argument]` Proved unconditionally for all non-tight sets and all `(k+1)`-unmultiplied sets, reducing Conjecture 30 to LRC plus absence of `(k+1)`-multiplied primitive tight instances with purely odd-prime lonely-time denominators.

4. **Triangle-Free Graph Construction `ML -> 0`, First-Harmonic Spectral Barrier & Modular-Spike Obstruction on Sum-Free Sets (`Conjecture 1.20`)**:
   - `[argument]` For any triangle-free graph `G = ([N], E)` with chromatic number `chi(G) > M`, the base-4 edge-difference set `V_G = {4^b - 4^a : {a, b} in E, a < b}` is strictly sum-free (`(V_G + V_G) cap V_G = empty`, including `2x != z`), yet `M`-binning `{4^a t mod 1}` forces a monochromatic edge, proving `ML(V_G) <= 1 / chi(G) = O(k^(-1/3) sqrt(log k)) -> 0` (via Kim's triangle-free graphs with `k = |E|`, respecting `chi(G) <= sqrt(2k) + 1 << k`).
   - `[argument]` Plugging `d`-regular triangle-free pseudorandom graphs (`lambda_min(A_G) >= -C sqrt(d)`, `d = Theta(N^(1/3))`, `k = Theta(N^(4/3))`) into `V_G` proves `-sum_{v in V_G} cos(2 pi v t) <= (|lambda_min| / 2) N = O(k^(7/8)) = o(k)` for ALL `t in R`. Thus **no** probability measure `mu` on `T` can achieve uniform linear first-harmonic repulsion `-(1/k) sum_{v in V} hat(mu)(v) >= c > 0` across all sum-free sets.
   - `[computation]` + `[argument]` Tested the non-LP full Riesz weight `W_1(t) = prod_{j=1}^k (1 - cos(2 pi v_j t))` (`R(V, 1) = E_{W_1}[sum 1_{B_{1/k}}(v_m t)]`): while `R(V, 1) < 1` holds for all `k = 5` distinct-pair sum-free sets in `[1, 28]` (`max R = 0.9520`) and random/greedy sets up to `k = 31`, an exact standard sum-free modular-resonance counterexample at `k = 81` (`V = {3} U S` with `40` even and `40` odd elements `== 1 mod 3` in `[502, 1700]` without difference `3`, verified by exact quadrature `M = 200,003 > 2 sum V`) concentrates a `(3/2)^80` spike at `t = 1/3` inside `B_{1/81}(3)`, forcing `R(V, 1) = 1.000000 >= 1` and ruling out unweighted `W_1(t)` alone (even though `t = 1/6` gives `||v / 6|| >= 1/6`).

5. **Frequency-Sum Conservation Barrier for Multi-Scale Refutations of `Question 21.1` (`NoOddSignedRelation` & `IsDissociated`)**:
   - `[argument]` In prime/2-adic odd-multiple cascades `V = {L_K} U bigsqcup_r Q_r {1, 3, ..., 2 M_r - 1}`, enforcing `NoOddSignedRelation` across decoupled scales forces `Q_{r+1} > sum_{u in S_{<= r}} u >= M_r max S_{<= r}`, guaranteeing that every surviving interval of scale `r` (width `~ 1 / max S_{<= r}`) contains `>= M_r / 2 >= 1` full periods of `Q_{r+1}` (preserving `ML >= 1/4` by nested closed intervals), whereas coupling scales modulo an odd prime `P_1 nmid L_K` leaves the global witness `t* = a* / (2 P_1)` (`||v t*|| >= (P_1 - 1)/(2 P_1)`). Also confirmed via `arXiv:2610.40694v3` Theorem 1.19(b) that `{-1,0,1}^k`-supported polynomials cannot beat `(1/pi) arctan(k^(-1/2))` even under full `IsDissociated` (where second harmonics `2 v_j = v_a` vs `v_a + v_b` cancel in sign).

## Next Concrete Attack Routes

1. **Modular-Split + Damped Riesz / Two-Radius Bound for Sum-Free Speeds (`Conjecture 1.20` / Classical LRC for Sum-Free Sets)**:
   - Combine Uyar/Hu-Jing's `SparsePairs` two-radius bound (`ML(V) > 1.19018 / (2k)` whenever `#closePairs <= k^2 / 64`) with a direct sum-free structural argument in the complementary `DensePairs` regime (`#{(u, v) : u < v, v / gcd(u, v) <= 64 k} > k^2 / 64`): unlike general sets (which require Green-Walker's `2^(-117)` tower because `[1, k]` has `ML = 1/(k+1)`), check whether sum-freeness `(V + V) cap V = empty` forces any dense-pair cluster (or Green-Walker fiber `d * [1, M]`) to have density `<= 1/2` and avoid small multiples, yielding a human-scale constant `c_0 > 0` (`ML(V) >= (1 + c_0) / (2k)` or `>= 1/(k+1)`) across all sum-free sets without the `110`-file `2^(-117)` machinery.
2. **Martingale / Peres-Schlag Slicing for `Question 21.1` (`UniformPositiveLonelinessForDissociatedSpeeds`)**:
   - Test whether Pisier's proportional quasi-independence / Sidon characterization bounds the effective degrees of freedom of `IsDissociated` speeds inside a single dyadic interval `[x, 2x)` (`|[x, 2x) cap V|` can reach `log_2 x`, e.g. `{2^m + 2^j}`, yet `{2^m + 2^j}` acts as a shifted lacunary sequence!), allowing Peres-Schlag dyadic-interval filtration after factoring out the common cluster anchor `2^m`.
