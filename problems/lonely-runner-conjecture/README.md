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
  - Runner count: `N <= 15` (`k <= 14`) on arXiv (`arXiv:2609.02604v2`, Allikvere); `N <= 19` (`k <= 18`) in unrefereed Zenodo/GitHub releases (`doi:10.5281/zenodo.24641893`, `doi:10.5281/zenodo.24822931`, `silverdavi/lonely-runner` `main` and `k18` branches, pure Lean 4 kernel through `k <= 7` and parameterized prime-sieve assembly conditional on level-1 cover completeness `H5` for `k <= 18`). `N >= 20` (`k >= 19`) is open.
  - Inductive finite-checking bounds (`Perarnau-Serra 2025 Problem 5`): Malikiosis-Santos-Schymura (`arXiv:2411.06903v2`, `Forum Math. Sigma 2025`) proved `sum v_i <= C(k+1, 2)^(k-1) ~ (k^2 / 2)^k`; Allikvere (`arXiv:2609.02604v2`, Theorem 3.6 and Remark 3.7) obtained `sum v_i < (k+1)! k! / 2^k` via Minkowski's second theorem and a Korkine-Zolotarev Gram-Schmidt flag bound when `c_{i+1} / c_i > 4/3`.
  - Linearly bounded speeds `[1, 2k]` (`Tao 2018`; `Perarnau-Serra 2025 Problem 6`): `v_k <= 1.9 k` for all `k` and `[1, 2k+2]` when `2k+1` or `2k+3` is prime (`silverdavi/lonely-runner` `BoundedLRC.lean`, `BoundedBeyond2K.lean` Theorem 1.4); `k <= 126` via finite hitting-set certificates (`doi:10.5281/zenodo.24189338`, `ElVec1o/lonely-runner-covering`); `[1, (2 + eps) k]` for `k >= k_0` with ineffective/astronomical `k_0` (`arXiv:2612.20846v1` Peng; `hexagon:2612.01658v1` / `bogdan27182/lr-2n` Dumitru-Nacu). Unconditional `[1, 2k]` for all `k` remains open (starting at `k = 129`, where `259` and `261` are composite while `263 = 2k + 5` is prime).
  - Timely LRC (`arXiv:2111.13688` Rifford; `Perarnau-Serra Problem 8`): `N_5 = 2`, `N_6 = 2`, and covering at infinity already formalized in Lean 4 (`doi:10.5281/zenodo.25022471`, `doi:10.5281/zenodo.25073907`, `doi:10.5281/zenodo.24953580`, Bonfioli).
  - Short relations, sum-free & dissociated sets (`arXiv:2610.40694v3` Yi-Gill-Kim-Bu; `TruthMines/LonelyRunnerSpectralGap`): `LonelyRunnerSpectralGap` settles `k = 8` (`<= 1/9`) and `k = 10` (`<= 1/10`) odd signed relations and `Theta(k^-3)` Riesz-weight surplus, leaving `LonelyRunnerConjectureFrom16Runners`, `UniformPositiveLonelinessForDissociatedSpeeds` (Question 21.1), and `BarelyLonelySumFreeConjectureFrom8Speeds` (Conjecture 1.20, `k >= 8`) open.

## Verified Findings & Ruled-Out Routes

1. **Asymptotic `n^(2n)` Barrier for Pure KZ / Gram-Schmidt Flag Bounds (`Perarnau-Serra Problem 5`)**:
   - `[computation]` Allikvere's KZ ratio condition `min_i (c_{i+1} / c_i) > 4/3` holds only for `k <= 25` (`1.333531` at `k = 25`, failing for all `k >= 26`, e.g. `1.157686` at `k = 50`, and converging to `1` as `k -> infinity`). Although the unconstrained diagonal product `(prod_{r=1}^{k-1} c_r)^(-1/2)` scales as `Theta(1)^k k^(3k/2)`, under pairwise LLL constraints `t_{i+1} >= (3/4) t_i` alone the single geometric block `t_i = B_{k-1} (3/4)^(i-1)` is feasible and degrades to `exp(Theta(k^2))`.
   - `[argument]` Upgrading pairwise `3/4` decay to full Korkine-Zolotarev / Minkowski Hermite-constant block inequalities `prod_{i=a}^b t_i >= (t_a / gamma_{b-a+1})^(b-a+1)` across all sub-blocks `1 <= a <= b <= k - 1` still admits a feasible multi-scale dyadic cascade adversary (`L/2, L/4, L/8, ...` steps with `X_m ~ B_L / L^m`, using `sum_{m>=1} m / 2^m = 2`) whose inverse root product is `Omega(C^(-k) k^(2k))`, matching a proved backward block-extraction upper bound `O(k^(2k + o(k)))`. Consequence: breaking the `k^(2k)` speed-sum asymptotic scale of `MSS 2025` requires sharpening the subspace separation lower bounds `B_r` themselves (e.g., coupling primal lattice rounding with multiple independent short dual relations beyond `arXiv:2610.40694v3` Theorem 19.1), not better covolume minimization on `{B_r}` alone.

2. **Prime-Offset Doubling Orbits vs. Prime Gaps on `[1, 2k]` (`Perarnau-Serra Problem 6`)**:
   - `[argument]` + `[computation]` For prime modulus `D = 2(k + 1) + c` on `V subseteq [1, 2k]`: at `c = 3` (`D = 2k + 5` prime), `blockerSet(k + 1, 3, y) cap [1, 2k]` is non-empty solely at `y = 1` (unique blocker `k + 1`, shifted witness `t = 1 / (k + 1)`) and `y = 4` (unique blocker `2k - 1`, shifted witness `t = (2k + 3) / (4(k + 1))`). Any `V subseteq [1, 2k]` avoiding `a / D` and `a / D + 3 / (y (k + 1) D)` is rigidly forced into `E_{0,good} = {2, k + 2}` with `1, 4, k + 1, 2k - 1 in V` and `2, k + 2, k + 3 notin V` (only `1/924` sets at `k = 6`, `1/3432` at `k = 7`, `4/48620` at `k = 9`).
   - `[computation]` + `[argument]` However, for `c = 2m + 1 >= 5`, `3m - 1` values of `y` carry blockers in `[1, 2k]` against `|E_{0,good}| >= m + 1` (`3m - 1 > m + 1` for all `m >= 2`), ruling out single-step prime-offset perturbation across general prime gaps `c`. Meanwhile, Peng's elementary two-reflection proof (`arXiv:2612.20846v1`) owes its astronomical threshold `k_0` to factorial step `M = K!` (`Lemma 2.5`) and cubic pigeonhole translates `D^3 + i(x, 2x, 4x)` (`(L + 1) sigma^3 > 27`).

3. **Bhardwaj-Narayanan-Venkataraman Dyadic-Grid Conjecture (`arXiv:2211.08749` Conj. 3; `Perarnau-Serra 2025` Conj. 30)**:
   - `[argument]` + `[computation]` Proved for every non-tight `k`-set (`ML(V) > 1 / (k + 1)`): any maximizing component `[g_a, g_b]` has rational endpoints of denominators dividing `(k + 1) v_i` and `(k + 1) v_j`, hence width `>= 1 / ((k + 1) v_k^2) >= 2 / (2^(ceil(log_2 v_k + 1)) (k + 1) v_k)`. Also holds immediately when `(k + 1) nmid v` for all `v in V` (`t = 1 / (k + 1)`), which covers every known primitive tight instance (`[k]`, Wills's `{1,3,4,7}`, `{1,3,4,5,9}`, `{1,2,3,4,5,7,12}`, Goddyn-Wong's `{1,4,5,6,7,11,13}` and multi-acceleration families, and all tight 1-entry and 2-entry modifications of `arXiv:2608.13599v3`). Thus Conjecture 30 reduces strictly to LRC plus the absence of primitive tight instances containing a multiple of `k + 1` whose isolated lonely times all carry an odd prime-power denominator factor `p^e nmid (k + 1) v_k`.

4. **Dissociated & Sum-Free Frontier (`arXiv:2610.40694v3` Question 21.1 & Conjecture 1.20)**:
   - `[argument]` Private-coordinate dyadic lifts `{e_j, 2 e_j, ..., 2^(H-1) e_j, v_j + 2^H e_j}` preserve `IsDissociated` in `Z^(d_0 + m)` for arbitrary `v_j`, but fail to push `ML_{T^d}` below `1/6` because for `delta < 1/4` the `2^H`-tail image of `{phi : forall h < H, ||2^h phi|| >= delta}` covers all of `T^1`.
   - `[computation]` Minimal hitting-set search (`150,000` nodes each at `k = 8, 9, 10`, speeds `<= 120`, rationals `q <= 40`) found zero distinct-pair sum-free counterexamples to Conjecture 1.20; random/structured `Z^2, Z^3` tests for `IsDissociated` and `NoOddSignedRelation` stayed `>= 0.277`.

## Next Concrete Attack Routes

1. **Primal-Dual Subspace Separation for All-`k` Speed-Sum / Speed-Product Bounds (`Problem 5`)**: test whether higher-codimension Fourier second-moment box bounds (`arXiv:2610.40694v3` Section 19) force multiple independent short relations in `Z^k cap v^perp` for counterexamples (separating `ML(v) < 1/(k+1)` from tight instances via `LRC(m)` on quotient subtori) to break the `k^(2k)` exponent for all `k`.
2. **Effective Moderate-`k` Closure of Tao's `[1, 2k]` Problem (`Problem 6`)**: test whether replacing Peng's cubic `D^3 + i(x, 2x, 4x)` difference-free step and `K!` progression with direct prime pairs `(q, q + b)` (`B < q < q + b <= (2 + alpha) A`) plus additive energy / Cauchy-Davenport bounds lowers the threshold `k_0` into reach of finite hitting-set / prime-offset verification, which would settle `[1, 2k]` unconditionally for all `k >= 1`.
3. **Question 21.1 (`NoOddSignedRelation` vs `IsDissociated` Uniform Floor)**: test non-lacunary multi-dimensional constructions in `Z^d` avoiding mod-2 hyperplanes (for `NoOddSignedRelation`) vs Bohr-neighborhood lower bounds beyond `{-1, 0, 1}^k` minorants.
