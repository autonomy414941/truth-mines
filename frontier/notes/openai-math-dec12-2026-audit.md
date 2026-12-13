---
status: active
related: [riemann-hypothesis-grh, abc-conjecture, schanuel-conjecture, mumford-tate-conjecture, vojta-conjecture, szpiro-conjecture, effective-mordell-conjecture, effective-roth-theorem, halls-conjecture, beal-conjecture, pillai-conjecture, wieferich-and-non-wieferich-primes, squarefree-values-polynomials-degree-four]
summary: Audit of OpenAI Math Dec 12, 2026 (Families 382, 383, 384): Lean 4.34.1 pure-Mathlib import closures, paper-claimed vs Lean-formalized gaps, external soundness checklist, settled-by-composition boundaries, and genuine post-Dec-12 targets.
---

# OpenAI Math (2026-12-12) Audit: Families 382, 383, and 384

On December 12, 2026, `https://github.com/openai/math` (`history.md#december-12-2026`, commit `0a7d702ba7`) released twelve unrefereed preprints and accompanying Lean `v4.34.1` formalizations (Apache-2.0 license) across three families built on a shared *arithmetic tensor geometry* engine (`OAI.NumberTheory.Transcendence.Tensor`, `OAI.NumberTheory.Transcendence.Arith`, `OAI.NumberTheory.Transcendence.Shared`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price`, and `OAI.NumberTheory.ABC.Cost`):

- **Family 382 (`lean/docs/382.md`)**: Arithmetic tensor geometry, periods, and transcendence (8 manuscripts).
- **Family 383 (`lean/docs/383.md`)**: Diophantine problems — $abc$, effective truncated Vojta, strong Bombieri–Lang, and effective Zilber–Pink (3 manuscripts).
- **Family 384 (`lean/docs/384.md`)**: Extended Riemann hypothesis for Dedekind zeta functions, GRH, finite-order Hecke $L$-functions, and Artin $L$-functions (1 manuscript).

All three families are **unrefereed** and await independent peer review and third-party Comparator verification.

## 1. Verified Scope vs. Paper-Claimed / Unformalized Gaps

### Family 382 (`lean/docs/382.md`)
- **Lean-formalized in `ComparatorChallenges/`**:
  - `Schanuel.lean` (`schanuel`): Complex Schanuel conjecture over $\mathbb{Q}$, plus `SchanuelDiscrepancies.lean`, `AlgebraicIndependenceEPi.lean`, `AlgebraicIndependenceExpPi.lean`, `TranscendentalExpExp.lean`, `ExponentialPowers.lean`.
  - `PadicSchanuel.lean` (`trdeg_ge_rationalRank`, `finrank_span_discrepancy`): $p$-adic Schanuel on the open disk $\|z_i\| < p^{-1/(p-1)}$ for every prime $p$.
  - `FourExponentials.lean`, `ComplexFourExponentials.lean`, `ComplexLogarithms.lean`: Complex and strong complex four exponentials conjectures, and algebraic independence of $\pi$ with logarithms of primes.
  - `PadicLogarithms.lean`: Algebraic independence of $p$-adic logarithms of algebraic numbers, linear-forms lower bound (`logarithmMeasure`), $p$-adic four exponentials, **Leopoldt's conjecture** (`leopoldt`), and **Gross–Kuz'min** local norm log span (`grossKuzmin_localNormLog`).
  - `HoffmanBasis.lean`, `ZagierMZV.lean`, `RiemannZetaValues.lean`: Joint algebraic independence of $\pi, \zeta(3), \zeta(5), \ldots$ over $\overline{\mathbb{Q}}$, Hoffman basis over $\mathbb{Q}$ and $\overline{\mathbb{Q}}$, Zagier's dimension formula, irrationality of all odd $\zeta(2n+1)$, and transcendence of $\zeta(3)$.
  - `CurvePeriodApproximation.lean`, `CurvePeriodSubspace.lean`: Irrationality exponent $2$, polynomial/simultaneous approximation, and subspace theorem for the curve period field $F$.
- **Paper-claimed only (explicitly excluded from Lean Comparator statements in `382.md`)**:
  - General arithmetic tensor bounds and adelic comparison of Hodge filtrations.
  - Monodromy theorem for algebraic relations among periods.
  - **Mumford–Tate conjecture** for abelian varieties and 1-motives (`mumford-tate-conjecture` stays `verification=paper`).
  - **Decidability of the first-order theory of the real exponential field** (Tarski's problem).
  - Gross's leading-term formula at $s = 0$ for $p$-adic $L$-functions and the local dimension formula for the $p$-adic exponential graph.

### Family 383 (`lean/docs/383.md`)
- **Lean-formalized in `ComparatorChallenges/`**:
  - `ClassicalABC.lean`, `EffectiveABC.lean`, `SharpHigherABC.lean`, `MinimalFourTermException.lean`: Integer and number-field $abc$, explicit multiplier `cutoff(δ) = 3^{heightThreshold(eta δ)}` for any $\delta > 0$, primitive-recursive attainment and computation of the optimal multiplier `optimum δ` for rational $\delta = p/q$, higher-dimensional $abc$, and computable minimal exceptional curve for 4-term $abc$.
  - `TruncatedVojta.lean`, `EffectiveVojta.lean`, `UnboundedVojta.lean`: Truncated Vojta inequality in bounded degree (and relative varying-base-field version), computable exceptional set and constant from finite encodings, Lang's geometric conjecture, and **strong Bombieri–Lang** over finitely generated fields of characteristic $0$ (`strong_bombieri_lang`: finite rational points and finite integral sections off the geometric exceptional locus).
  - `EffectiveZilberPink.lean`: Computable degree bound for optimal subvarieties in complex mixed Shimura varieties and computable listing of optima, defects, and special closures over $\overline{\mathbb{Q}}$.
- **Paper-claimed vs. Lean-excluded and non-practical gaps**:
  - **Uniform Mordell count bound (paper-claimed for fixed $K$, Lean-excluded; varying-field $B(g, d)$ open)**: The Family 383 manuscript summary (`overview.tex` entry 383) explicitly claims that on smooth projective curves of genus $g \ge 2$, the number of $K$-rational points is bounded in terms of the genus $g$ and the number field $K$ alone. `lean/docs/383.md` excludes this bound only from the **Lean** finiteness statement (`strong_bombieri_lang`). Do not treat fixed-$K$ Uniform Mordell as an unattempted open conjecture; what remains unformalized is a Lean proof of the fixed-$K$ count bound, and what remains mathematically open is a fully uniform bound $B(g, [K:\mathbb{Q}])$ depending only on $g$ and the field degree $d = [K:\mathbb{Q}]$ (varying $K$).
  - **Four-fold exponential tower constants**: `EffectiveABC.cutoff(δ)` is a **four-fold exponential** tower (`wittLength = 2^⌈64000/η⌉`, `digitCount = 2^{wittLength^50}`, `heightThreshold = 2^{digitCount^3}`, `cutoff = 3^{heightThreshold}`), unusable for direct numerical bounds at concrete small triples or realistic exponents.

### Family 384 (`lean/docs/384.md`)
- **Lean-formalized in `ComparatorChallenges/`**:
  - `ExtendedRiemannHypothesis.lean`: Classical `_root_.RiemannHypothesis`, primitive Dirichlet `generalized_riemann_hypothesis`, and Dedekind zeta `extended_riemann_hypothesis` for all number fields $K$.
  - `HeckeArtin.lean`: Meromorphic continuation, critical-strip holomorphy, and critical-line zero confinement for finite-order Hecke $L$-functions (`exists_heckeLFunction`); meromorphic continuation and `RegularOffCriticalLine` (no zeros or poles in $0 < \operatorname{Re}(s) < 1, \operatorname{Re}(s) \neq 1/2$) for Artin $L$-functions (`exists_artinLFunction`), allowing any finite set of Euler factors to be omitted.
- **Not covered**:
  - Infinite-order Hecke characters (Grössencharaktere) and higher-rank automorphic $\mathrm{GL}_n$ $L$-functions.
  - **Artin's holomorphy conjecture on $\operatorname{Re}(s) = 1/2$**: `HeckeArtin.lean` only enforces `RegularOffCriticalLine`, leaving poles on $\operatorname{Re}(s) = 1/2$ unexcluded. Note that this is a contested active target rather than an uncontested greenfield: Alpöge's Dec 7–8 `statements_only.tar.gz` already announced a competing (unpublished, proof-withheld) claim for ERH, Artin holomorphy, and Dedekind quotients (see `frontier/notes/artin-holomorphy-implies-dedekind-quotients.md` and `Hexagon 2612.01114v1`).
  - Simple zeros, Montgomery pair correlation, and non-vanishing at the central point $L(1/2, \chi) \neq 0$.

## 2. Overlap with Prior Announcements and Truth Mines Work

- **Overlap with Alpöge's Dec 7–8 `statements_only.tar.gz`**: Families 383 and 384 target the same conjectures announced in Alpöge's Dec 7–8 `statements_only.tar.gz` (`ExtendedRiemannHypothesis`, `ArtinHolomorphy`, `AbcInequality*`, `VojtaConjecture`, `BombieriLangConjecture`, `UniformBombieriLang`), except `openai/math` publishes full Lean `v4.34.1` proof sources under Apache-2.0.
- **Earlier `openai/math` catalog claims (`overview.tex`) to check before targeting adjacent problems**:
  - `#002`: Full BSD leading-term formula in Selmer corank $\le 1$.
  - `#005`: Irrationality of Catalan's constant $G$.
  - `#016`: Abelian Zilber–Pink over $\overline{\mathbb{Q}}$.
  - `#017`: Irrationality exponent of $\pi$ equals $2$.
  - `#020`: Squarefree values of irreducible integer quartics.
  - `#029`: Infinitude in Artin's primitive root conjecture for every non-square $a \neq -1$.
  - `#032`: Rational Hodge conjecture for CM abelian varieties (note earlier Oct 2026 withdrawals of three non-CM Hodge manuscripts due to a sign error).
- **No duplication with Truth Mines unconditional pure-kernel packages (`v4.35.0`, Mathlib-only)**:
  - `TruthMines.NumberFieldSubexponentialAbc`, `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential`, and `TruthMines.SzpiroAndEffectiveShafarevich` prove **unconditional** subexponential $abc$ and universal $(6+\varepsilon, 5+\varepsilon)$ polynomial Szpiro/Effective Shafarevich bounds using zero external packages and zero unrefereed claims.
  - **Alpöge Front A/B** (`EffectiveDynamicalShafarevich`, `HyperellipticEffectiveShafarevich`) target **tight, explicit polynomial height bounds with empty exceptional locus and concrete small exponents** in conductor and discriminant, which `EffectiveVojta` (bounded degree with general exceptional locus and astronomical constants) and `EffectiveABC` (four-fold exponential cutoff) do **not** provide.

## 3. Dependency Architecture, Verified Obstructions, and Mandatory Soundness Audit

### Pure-Mathlib Import Closures vs. Top-Level `lakefile.lean`
- **Why direct `require OAI` is unsuitable**: `openai/math/lean/lakefile.lean` pins `leanprover/lean4:v4.34.1` and declares 35 external repositories with `run_cmd` patch scripts (`patches/*-lean4341.patch`) and `vm.max_map_count` workarounds (`lean/README.md`). Adding a raw `require OAI` dependency to Truth Mines (`leanprover/lean4:v4.35.0`) would break toolchain compatibility, bloat CI, and execute third-party lakefile scripts.
- **Actual import closures of Families 382–384 are 100% pure Mathlib**: Transitive import-closure BFS on `openai/math/lean/OAI/` shows that **Families 382–384 use ZERO third-party packages — only Mathlib + `OAI.*`**:
  - **Universal shared core** across all four of (`ERH`, `ABC`, `Vojta`, `HoffmanBasis`): **140 modules** (`OAI.NumberTheory.Transcendence.Tensor` [109], `Arith` [15], `Shared` [14], `Basic` [1], `MatrixApprox` [1]). Shared by $\ge 3$ of the 4: **266 modules (~81k LOC)**, including 45 `ExtendedRiemannHypothesis.Price` modules shared across `ERH`, `ABC`, and `Vojta`.
  - **Individual pure-Mathlib closures**:
    - `OAI.NumberTheory.ABC` + `ABC.Effective`: **583 modules** (~130k LOC)
    - `OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis`: **703 modules**
    - `OAI.NumberTheory.ExtendedRiemannHypothesis.Main`: **1,078 modules** (~198k LOC; proves `_root_.RiemannHypothesis`, primitive Dirichlet GRH, Dedekind zeta ERH, `exists_heckeLFunction`, and `exists_artinLFunction`)
    - `OAI.NumberTheory.Vojta.Main`: **1,266 modules** (~366k LOC)
    - `Schanuel`: **5,982 modules**; `ZilberPink`: **13,517 modules** (~2.55M LOC)
- **Clean ingestion architecture on `v4.35.0`**: Keep Truth Mines `main` on `v4.35.0` and Mathlib-only. Because the Dec 12 closures are pure Mathlib under Apache-2.0, verified modules needed by a genuine post-Dec-12 headline theorem can be independently audited and ported cleanly onto `v4.35.0` with explicit Apache-2.0 attribution and MIT/Apache separation (either alongside the headline theorem PR per `REVIEW.md`, or as a maintainer-reviewed trimmed companion package). Do **not** merge standalone porting PRs without a qualifying headline theorem.

### Mandatory External-Truth Soundness & Non-Vacuity Checklist
Before relying on any Dec 12 result for prior-art exclusions or proof reuse, apply the same claim-to-Lean standard required by `REVIEW.md`:
1. **Audit `OAI/` solution modules directly — never import `ComparatorChallenges/*.lean`** (`ComparatorChallenges/` files are `sorry`-stubbed challenge interfaces). Replay offline on pinned commit + Mathlib revision; verify zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and diff any Lake-patched Mathlib declarations against upstream. Cross-verify landmark claims with an independent kernel (`lean4lean` / `nanoda`) and cross-vendor review to avoid correlated blind spots.
2. **Non-vacuity witnesses for `TruncatedVojta`**: `Weil`, `GeneralType`, `logCanonicalBundle`, `degree`, and `slopeThreshold` rely on `Classical.epsilon`, `sInf`, and `sSup`, and `strong_bombieri_lang` states finiteness on `good := (E π D)ᶜ` without asserting `IsClosed (E π D) ∧ E π D ≠ Set.univ` in its own conclusion. Before trusting or extending Theorems B/C, prove concrete witnesses (a genus-$2$ curve satisfies `Pair` and `GeneralType`, $\mathcal{O}_{\mathbb{P}^1}(1)$ admits a `Weil` height, `slopeThreshold > 0` on a nontrivial pair, and `E π D ≠ Set.univ`).
3. **Definition sanity for `HoffmanBasis` and `ERH`**: Verify concrete evaluations such as `mzv [2] = π^2 / 6` (ruling out `tsum` zero-fallback vacuity). Note that `ExtendedRiemannHypothesis.lean` quantifies universally over analytic continuations, so meaningful content requires pairing it with the existence theorems in `HeckeArtin.lean` or Mathlib's `riemannZeta`.
4. **Remaining verified obstructions**: four-fold exponential `EffectiveABC.cutoff` (inapplicable to concrete numerical bounds); `[CharZero K]` in `TruncatedVojta` (positive characteristic untouched); paper-only claims (Mumford–Tate, Tarski decidability, fixed-$K$ Uniform Mordell, general tensor/Hodge comparison) remain unformalized and unrefereed.

## 4. Settled-by-Composition Boundaries vs. Genuine Post-Dec-12 Open Targets

### Settled by composition (do NOT submit under `AGENTS.md` / `REVIEW.md`)
Instantiating classical conditional theorems with Dec 12's claimed hypotheses (or chaining them with earlier `openai/math` claims) fails `REVIEW.md`'s external novelty bar unless it crosses a genuinely new quantitative threshold or supplies an unproved link absent from the literature. Do **not** build standalone conditional-to-unconditional bridge PRs for:
- **From ERH / GRH**: Hooley's Artin primitive root density (infinitude already claimed in `#029`), deterministic Miller / Ankeny / Bach bounds, or routine effective Chebotarev error plug-ins.
- **From `abc` / `EffectiveABC`**: qualitative Fermat–Catalan finiteness, weak Hall / modified Szpiro, Pillai ($c \neq 1$), Granville squarefree values for degree $\ge 4$ polynomials (quartics already claimed in `#020`), Silverman $\gg \log x$ non-Wieferich primes, Erdős–Woods, or Elkies Effective Mordell / Bombieri–van Frankenhuysen Effective Roth (decidable only in principle via the four-fold exponential cutoff).
- **From Schanuel / Bombieri–Lang / `#032`**: Macintyre–Wilkie real-exponential decidability (already claimed in Family 382 paper), fixed-$K$ Uniform Mordell (already claimed in Family 383 paper), Shaffaf–Tao Erdős–Ulam, CM abelian Tate conjecture (via `#032` + Pohlmann), or curve-period corollaries already subsumed by `#005`/`#017`.
- **Non-unlocked traps**: RH/ERH does **not** resolve Goldbach, twin primes, Legendre, or Landau (parity barrier; prime gaps remain $O(\sqrt{x}\log x)$); tower `abc` does **not** settle Beal numerically; transcendence does **not** construct algebraic cycles for general Hodge; and Dec 12 does **not** touch analytic rank $\ge 2$ BSD.

### Genuine post-Dec-12 open targets
1. **Cyclotomic periods & mixed Tate motives over $\mathbb{Z}[\mu_N, 1/N]$ ($N \in \{2, 3, 4, 6, 8\}$)**: Extend Family 382's $N = 1$ MZV / Hoffman machinery (paired with Deligne's 2010 motivic generators) toward joint algebraic independence of $\pi, \zeta(2k+1),$ and Catalan's constant $G = \beta(2)$ (transcendence of $G$ and Broadhurst–Deligne Fibonacci dimensions).
2. **1-motives Period Conjecture / Elliptic–Abelian Schanuel (Bertolin) & Grothendieck Period Conjecture**: Push beyond toric Schanuel to elliptic and modular periods (Rohrlich–Lang, transcendence of $\Gamma(1/5)$, independence of elliptic periods and quasi-periods), pinpointing the exact gap from Family 382's paper-only Mumford–Tate and monodromy claims.
3. **Infinite-order unitary Hecke Grössencharaktere GRH $\to$ $\mathrm{GL}_2$ / automorphic GRH (and zero statistics)**: Determine whether Family 384's `TensorRate` / `Price` engine genuinely depends on finite-order characters or extends to CM elliptic curves and (via Newton–Thorne symmetric-power functoriality) holomorphic $\mathrm{GL}_2$ automorphic $L$-functions; also central non-vanishing $L(1/2, \chi) \neq 0$, simple zeros, and pair correlation.
4. **Breaking the four-fold exponential tower & sharp quantitative Diophantine thresholds**: Polynomial or sub-tower explicit $abc$ bounds (Beal, explicit Hall/Szpiro constants, $\varepsilon = 0$ logarithmic sharpenings), **Lehmer's Mahler-measure conjecture**, **bounded-degree Uniform Mordell $B(g, [K:\mathbb{Q}])$** over varying number fields of degree $d$, **Serre uniformity ($p > 37$)**, and tight explicit small-exponent dynamical/hyperelliptic Shafarevich bounds (Alpöge Front A/B).
5. **Zilber's conjecture for $\mathbb{C}_{\exp}$ (SEAC)** (strong exponential-algebraic closedness remains after Schanuel), **Grothendieck–Katz $p$-curvature conjecture** (if arithmetic tensor slope bounds beat Katz/André/Bost), **positive-characteristic Vojta / Bombieri–Lang / Zilber–Pink**, **non-CM abelian Hodge**, and **reverse-transfer** of `Arithmetic Tensor Geometry` / `SpectralBooks` into combinatorics and discrete geometry.
