---
status: active
related: [riemann-hypothesis-grh, abc-conjecture, schanuel-conjecture, mumford-tate-conjecture, vojta-conjecture, szpiro-conjecture, effective-mordell-conjecture, effective-roth-theorem, halls-conjecture, beal-conjecture, pillai-conjecture, wieferich-and-non-wieferich-primes, squarefree-values-polynomials-degree-four]
summary: Audit of OpenAI Math Dec 12, 2026 (Families 382, 383, 384): Lean 4.34.1 scope, paper-only gaps, overlaps with Alpöge Front A/B and Truth Mines, residual targets, and scaffolding reuse.
---

# OpenAI Math (2026-12-12) Audit: Families 382, 383, and 384

On December 12, 2026, `https://github.com/openai/math` (`history.md#december-12-2026`) released twelve unrefereed preprints and accompanying Lean `v4.34.1` formalizations (Apache-2.0 license) across three families built on a shared *arithmetic tensor geometry* engine (`OAI.NumberTheory.Transcendence.TensorRate`, `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate`, `OAI.NumberTheory.ABC.Cost`):

- **Family 382 (`lean/docs/382.md`)**: Arithmetic tensor geometry, periods, and transcendence (8 manuscripts).
- **Family 383 (`lean/docs/383.md`)**: Diophantine problems — $abc$, effective truncated Vojta, strong Bombieri–Lang, and effective Zilber–Pink (3 manuscripts).
- **Family 384 (`lean/docs/384.md`)**: Extended Riemann hypothesis for Dedekind zeta functions, GRH, finite-order Hecke $L$-functions, and Artin $L$-functions (1 manuscript).

All three families are **unrefereed** and await independent peer review and third-party Comparator verification (such as Sutherland's Comparator run).

## 1. Verified Scope vs. Paper-Only / Unformalized Gaps

### Family 382 (`lean/docs/382.md`)
- **Lean-formalized in `ComparatorChallenges/`**:
  - `Schanuel.lean` (`schanuel`): Complex Schanuel conjecture over $\mathbb{Q}$, plus `SchanuelDiscrepancies.lean`, `AlgebraicIndependenceEPi.lean`, `AlgebraicIndependenceExpPi.lean`, `TranscendentalExpExp.lean`, `ExponentialPowers.lean`.
  - `PadicSchanuel.lean` (`trdeg_ge_rationalRank`, `finrank_span_discrepancy`): $p$-adic Schanuel on the open disk $\|z_i\| < p^{-1/(p-1)}$ for every prime $p$.
  - `FourExponentials.lean`, `ComplexFourExponentials.lean`, `ComplexLogarithms.lean`: Complex and strong complex four exponentials conjectures, and algebraic independence of $\pi$ with logarithms of primes.
  - `PadicLogarithms.lean`: Algebraic independence of $p$-adic logarithms of algebraic numbers, linear-forms lower bound (`logarithmMeasure`), $p$-adic four exponentials, **Leopoldt's conjecture** (`leopoldt`), and **Gross–Kuz'min** local norm log span (`grossKuzmin_localNormLog`).
  - `HoffmanBasis.lean`, `ZagierMZV.lean`, `RiemannZetaValues.lean`: Joint algebraic independence of $\pi, \zeta(3), \zeta(5), \ldots$ over $\overline{\mathbb{Q}}$, Hoffman basis over $\mathbb{Q}$ and $\overline{\mathbb{Q}}$, Zagier's dimension formula, irrationality of all odd $\zeta(2n+1)$, and transcendence of $\zeta(3)$.
  - `CurvePeriodApproximation.lean`, `CurvePeriodSubspace.lean`: Irrationality exponent $2$, polynomial/simultaneous approximation, and subspace theorem for the curve period field $F$.
- **Paper-only (explicitly excluded from Lean Comparator statements in `382.md`)**:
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
- **Explicitly excluded / non-practical in Lean (`383.md`)**:
  - **Uniform Mordell count bound**: `383.md` explicitly notes that the finiteness statement *does not* give a bound for genus $g \ge 2$ curves in terms of the genus and number field alone.
  - **Tower-scale constants**: `EffectiveABC.cutoff(δ)` is a triple-exponential tower (`wittLength = 2^⌈64000/η⌉`, `digitCount = 2^{wittLength^50}`, `heightThreshold = 2^{digitCount^3}`, `cutoff = 3^{heightThreshold}`), unusable for direct numerical bounds at concrete small triples or realistic exponents.

### Family 384 (`lean/docs/384.md`)
- **Lean-formalized in `ComparatorChallenges/`**:
  - `ExtendedRiemannHypothesis.lean`: Classical `RiemannHypothesis`, primitive Dirichlet `generalized_riemann_hypothesis`, and Dedekind zeta `extended_riemann_hypothesis` for all number fields $K$.
  - `HeckeArtin.lean`: Meromorphic continuation, critical-strip holomorphy, and critical-line zero confinement for finite-order Hecke $L$-functions (`exists_heckeLFunction`); meromorphic continuation and `RegularOffCriticalLine` (no zeros or poles in $0 < \operatorname{Re}(s) < 1, \operatorname{Re}(s) \neq 1/2$) for Artin $L$-functions (`exists_artinLFunction`), allowing any finite set of Euler factors to be omitted.
- **Not covered**:
  - Infinite-order Hecke characters (Grössencharaktere) and higher-rank automorphic $\mathrm{GL}_n$ $L$-functions.
  - **Artin's holomorphy conjecture on $\operatorname{Re}(s) = 1/2$**: `HeckeArtin.lean` only enforces `RegularOffCriticalLine`, leaving poles on the critical line $\operatorname{Re}(s) = 1/2$ unexcluded (directly connected to `frontier/notes/artin-holomorphy-implies-dedekind-quotients.md`).
  - Simple zeros, Montgomery pair correlation, and non-vanishing at the central point $L(1/2, \chi) \neq 0$.

## 2. Overlap with Alpöge Front A / B and Truth Mines Prior Work

- **Overlap with Alpöge's Dec 7–8 `statements_only.tar.gz`**: As `openai/math` notes in `history.md`, Families 383 and 384 target the same conjectures announced in Alpöge's Dec 7–8 `statements_only.tar.gz` (`ExtendedRiemannHypothesis`, `ArtinHolomorphy`, `AbcInequality*`, `VojtaConjecture`, `BombieriLangConjecture`, `UniformBombieriLang`), except `openai/math` publishes full Lean `v4.34.1` proof sources under Apache-2.0.
- **No duplication with Truth Mines unconditional pure-kernel packages (`v4.35.0`, Mathlib-only)**:
  - `TruthMines.NumberFieldSubexponentialAbc`, `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential`, and `TruthMines.SzpiroAndEffectiveShafarevich` prove **unconditional** subexponential $abc$ and universal $(6+\varepsilon, 5+\varepsilon)$ polynomial Szpiro/Effective Shafarevich bounds using **zero** external `lana-agents` packages and **zero** unrefereed new axioms.
  - **Alpöge Front A** (e.g., `EffectiveDynamicalShafarevich` for $\mathbb{P}^1$ dynamical systems) and **Alpöge Front B** (e.g., `HyperellipticEffectiveShafarevich` for hyperelliptic curves) target **tight, explicit polynomial height bounds with empty exceptional locus and concrete small exponents** in conductor and discriminant, which `EffectiveVojta` (bounded degree with general exceptional locus and astronomical constants) and `EffectiveABC` (tower cutoff) do **not** provide.

## 3. Verified obstructions

- **Direct `require OAI` dependency is impractical in Truth Mines**: `openai/math` pins `leanprover/lean4:v4.34.1` and depends on 30+ external repositories (`lana-agents/{iut,tate-curves-theta,genl,heights,pi1,orbicurve-cores,oka,tempered-fundamental-groups,elliptic-curves,formal-schemes,belyi}`, `ClassFieldTheory`, `AINTLIB`, `StrongPNT`, `PrimeNumberTheoremAnd`, `Zeta3Irrational`, etc.) requiring compatibility patches (`patches/*-lean4341.patch`) and `vm.max_map_count` workarounds (`lean/README.md`). Truth Mines runs on `leanprover/lean4:v4.35.0` with Mathlib-only pure-kernel builds.
- **Tower-cutoff ineffectiveness**: `OAI.NumberTheory.ABC.Effective.cutoff` cannot yield concrete numerical bounds for Beal/Fermat–Catalan exponent families, Hall's conjecture records, or small-conductor Szpiro exponents.
- **Positive characteristic & Uniform Mordell out of scope**: `TruncatedVojta` assumes `[CharZero K]` and `383.md` explicitly excludes uniform point-count bounds in $(g, [K:\mathbb{Q}])$.

## 4. Surviving leads

### Residual open problems & unformalized targets
1. **Uniform Mordell count bound** ($|C(K)| \le B(g, [K:\mathbb{Q}])$ for genus $g \ge 2$ curves) — explicitly outside `383.md`.
2. **Artin holomorphy on $\operatorname{Re}(s) = 1/2$** — `HeckeArtin.lean` leaves critical-line poles open (`artin-holomorphy-implies-dedekind-quotients.md`).
3. **Lean formalization of Mumford–Tate and Tarski's exponential-field decidability** — paper-only in `382.md`; connects to `experiments/mumford-fourfold-frobenius-spectra/`.
4. **Realistic/non-tower explicit constants & $\varepsilon = 0$ refinements** — e.g. logarithmic $abc$ sharpenings, explicit Szpiro/Hall exponents, and dynamical/hyperelliptic Shafarevich bounds (Alpöge Front A/B).
5. **Positive-characteristic Vojta / Bombieri–Lang / Zilber–Pink**, **$\mathrm{GL}_n$ automorphic GRH**, **simple zeros / pair correlation**, and **elliptic / modular Schanuel**.

### Scaffolding reuse: Using `openai/math` as a weapon for new proofs
1. **Extract and port lightweight Apache-2.0 tensor-geometry cores**: Port self-contained wire-cost / half-perimeter / adelic comparison lemmas from `OAI.NumberTheory.Transcendence.TensorRate` and `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate` to Lean `v4.35.0` + Mathlib as a standalone `TruthMines.Core` engine for simultaneous Diophantine approximation.
2. **Signature-matched conditional-to-unconditional Lean bridges**: Formalize conditional reductions in Truth Mines whose hypothesis types match `ComparatorChallenges/*.lean` verbatim (allowing instant instantiation inside `OAI` or a bridge repo):
   - **From `ClassicalABC` / `EffectiveABC`**: Upgrade `TruthMines.RamanujanTauPrimeValuesAndAbcBounds` ($S(X) \ll_\eta X^{2/9+\eta}$ and $k=2$ bound $X^{1/10+\eta}$), Silverman's $\gg \log x$ non-Wieferich primes, Granville's positive-density squarefree values for degree $\ge 4$ polynomials, Pillai's conjecture ($c \neq 1$), Fermat–Catalan finiteness, Elkies's Effective Mordell reduction, and Bombieri–van Frankenhuysen's Effective Roth reduction.
   - **From `ExtendedRiemannHypothesis` / `HeckeArtin`**: Formalize effective Chebotarev error terms $O(x^{1/2}\log(Nx))$, Hooley's conditional proof of Artin's primitive root conjecture, and conditional prime-gap / Goldbach / class-number bounds.
   - **From `Schanuel` / `PadicSchanuel` / `HoffmanBasis`**: Combine with `experiments/galois-descent-for-exponential-quotients/` to settle concrete exponential-polynomial system non-solvability and transcendence corollaries.
   - **From `TruncatedVojta` / `EffectiveZilberPink`**: Derive finiteness of rational/integral points and special-point listings on concrete moduli and curve families.
3. **Method transfer**: Adapt `EffectiveVojta`'s finite-encoding Herbrand search and `EffectiveABC`'s cutoff-and-primitive-recursive-search pattern to combinatorial and number-theoretic problems reducible to bounded finite searches.
