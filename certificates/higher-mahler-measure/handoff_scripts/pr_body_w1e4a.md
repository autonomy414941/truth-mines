## Summary

Resolves the open problem posed in **Remark 17 (p. 267)** of M. N. Lalín and K. Sinha, *"Higher Mahler measure for cyclotomic polynomials and Lehmer's question"*, *Ramanujan Journal* **26** (2011), 257–294 ([DOI: `10.1007/s11139-010-9278-6`](https://doi.org/10.1007/s11139-010-9278-6), [`arXiv:1106.1304`](https://arxiv.org/abs/1106.1304)), determining the exact global minimum and complete minimizer classification of the second higher Mahler measure
$$m_2(P) := \frac{1}{2\pi} \int_0^{2\pi} \bigl(\log |P(e^{i\theta})|\bigr)^2 \, d\theta$$
over all non-monomial integer polynomials $P \in \mathbb{Z}[X]$, and sharpening the non-reciprocal branch of **Theorem 4 (p. 259)** of Lalín and Sinha (2011) to its exact optimal base across all even moments $m_{2h}(P)$ ($h \ge 1$).

### Main Theorems (`TruthMines/HigherMahlerMeasure.lean`)

1. **`circleAverage_log_norm_eval_sq_ge_X_sq_sub_X_sub_one`** *(pure Mathlib-type headline statement, zero custom helper definitions)*:
   For every integer polynomial $P \in \mathbb{Z}[X]$ that is not a monomial $c X^r$,
   $$\frac{1}{2\pi}\int_0^{2\pi} \bigl(\log \|(X^2 - X - 1)(e^{i\theta})\|\bigr)^2 \, d\theta \le \frac{1}{2\pi}\int_0^{2\pi} \bigl(\log \|P(e^{i\theta})\|\bigr)^2 \, d\theta,$$
   with equality if and only if $P(X) = \varepsilon_1 (X^{2k} + \varepsilon_2 X^k - 1) X^m$ for some $m \ge 0$, $k \ge 1$, and $\varepsilon_1, \varepsilon_2 \in \{1, -1\}$, where the minimum value equals
   $$m_2(X^2 - X - 1) = (\log \varphi)^2 + \frac{1}{2}\sum_{n=0}^{\infty} \frac{(\varphi^{-4})^{n+1}}{(n + 1)^2} = (\log \varphi)^2 + \frac{1}{2}\operatorname{Li}_2(\varphi^{-4}) \approx 0.3073627834, \qquad \varphi = \frac{1 + \sqrt{5}}{2}.$$
2. **`intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_le` & `intHigherMahlerMeasure_two_eq_golden_iff`**:
   Unconditional global lower bound $m_2(X^2 - X - 1) \le m_2(P)$ and exact golden-trinomial characterization of equality for all non-monomial $P \in \mathbb{Z}[X]$.
3. **`intHigherMahlerMeasure_even_ge_golden_pow`**:
   For every non-monomial $P \in \mathbb{Z}[X]$ and every $h \ge 1$,
   $$m_2(X^2 - X - 1)^h \le m_{2h}(P),$$
   with equality $m_{2h}(P) = m_2(X^2 - X - 1)^h$ only on the golden trinomial family $P(X) = \pm(X^{2k} \pm X^k - 1)X^m$ ($k \ge 1$).

### Comparison with Closest Known Results

- **Lalín–Sinha (2011), Theorem 4 (p. 259) and Remark 17 (p. 267)**: Lalín and Sinha proved $m_k(P) \ge \pi^k / ((k+1)(2^k - 2)\zeta(k+1))$ for reciprocal non-monomials (in particular $m_2(P) \ge \pi^2 / 12 \approx 0.822467$, attained by $X - 1$) and $m_{2h}(P) \ge (\frac{\log 2}{2})^{2h} \approx 0.120113^h$ for non-reciprocal polynomials. In **Remark 17**, they observed that Smyth's classical $m_1$-minimizer $X^3 - X - 1$ (or $X^3 + X + 1$) does **not** minimize $m_2$ because $m_2(X^2 - X - 1) \approx 0.3073628 < m_2(X^3 + X + 1) \approx 0.3106765$, leaving the true global minimum of $m_2$ over $\mathbb{Z}[X] \setminus \{c X^r\}$ open. Our theorems establish $m_2(X^2 - X - 1) \approx 0.3073628$ unconditionally (improving the non-reciprocal $m_{2h}$ base from $0.120113$ to the sharp $0.3073628$) and classify all equality cases.
- **Prior Truth Mines Mahler-measure results (`#616`, `#625`, `#651`, `#655`, `#817`)**: Earlier work in this repository addressed reciprocal higher Mahler measures ($m_2(P) \ge \pi^2 / 12$ on reciprocal polynomials and higher-order reciprocal cyclotomic bounds). The central obstruction for Remark 17 lies entirely in the **non-reciprocal unit-endpoint subgolden regime** $1 < M(P) < \varphi$, $|P(0)| = |\operatorname{lead}(P)| = 1$: there $(\log M(P))^2$ can drop as low as $(\log \theta_0)^2 \approx 0.07907$ ($\theta_0 \approx 1.324718$), so nearly three quarters of $m_2(P)$ must come from the harmonic Fourier/dilogarithm variance rather than from the classical Mahler measure $M(P)$.

### Proof Architecture & Pure-Kernel Verification

All proofs and certificates are verified 100% inside the Lean 4 kernel (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, no external `certificates/` dependencies):

1. **Outer Factorization & Parseval–Dilogarithm Identity** (`Defs.lean`, `OuterPolynomialRigidity.lean`, `OuterBoundaryExclusion.lean`, `OuterDilogBound.lean`, `CircleFourierVariance.lean`, `NonReciprocalLowerBound.lean`, `UnitMahlerAndPowerSub.lean`):
   Strips monomial factors $X^m$, passes to the outer factor on the unit disk preserving unit-circle modulus and Mahler measure, and decomposes $m_2(P) = (\log M(P))^2 + \frac{1}{2}\sum_{n \ge 1} |p_n|^2 / n^2$. Eliminates reciprocal polynomials ($m_2 \ge \pi^2 / 12 > 0.30737$), non-unit-endpoint polynomials ($|c_0| \ge 2$ or $|c_d| \ge 2$), and super-golden polynomials ($M(P) \ge \varphi$), isolating equality rigidity when $M(P) = \varphi$.
2. **All-Degree Newton–Girard Edge Identities, Schur Deflation & Unbalanced Trinomials** (`NewtonGirardEdgeIdentity.lean`, `EdgeGapSchwarzPick.lean`, `SchurDilogIdentity.lean`, `SchurOuterAndParityWindow.lean`, `FejerRieszAndSchurDeflation.lean`, `TrinomialMomentBound.lean`):
   Settles all unit trinomials ($\sum c_j^2 = 3$) across arbitrary degree ratios via Padé-$(4,4)$ rational logarithmic minorants and global trigonometric Fejér–Riesz sum-of-squares identities, showing $m_2(P) > m_2(X^2 - X - 1)$ unless $P(X) = \pm(X^{2k} \pm X^k - 1)X^m$. For $\sum c_j^2 \ge 4$ with $1 < M(P_0) < \varphi$ and $|c_0| = |c_d| = 1$, extracts the first symmetric non-zero interior edge pair $(c_k, c_{d-k})$ ($1 \le k$, $2k < d$) and rules out $|c_0 c_k - c_d c_{d-k}| \ge 2$ and $c_0 c_k + c_d c_{d-k} = 0$ via Schwarz–Pick and Schur-transform dilogarithm bounds.
3. **Subgolden $\ge 4$-Term Analytic Reduction & Pure-Kernel Kronecker SOS + K-d Tree Verification** (`SubgoldenFourTermBound.lean`, `SubgoldenFourTermVerifier.lean`, `SubgoldenFourTermFastKron.lean`, `SubgoldenFourTermPureStream.lean`, `SubgoldenFourTermPureBridge.lean`, `SubgoldenFourTermCertA2*.lean`, `SubgoldenFourTermCertB*.lean`):
   - Closes Subcase `A1` ($|a + b| \ge 3, |a - b| \le 1$) analytically via Blaschke–Parseval energy, and reduces the remaining balanced edge pairs by polynomial reversal (`P₀.reverse`) and sign symmetry to normalized Branch `A2` ($(a_i, b_i) = (1, 1)$, $M \in [1.1875, \varphi)$) and Branch `B` ($(a_i, b_i) = (1, 0)$, $M \in [1.280776, \varphi)$ via the $(1 + \sqrt{17})/4$ Mahler floor).
   - Projects the infinite-dimensional polynomial space onto a 5D scaled integer state $(M, E_{\mathrm{low}}, h_k, \Phi_k, \sigma_k)$ using the Blaschke–Taylor Parseval system, symmetric/antisymmetric reversal Cauchy–Schwarz on modes $< k$, algebraic square-root elimination $4 p_4(r) q_4(r) = 1 + r^6/72 + r^8/576 \ge 1$, analytic Taylor elimination of high aspect ratios $d/k > 58$, and 2D Fourier duality across all 41 commensurability classes $(p, q, a_0, b_0)$ covering every rational slope $2 < d/k = p/q \le 58$ as well as generic slopes.
   - Verifies every 2D/1D trigonometric SOS certificate in exact integer arithmetic via divide-and-conquer Kronecker bit-packing (`SubgoldenFourTermFastKron.lean`, `decide +kernel`) and checks the 5D spatial K-d tree covers via a zero-import primitive integer stream checker (`SubgoldenFourTermPureStream.lean`) proved equivalent to `SpineProofSigma` in `SubgoldenFourTermPureBridge.lean`.

## Prior-art check

- Checked at (UTC): `2026-12-20T08:27:14Z`
- Overall status: `hits_found` (complete=`true`; zero hits does not prove novelty; also verify domain databases and re-check before publication)
- Terms: queries=['higher Mahler measure Lalin Sinha non-reciprocal minimum X^2 - X - 1'], declarations=['intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_le'], constants=[]
- Results kept per query and venue: `5` (a venue can hold more than it shows here)

| Venue | Status | Queries | Hits | Notes |
| :--- | :--- | ---: | ---: | :--- |
| `upstream_prs_issues` | `ok` | 2 | 1 | fetched=2026-12-20T08:27:09Z |
| `github_issues` | `ok` | 2 | 5 | fetched=2026-12-20T08:27:11Z |
| `github_repositories` | `ok` | 4 | 0 | fetched=2026-12-20T08:27:13Z |
| `github_code` | `ok` | 2 | 0 | fetched=2026-12-20T08:27:14Z |
| `palomar` | `ok` | 2 | 0 | fetched=2026-12-20T08:27:09Z |
| `lefttosolve` | `ok` | 4 | 32 | fetched=2026-12-20T08:27:13Z |
| `erdosproblems` | `not_applicable` | 0 | 0 | no Erdős/OEIS identifiers |
| `arxiv` | `ok` | 1 | 0 |  |
| `openalex` | `ok` | 1 | 4 |  |
| `hexagon` | `ok` | 1 | 0 |  |
| `zenodo` | `ok` | 1 | 0 |  |
| `isitsolved` | `ok` | 2 | 0 |  |
| `qiqcop` | `ok` | 1 | 0 | 48/266 non-open; fetched=2026-12-20T08:21:37Z |
| `airr` | `ok` | 1 | 0 | 2085/2112 active; fetched=2026-12-20T08:21:40Z |
| `live_miners` | `ok` | 27 | 0 | 25/27; fetched=2026-12-20T08:10:51Z; HTTP 404 for gokhanmergen/agentic-information-theory/README.md; HTTP 404 for cslib-community/cslib-frontier/CslibFrontierResults.lean |

### Matched external items

- `upstream_prs_issues` (2025-05-12): [google-deepmind/formal-conjectures#1 \[PR/closed\] format README](https://github.com/google-deepmind/formal-conjectures/pull/1) — comments=0
- `github_issues` (2014-10-01): [lvasquez/dynamic-menu-codeigniter#1 \[issue/open\] Error !](https://github.com/lvasquez/Dynamic-Menu-CodeIgniter/issues/1) — comments=4
- `github_issues` (2014-10-06): [theguildjp/gldtween#1 \[issue/open\] UIColorをどうGLDTweenに対応させるか？](https://github.com/theguildjp/GLDTween/issues/1) — comments=1
- `github_issues` (2014-10-06): [toshihr/genecoder#1 \[issue/closed\] Should fix travis setting](https://github.com/toshihr/genecoder/issues/1) — comments=0
- `github_issues` (2014-10-09): [pavan-git/visualphpunit#1 \[issue/open\] Regarding VPU](https://github.com/pavan-git/visualphpunit/issues/1) — comments=2
- `github_issues` (2014-10-10): [icarocamelo/vagrant-linux-any-dev-environment#1 \[issue/closed\] Create a Vagrantfile for Python devs](https://github.com/icarocamelo/Vagrant-Linux-Any-Dev-Environment/issues/1) — comments=1
- `lefttosolve`: [\[solved\] Green's Open Problem 51 — one half](https://lefttosolve.com/problems/Green51.green_51.one_half) — source=Green's 100 Open Problems · Suppose that A ⊂ 𝔽₂ⁿ has density α &gt; 1/2 - C/√n. Does A + A contain a subspace of co-dimension O_C(1)? \[Sa11, Question 5.1\]
- `lefttosolve`: [\[solved\] Fuglede's conjecture — dim 2](https://lefttosolve.com/problems/Fuglede.FugledeConjecture.variants.dim_2) — source=Wikipedia · Fuglede's conjecture in two dimensions: A bounded subset of ℝ² with positive Lebesgue measure is spectral iff it tiles ℝ² by translation. \[Z
- `lefttosolve` (2026-12-18): [\[solved-elsewhere\] Erdős Problem 936 — two pow sub one](https://lefttosolve.com/problems/Erdos936.erdos_936.variants.two_pow_sub_one) — source=Erdős Problems · external=https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000038 · Is 2ⁿ - 1 powerful for finitely many n?
- `lefttosolve`: [\[solved\] Erdős Problem 1048 — diam gt two sub sq](https://lefttosolve.com/problems/Erdos1048.erdos_1048.variants.diam_gt_two_sub_sq) — source=Erdős Problems · If (√5-1)/(2)≤ r≤ 1 then the component which contains 0 must have diameter &gt;2-r².
- `lefttosolve`: [\[solved\] Ben Green's Open Problem 40 — arbitrary subsets sanity f tilde two](https://lefttosolve.com/problems/Green40.green_40.variants.arbitrary_subsets_sanity_f_tilde_two) — source=Green's 100 Open Problems · It is known that tilde f(2) = 1 \[St94\].
- `lefttosolve`: [\[solved\] Erdős Problem 351 — X sq](https://lefttosolve.com/problems/Erdos351.erdos_351.variants.X_sq) — source=Erdős Problems · Let p(x) = x ² ∈ ℚ\[x\]. It has been shown that A={ p(n)+1/n: n ∈ ℕ} is strongly complete, in the sense that, for any finite set B, {∑_(a ∈ X)
- `lefttosolve` (2026-11-30): [\[solved-elsewhere\] Does any set of dominoes tile some common figure?](https://lefttosolve.com/problems/mo-425311) — source=MathOverflow (not formalized) · external=https://arxiv.org/abs/2611.33154 · Let D₁,…,Dₙ ⊂ ℤ² be two-point sets, i.e. 'dominoes' (unlike common dominoes, these are not necessarily connected, but I couldn't come up
- `lefttosolve`: [\[solved\] Erdős Problem 978 — sub one](https://lefttosolve.com/problems/Erdos978.erdos_978.variants.sub_one) — source=Erdős Problems · Let f ∈ ℤ\[X\] be an irreducible polynomial with positive leading coefficient. Suppose that the degree k of f is larger than 2 and is not equa
- `lefttosolve` (2026-11-29): [\[solved, solved-elsewhere\] Tuples of sums of two squares](https://lefttosolve.com/problems/mo-38211) — source=MathOverflow (not formalized) · external=https://mathoverflow.net/questions/38211/tuples-of-sums-of-two-squares · This is in response to a question of evarist that was closed. Evarist's question was this: Do there
- `lefttosolve`: [\[solved\] Subfields joining an algebraic element to another](https://lefttosolve.com/problems/mo-8184) — source=MathOverflow (not formalized) · Let α and β be two algebraic numbers over ℚ. Say that a subfield K of ℂ joins α to β iff β ∈ K\[α\] but β not ∈ K. Now, if K joins α to β and
- `lefttosolve`: [\[pending\] scott continuity, sub additivity](https://lefttosolve.com/problems/mo-182300) — source=MathOverflow (not formalized) · Let (X, sqsubseteq ₓ) and (Y, sqsubseteq _y) be two posets and let δₓ:X → X and δ_y:Y → Y be two closure operators (monotone, inflationary,
- `lefttosolve` (2026-11-30): [\[solved, solved-elsewhere\] Cliques in the Paley graph and a problem of Sarkozy](https://lefttosolve.com/problems/mo-107545) — source=MathOverflow (not formalized) · external=https://arxiv.org/html/2504.10202v2#S1.Thmtheorem1 · The following question is motivated by pure curiosity; it is not a part of any research project and I do not have any a
- `lefttosolve` (2026-12-04): [\[pending, solved-elsewhere\] Find at least one square-boxed subcontinuum](https://lefttosolve.com/problems/mo-446317) — source=MathOverflow (not formalized) · external=https://math-proof-notes.gjbow1.chatgpt.site/thin-planar-continuum · Recall that a plane continuum is a closed, bounded, connected subset of the plane. It is non-degenerate
- `lefttosolve`: [\[solved\] Smyth's Linear Mahler Formula](https://lefttosolve.com/problems/MultivariableMahlerMeasure.smyth_three_variable_linear_mahler_measure) — source=Wikipedia · Smyth's Linear Mahler Formula (1981): 1 + X₀ + X₁ + X₂ has logarithmic measure (7)/(2π²) ζ(3).
- `lefttosolve`: [\[solved\] Lawton's Multivariable Limit Theorem](https://lefttosolve.com/problems/MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit) — source=Wikipedia · Lawton's Multivariable Limit Theorem (conjectured by Boyd 1981, proved by Lawton 1983): for every nonzero P ∈ ℂ\[X₀, …, Xₙ₋₁\] and ε &gt; 0, some
- `lefttosolve`: [\[solved\] Lehmer's Mahler measure problem — not reciprocal](https://lefttosolve.com/problems/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.not_reciprocal) — source=Wikipedia · If f is irreducible and not reciprocal and M(f) &gt; 1 then M(f) ≥ M(X³ - X - 1).
- `lefttosolve`: [\[solved\] Lehmer's Mahler measure problem — odd](https://lefttosolve.com/problems/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.odd) — source=Wikipedia · If f is not reciprocal, all the coefficients of f are odd and M(f) &gt; 1, then M(f) ≥ M(X² - X - 1). A polynomial f of degree d is reciprocal
- `lefttosolve`: [\[solved\] Mahler's volume-product conjecture](https://lefttosolve.com/problems/wpc-mahler-conjecture) — source=Wikipedia (not formalized) · For every convex body K ⊂ ℝⁿ symmetric about the origin, vol(K) · vol(K°) ≥ 4ⁿ / n!, where K° is the polar body; equality holds for the cube
- `lefttosolve`: [\[solved\] Mahler's 3/2 Problem — consequence](https://lefttosolve.com/problems/Mahler32.mahler_conjecture.variants.consequence) — source=Wikipedia · Mahler's conjecture would follow if Ω(3/2) exceeded 1/2: a Z-number x has all fractional parts x (3/2)ⁿ below 1/2, so Ω(3/2) ≤ 1/2.
- `lefttosolve`: [\[solved\] Mahler's 3/2 Problem — flatto lagarias pollington](https://lefttosolve.com/problems/Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington) — source=Wikipedia · Flatto, Lagarias and Pollington proved that for all rational p/q &gt; 1 in lowest terms with q ≥ 2, we have Ω(p/q) ≥ 1/p: for every θ &gt; 0, the
- `lefttosolve`: [\[solved\] Fuglede's conjecture — dim 3 or higher](https://lefttosolve.com/problems/Fuglede.FugledeConjecture.variants.dim_3_or_higher) — source=Wikipedia · Fuglede's conjecture fails in every dimension n ≥ 3: for each such n there is a bounded subset of ℝⁿ with positive Lebesgue measure that is
- `lefttosolve` (2026-11-28): [\[solved, solved-elsewhere\] Erdős Problem 933 — mahler](https://lefttosolve.com/problems/Erdos933.erdos_933.variants.mahler) — source=Erdős Problems · external=https://www.erdosproblems.com/933 · Mahler proved (a more general result that implies in particular) that 2ᵏ3^l&lt;n^(1+o(1)).
- `lefttosolve`: [\[solved\] Erdős Problem 1066 — higher dim](https://lefttosolve.com/problems/Erdos1066.erdos_1066.variants.higher_dim) — source=Erdős Problems · Pollack \[Po85\] also reports a letter from Erdős which poses the more general problem of, given n points in ℝ^d with minimum distance 1, let
- `lefttosolve`: [\[solved\] Erdős Problem 829 — mahler](https://lefttosolve.com/problems/Erdos829.variants.mahler) — source=Erdős Problems · Mahler proved (1_A ∗ 1_A)(n) ≫ (log n)^(1/4) for infinitely many n, where A is the set of perfect cubes. \[Ma35b\] Mahler, K., _On the lattice
- `lefttosolve` (2026-12-12): [\[pending, solved-elsewhere\] Directed path of length twice the minimum outdegree](https://lefttosolve.com/problems/opg-directed-cycle-of-length-twice-the-minimum-outdegree) — source=Open Problem Garden · external=https://arxiv.org/abs/2612.09406
- `lefttosolve`: [\[solved\] Tao's Optimization Constant 7a / The Irrationality Measure of π — c7a le 42](https://lefttosolve.com/problems/Constant7a.c7a_le_42) — source=Optimization Constants · The first known upper bound, proved by Mahler in \[M1953\]. This was the first proof that C_(7a) is finite, or equivalently that π is not a Li
- `lefttosolve`: [\[solved, claimed\] Mahler's conjecture](https://lefttosolve.com/problems/wp-mahler-s-conjecture) — source=Wikipedia list (not formalized) · Mahler's conjecture on the product of the volumes of a centrally symmetric convex body and its polar.
- `lefttosolve`: [\[solved\] Erdős Problem 1121 — higher dimension](https://lefttosolve.com/problems/Erdos1121.erdos_1121.variants.higher_dimension) — source=Erdős Problems · The proof of Goodman and Goodman \[GoGo45\] also generalises to higher dimensions: if B₁,…,Bₙ are balls in ℝ^d with radii r₁,…,rₙ such that no
- `lefttosolve`: [\[solved\] Erdős Problem 263 — doubly exponential all but countable](https://lefttosolve.com/problems/Erdos263.erdos_263.variants.doubly_exponential_all_but_countable) — source=Erdős Problems · Koizumi \[Ko25\] showed that aₙ = ⌊ α^(2ⁿ) ⌋ is an irrationality sequence for all but countably many α &gt; 1, in the nondecreasing sense IsWeakI
- `lefttosolve`: [\[solved\] Bugeaud Collection of Conjectures and Open Questions: Mahler's Z-numbers — measure zero](https://lefttosolve.com/problems/Bugeaud09.problem_10_9.variants.measure_zero) — source=Books · Mahler \[Mah68\] proved that the set of Z-numbers has Lebesgue measure zero.
- `lefttosolve`: [\[solved\] Bugeaud Collection of Conjectures and Open Questions: Mahler's Z-numbers — dimH lt one](https://lefttosolve.com/problems/Bugeaud09.problem_10_9.variants.dimH_lt_one) — source=Books · Flatto, Lagarias, and Pollington \[FLP95\] proved that the set of Z-numbers has Hausdorff dimension strictly less than 1.
- `lefttosolve`: [\[solved\] Erdős Problem 829 — stewart](https://lefttosolve.com/problems/Erdos829.variants.stewart) — source=Erdős Problems · Stewart improved Mahler's lower bound to (1_A ∗ 1_A)(n) ≫ (log n)^(11/13) for infinitely many n, where A is the set of perfect cubes. \[St08\]
- `openalex` (2024-07-03): [Limits of Mahler measures in multiple variables](https://doi.org/10.5802/aif.3611) — François Brunault, Antonin Guilloux, Mahya Mehrabdollahei · Annales de l’institut Fourier
- `openalex` (2020-01-01): [A Panorama on the Minoration of the Mahler Measure: from the Problem of Lehmer to its Reformulations in Topology and Geometry](https://hal.science/hal-03148129) — Jean-Louis Verger-Gaugry · HAL
- `openalex` (2019-01-01): [A Survey on the Conjecture of Lehmer and the Conjecture of Schinzel-Zassenhaus](https://hal.science/hal-02315014) — Jean-Louis Verger-Gaugry · HAL
- `openalex` (2012-08-01): [A Generalization of a Theorem of Boyd and Lawton](https://doi.org/10.71781/15472) — Zahraa Issa

<!-- prior-art-terms: {"queries":["higher Mahler measure Lalin Sinha non-reciprocal minimum X^2 - X - 1"],"declarations":["intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_le"],"constants":[]} -->
