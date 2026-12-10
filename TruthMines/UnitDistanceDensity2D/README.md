# Planar Unit-Distance-Avoiding Upper Density and Measurable Hadwiger–Nelson (`TruthMines.UnitDistanceDensity2D`)

Let $m_1(\mathbb{R}^2)$ (`unitDistanceSupremeDensity`) denote the supremum of centered-square upper densities

$$\overline{d}(A) = \limsup_{L \to \infty} \frac{\operatorname{vol}(A \cap [-L/2, L/2]^2)}{L^2}$$

over all Lebesgue-measurable subsets $A \subseteq \mathbb{R}^2$ with no two points at Euclidean distance $1$ (**Erdős Problem #232**). By Falconer's measurable density inequality, any cover of $\mathbb{R}^2$ by $k$ Lebesgue-measurable unit-distance-avoiding sets satisfies $k \ge 1 / m_1(\mathbb{R}^2)$, linking $m_1(\mathbb{R}^2)$ directly to the measurable Hadwiger–Nelson chromatic number $\chi_m(\mathbb{R}^2)$.

## Proved Theorems and Non-Weakening Spectral Dual Architecture

All modules compile in Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

- `Defs.lean`: Centered-square upper density `upperSquareDensity`, supreme planar unit-distance-avoiding density `unitDistanceSupremeDensity` ($m_1(\mathbb{R}^2)$), inner-regularity reduction to compact subsets inside a periodized box of side $L + 2$ (`upperSquareDensity_le_of_compact_volume_bound`, `unitDistanceSupremeDensity_le_of_compact_volume_bound`), and Falconer's measurable chromatic lower bound (`one_le_card_mul_unitDistanceSupremeDensity_of_cover`, `measurable_unitDistanceAvoiding_cover_succ_le_of_lt_inv`).
- `Periodization.lean`: Compactness upgrade from unit-distance avoidance to a thickened open interval $(1 - \eta, 1 + \eta)$ (`exists_thickened_unit_distance_gap`), embedding onto `UnitAddTorus (Fin 2)` with Haar probability measure $\operatorname{vol}(K) / (L + 2)^2$ (`integral_indicator_scaledTorusSet`), and periodic torus shift avoidance (`scaledTorusSet_disjoint_shift`, `scaledTorusSet_disjoint_unit_shift`).
- `BesselKernels.lean`: Hansen–Bessel integral definition of $J_n(x)$, explicit planar orthogonal group action `orthoMap (σ : Bool) (θ : ℝ)` ($R_\theta \circ \operatorname{diag}(1, (-1)^\sigma)$) with orientation-preserving angle translation under left multiplication (`orthoMap_comp`), and exact $S^1$ rotational averaging (`rotational_average_cos_inner_eq_besselJ_zero`):
  $$\frac{1}{2\pi} \int_0^{2\pi} \cos\langle \xi, T_{\sigma, \theta} h\rangle\,d\theta = J_0(\|\xi\|\,\|h\|).$$
- `PlanarIsometry.lean`: Planar finite isometry extension theorem (`exists_planar_isometry_of_sqDist_eq`), showing that any two indexed tuples $p, q : \operatorname{Fin} k \to \mathbb{R}^2$ with equal pairwise squared distances differ by an $O(2)$ transformation plus translation, and exact $O(2) \ltimes \mathbb{T}^2$ joint membership moment invariance (`o2TorusExpectation_congruent_eq`), formalizing Proposition 3 of Ambrus, Csiszárik, Matolcsi, Varga, and Zsámboki (*Math. Program.* 207, 2024).
- `SpectralDual.lean`: 2-torus Parseval autocorrelation (`torus_autocorrelation_hasSum`), isotropic Bessel $J_0$ pair expectation (`o2_pair_expectation_eq_tsum`), external integer Boolean quadric cut nonnegativity $S_b(S_b - 1) \ge 0$ (`planarBooleanCut_spectral_nonneg`), and the unified non-weakening spectral dual reduction (`upperSquareDensity_le_of_ambrusBooleanCert`, `unitDistanceSupremeDensity_le_of_ambrusBooleanCert`).
- `Questions.lean`: `#frontier` registrations (`@[open_question]`) for the settled Falconer and Ambrus–Boolean-cut dual reductions alongside the headline open conjectures and record target ($m_1(\mathbb{R}^2) \le 3044 / 12500 = 0.24352 < 267758145789 / 1099511627776$, Erdős Problem #232 toward Croft's $0.229365$ tortoise construction $m_1(\mathbb{R}^2) \le 23 / 100$, the uncertified `483 / 2000 = 0.2415` Rényi threshold, and the open seven-color Hadwiger–Nelson conjecture $\chi(\mathbb{R}^2) \ge 7$).

## Prior Work & Attribution

- **H. T. Croft**, *Incidence incidents*, *Eureka* **30** (1967), 22–26: tortoise lower bound $m_1(\mathbb{R}^2) \ge 0.229365$.
- **K. J. Falconer**, *The realization of distances in measurable subsets covering $\mathbb{R}^n$*, *J. Combin. Theory Ser. A* **31** (1981), 184–189: $\chi_m(\mathbb{R}^2) \ge 5$ and $\chi_m(\mathbb{R}^2) \cdot m_1(\mathbb{R}^2) \ge 1$.
- **Gergely Ambrus, Adrián Csiszárik, Máté Matolcsi, Dániel Varga, and Pál Zsámboki**, *The density of planar sets avoiding unit distances*, *Mathematical Programming* **207** (2024), 303–327 ([`arXiv:2207.14179`](https://arxiv.org/abs/2207.14179)): $m_1(\mathbb{R}^2) \le 0.2470$ via a $23$-point $\mathbb{Q}(\sqrt{3}, \sqrt{11})$ inclusion–exclusion and congruence LP.
- **Carson Crocker**, *Upper bounds on unit-distance-avoiding densities*, Zenodo v1.1 (Nov 2, 2026), [`10.5281/zenodo.23887544`](https://doi.org/10.5281/zenodo.23887544): $m_1(\mathbb{R}^2) \le 0.246856984272$; refined with external rational Boolean cuts in `experiments/planar-unit-distance-density` to $1234191 / 5000000 = 0.2468382$.
- **Dániel Varga (Rényi Institute AI group)**, *Solving a conjecture of Erdős* ([blog announcement](https://ai.renyi.hu/posts/solving-erdos-conjecture/), Dec 2023): announced $m_1(\mathbb{R}^2) \le 0.2415$ without a released paper, configuration, or certificate.
- **OpenAI**, *The Euclidean plane is not five-colorable* ([preprint](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/paper.pdf), Sep 23, 2026): establishes $\chi(\mathbb{R}^2) \ge 6$ (hence $\chi_m(\mathbb{R}^2) \ge 6$), leaving $\chi(\mathbb{R}^2) \in \{6, 7\}$ open.
- **Sergi Galán**, *A new upper bound for the density of planar sets avoiding unit distances*, [`decalion89/chromatic-number-of-the-plane`](https://github.com/decalion89/chromatic-number-of-the-plane) (Oct 11, 2026, MIT License): 31-point $\mathbb{Q}(\sqrt{3}, \sqrt{11})$ configuration `X₃₁` and rational/Arb certificate $m_1(\mathbb{R}^2) \le 267758145789 / 1099511627776 \approx 0.243524615$.

## Verification

```bash
python3 -E -B tools/verify_lean.py --compiled TruthMines/UnitDistanceDensity2D/*.lean
python3 -E -B tools/check_submission.py --diff fork/main
```
