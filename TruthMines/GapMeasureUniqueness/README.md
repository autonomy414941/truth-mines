# Unconditional Uniqueness and Quantitative Stability of the GAP (Scrooge) Measure (`OQP F20`)

For any finite-dimensional complex Hilbert space $\mathcal{H} = \mathbb{C}^d$ ($d \ge 1$) and any
density operator $\rho \in \mathcal{D}(\mathbb{C}^d)$ ($\rho \ge 0$, $\operatorname{Tr}\rho = 1$),
the **Gaussian Adjusted Projected (GAP)** measure — introduced in quantum information by Jozsa,
Robb, and Wootters (*Phys. Rev. A* **49**, 668, 1994) as the *Scrooge ensemble* minimizing
accessible information, and in quantum statistical mechanics by Goldstein, Lebowitz, Tumulka, and
Zanghì (*J. Stat. Phys.* **125**, 1193–1221, 2006) as the canonical thermal conditional
wave-function distribution — is constructed in three steps:

1. Sample $z \sim G(\rho) = \mathcal{CN}(0, \rho)$ on $\mathbb{C}^d$ (pushforward of standard
   circularly symmetric complex Gaussian $\mathcal{CN}(0, I_d)$ under $\sqrt{\rho}$).
2. Reweight by the quadratic density $\|z\|^2$ to form the Gaussian Adjusted measure
   $\mathrm{GA}(\rho)(\mathrm{d}z) = \|z\|^2\, G(\rho)(\mathrm{d}z)$.
3. Project radially onto the unit sphere $\mathbb{S}(\mathbb{C}^d)$ via $z \mapsto z / \|z\|$ to
   obtain $\mathrm{GAP}(\rho)$ (`gapMeasure ρ`).

Goldstein, Lebowitz, Tumulka, and Zanghì (2006, §6.2 and §8.2; see also Tumulka, *Rep. Math.
Phys.* **86**, 303, 2020, and Agote and Roncaglia, `arXiv:2611.36309`, 2026) proved that
$\mathrm{GAP}$ satisfies three fundamental structural laws:

- **(1) Density-operator recovery (first moment)**:
  $$\int_{\mathbb{S}(\mathbb{C}^d)} \psi_i \overline{\psi_j}\, \mu(\rho)(\mathrm{d}\psi) = \rho_{ij}.$$
- **(2) Unitary covariance**:
  $$U_* \mu(\rho) = \mu(U \rho U^*)\quad \forall\, U \in U(d).$$
- **(3) Born-rule conditional wave-function heredity**: for every bipartite product state
  $\rho_1 \otimes \rho_2$ on $\mathbb{C}^{d_1} \otimes \mathbb{C}^{d_2}$ and every orthonormal
  basis $B = (b_1, \dots, b_{d_2})$ of $\mathbb{C}^{d_2}$, measuring the second subsystem in $B$
  on $\Psi \sim \mu(\rho_1 \otimes \rho_2)$ with Born outcome weight $\|\langle b_j | \Psi \rangle_2\|^2$
  and post-measurement state $\langle b_j | \Psi \rangle_2 / \|\langle b_j | \Psi \rangle_2\|$
  yields marginal conditional wave-function distribution equal to $\mu(\rho_1)$.

In **Theorem 2 of GLTZ (2006)**, uniqueness of $\mathrm{GAP}$ under Properties (1)–(3) required an
explicit **weak-continuity hypothesis** on the map $\rho \mapsto \mu(\rho)$ so that degenerate and
rational-spectrum states could be approximated from dense non-degenerate rational families.
**Open Quantum Problems F20** (`https://openquantumproblems.com/p/F20`) asks whether $\mathrm{GAP}$
is uniquely determined by Properties (1)–(3) **with no continuity or regularity assumption on
$\rho \mapsto \mu(\rho)$**, together with two sharpenings:

1. **Product-basis-only sharpening**: whether uniqueness without continuity still holds when
   Born-rule heredity is tested **solely** in product orthonormal bases
   $B_0 \otimes \cdots \otimes B_m$ on $\rho_1 \otimes \rho^{\otimes(m+1)}$ (never entangled
   environment bases).
2. **Quantitative non-asymptotic stability sharpening**: whether approximate satisfaction of
   Properties (1)–(3) with errors $(\varepsilon_1, \varepsilon_2, \varepsilon_3)$ implies an
   explicit quantitative bound on the distance between $\mu(\rho)$ and $\mathrm{GAP}(\rho)$ across
   all states $\rho \in \mathcal{D}(\mathbb{C}^d)$.

## Summary of Formal Results

This package provides a self-contained, axiom-clean formalization in Lean 4 (`propext`,
`Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`) settling **Open Quantum
Problems F20** and both open sharpenings:

1. **Existence and Non-Vacuity Across All Finite Dimensions and Ranks**
   (`gapMeasure_isHereditaryCovariantFamily`):
   `gapMeasure` satisfies Properties (1), (2), and (3) unconditionally for all $d \ge 1$ and all
   density matrices $\rho$ (including rank-deficient and pure states).
2. **Unconditional Uniqueness Under Product-Basis Heredity Alone**
   (`eq_gapMeasure_of_isProductHereditaryCovariantFamily`,
   `eq_gapMeasure_of_isHereditaryCovariantFamily`,
   `isProductHereditaryCovariantFamily_iff_eq_gapMeasure`,
   `isHereditaryCovariantFamily_iff_eq_gapMeasure`):
   **With zero continuity or measurability hypothesis on $\rho \mapsto \mu(\rho)$**, any family
   satisfying Properties (1), (2), and product-basis Born heredity equals `gapMeasure` identically
   for every $d \ge 1$ and every $\rho \in \mathcal{D}(\mathbb{C}^d)$.
3. **Uniform State-Independent Non-Asymptotic Quantitative Stability**
   (`boundedLipschitzDist_le_uniformCopyStabilityBound`,
   `boundedLipschitzDist_le_uniformStabilityBound`,
   `exists_uniform_delta_approxProductHereditary`):
   In the bounded-Lipschitz metric $d_{\mathrm{BL}}$ on $\mathcal{P}(\mathbb{S}(\mathbb{C}^d))$
   (proved to separate all probability measures via `boundedLipschitzDist_eq_zero_iff`), every
   $(\varepsilon_1, \varepsilon_2, \varepsilon_3)$-approximate product-basis hereditary covariant
   family (`IsApproxProductHereditaryCovariantFamily`) satisfies
   $$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     \varepsilon_3 + 5\varepsilon_2 +
     8\sqrt{d\sqrt{\varepsilon_1} + 2\varepsilon_1} +
     4\sqrt{\sqrt{3 d \varepsilon_1}}$$
   **uniformly across all $\rho \in \mathcal{D}(\mathbb{C}^d)$** (pure, rank-deficient, near-pure,
   and full-rank mixed states alike, with zero blow-up near pure states), together with the
   dimension-free Powers–Størmer continuity bound
   $$d_{\mathrm{BL}}\bigl(\mathrm{GAP}(\sigma),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     4\,\|\sqrt{\sigma} - \sqrt{\rho}\|_{\mathrm{HS}}$$
   (`boundedLipschitzDist_gapMeasure_le`).

## Proof Architecture

Instead of approximating arbitrary states from dense rational-spectrum interiors via continuity of
$\rho \mapsto \mu(\rho)$, our proof works **pointwise at a single fixed state $\rho$** using only
homogeneous self-extensions $\rho \otimes \rho^{\otimes(m+1)}$:

1. **Spectral Reduction and Scalar-Phase Averaging for Pure / Near-Pure States**:
   By Hermitian spectral diagonalization (`DensityMatrix.exists_unitary_conj_diag`) and unitary
   covariance, the problem reduces to diagonal $\rho = \operatorname{diag}(p_1, \dots, p_d)$.
   Scalar phase unitaries $e^{\mathrm{i}\theta} I_d$ commute with *every* density matrix
   (`conj_scalarUnitary`). Averaging over $U(1)$ Haar measure yields the quantitative near-pure
   bound (`abs_integral_sub_pure_gapMeasure_le`)
   $$\left|\int f\,\mathrm{d}\mu(\rho) - \int f\,\mathrm{d}\mathrm{GAP}(\rho)\right|
     \le \varepsilon_2 + \sqrt{2(1 - p_{a_0} + \varepsilon_1)} + 4\sqrt{2(1 - p_{a_0})},$$
   which immediately forces exact uniqueness $\mu(\rho) = \mathrm{GAP}(\rho)$ on all pure states
   ($p_{a_0} = 1$) using Properties (1) and (2) alone (`eq_gapMeasure_of_pure_diag`).
2. **Homogeneous $(m+1)$-Copy DFT Product-Basis Block-Haar–Gaussian Coupling**:
   On the $(m+2)$-copy tensor space $\mathbb{C}^d \otimes (\mathbb{C}^d)^{\otimes(m+1)}$ with state
   $\rho_{\mathrm{tot}} = \rho^{\otimes(m+2)} = \operatorname{diag}(\prod_{t=0}^{m+1} p_{i_t})$,
   every computational basis tuple $(i_0, \dots, i_{m+1})$ with fixed empirical count histogram
   $w : \mathrm{Fin}\,d \to \mathbb{N}$ ($\sum_a w(a) = m + 2$) shares the **exact same eigenvalue**
   $\prod_a p_a^{w(a)}$ — regardless of whether $p_1, \dots, p_d$ are rational, irrational,
   degenerate, or zero (`TensorPowerFibers.lean`).
   - Block-diagonal unitaries $U = \bigoplus_w U_w$ across the inhabited histogram fibers
     `Fiber d m w` commute identically with $\rho_{\mathrm{tot}}$
     (`conj_blockUnitary_kron_tensorPow_diag`).
   - Measuring the $(m+1)$ environment copies in the **product discrete Fourier transform basis**
     $\mathrm{DFT}_d^{\otimes(m+1)}$ (`dftProdFrame d m`, every entry having flat modulus squared
     $d^{-(m+1)}$) and averaging $\Psi \sim \mu(\rho_{\mathrm{tot}})$ over independent fiber Haar
     unitaries $U_w \sim \mathrm{Haar}(U(\mathrm{Fiber}(w)))$ replaces each fiber direction by an
     independent normalized complex Gaussian (`map_unitaryRightHaar_apply_eq`,
     `integral_blockUnitary_haar_eq_gaussian`).
   - Coupling the normalized fiber directions to unnormalized complex Gaussians via the radial
     concentration bound $\mathbb{E}[\|z/\|z\| - |F|^{-1/2} z\|^2] \le 1/|F|$
     (`integral_norm_proj_sub_scaled_sq_le`), every non-monochromatic fiber satisfies
     $|\mathrm{Fiber}(w)| \ge m + 2$ (`card_fiber_ge_of_nonmono`), while monochromatic fibers have
     total first-moment weight $\sum_a p_a^{m+2}$.
   - Under the flat-modulus DFT product contractions, the unnormalized coupled Gaussian state has
     exact conditional Born law $\mathrm{GAP}(\operatorname{diag}(\hat{p}(\Psi)))$ where
     $\hat{p}_a(\Psi)$ is the quantum empirical frequency (`integral_ψTilde_eq_gapMeasure_empFreq`),
     whose distance to $\mathrm{GAP}(\operatorname{diag}(p))$ is controlled via Powers–Størmer
     continuity and exact multinomial variance $\sum_a p_a(1 - p_a)/(m + 2) \le 1/(m + 2)$
     (`abs_integral_sub_gapMeasure_of_dft_heredity_le`).
3. **Uniform Bernoulli Crossover Across the Entire State Space**:
   For exact uniqueness on any non-pure state ($\max_a p_a < 1$), $\sum_a p_a^{m+2} \to 0$ and
   $1/(m+2) \to 0$ as $m \to \infty$, forcing $\mu(\rho) = \mathrm{GAP}(\rho)$. For uniform
   state-independent quantitative stability (`QuantitativeStability.lean`), splitting at the
   purity threshold $1 - \max_a p_a \le \eta := (m + 2)^{-1/2}$ combines the near-pure $U(1)$
   estimate with the elementary `log`-free Bernoulli decay
   $p_a^{m+2} \le ((m + 2)\eta)^{-1} = (m + 2)^{-1/2}$ on $p_a \le 1 - \eta$, eliminating all
   singularities as $\max_a p_a \to 1^-$ and optimizing $m = \lceil 1/\varepsilon_1 \rceil$.

## Module Layout

| File | Description |
| :--- | :--- |
| `Defs.lean` | Hilbert spaces, unit spheres, density operators, tensor products, orthonormal frames, Born-rule conditional measure `bornConditionalMeasure`, `stdComplexGaussian`, `complexGaussian`, `gaMeasure`, `gapMeasure`, `IsHereditaryCovariantFamily`, `IsProductHereditaryCovariantFamily` |
| `UnitaryHaar.lean` | Compact topological group instances on `Matrix.unitaryGroup ι ℂ`, right-invariant Haar probability measure `unitaryRightHaar`, complex Householder reflections, and sphere transitivity `exists_unitary_apply_eq` |
| `ComplexGaussian.lean` | Unitary invariance and `{0}`-atomlessness of `stdComplexGaussianI`, Haar–Gaussian sphere bridge `map_unitaryRightHaar_apply_eq`, fourth radial moment and radial projection concentration `integral_norm_proj_sub_scaled_sq_le`, characteristic functions, and partial-inner-product Gaussian marginals |
| `GapProperties.lean` | Spectral reduction `DensityMatrix.exists_unitary_conj_diag`, quadratic-Lipschitz bound `abs_homogExt_sub_le`, existence theorem `gapMeasure_isHereditaryCovariantFamily`, Powers–Størmer continuity `abs_integral_gapMeasure_sub_le`, and bounded-Lipschitz measure separation `unitSphere_measure_ext_of_lipschitz` |
| `TensorPowerFibers.lean` | Single-copy and $(m+1)$-copy product DFT frames `dftFrame` / `dftProdFrame`, flat-modulus law `norm_sq_dftProdFrame_apply`, empirical count histograms `ActiveHist d m`, inhabited fibers `Fiber d m w`, commuting block unitaries `conj_blockUnitary_kron_tensorPow_diag`, fiber cardinality lower bounds `card_fiber_ge_of_nonmono`, and multinomial variance `sum_multinomial_var_eq` |
| `Uniqueness.lean` | Scalar-phase near-pure estimate `abs_integral_sub_pure_gapMeasure_le`, pure-state uniqueness `eq_gapMeasure_of_pure_diag`, finite-$m$ DFT product-basis coupling bound `abs_integral_sub_gapMeasure_of_dft_heredity_le`, and unconditional uniqueness theorems `eq_gapMeasure_of_isProductHereditaryCovariantFamily` and `eq_gapMeasure_of_isHereditaryCovariantFamily` |
| `QuantitativeStability.lean` | Bounded-Lipschitz metric `boundedLipschitzDist` (`boundedLipschitzDist_eq_zero_iff`), approximate ensemble classes `IsApproxProductHereditaryCovariantFamily` / `IsApproxHereditaryCovariantFamily`, copy-indexed and closed-form state-uniform stability bounds `boundedLipschitzDist_le_uniformCopyStabilityBound` and `boundedLipschitzDist_le_uniformStabilityBound` |

## Verification

```bash
lake build \
  TruthMines.GapMeasureUniqueness.Defs \
  TruthMines.GapMeasureUniqueness.UnitaryHaar \
  TruthMines.GapMeasureUniqueness.ComplexGaussian \
  TruthMines.GapMeasureUniqueness.GapProperties \
  TruthMines.GapMeasureUniqueness.TensorPowerFibers \
  TruthMines.GapMeasureUniqueness.Uniqueness \
  TruthMines.GapMeasureUniqueness.QuantitativeStability

python3 -E -B tools/verify_lean.py --compiled --require-compiled --require-theorems \
  TruthMines/GapMeasureUniqueness/*.lean
```

## References

- R. Jozsa, D. Robb, and W. K. Wootters, *Lower bound for accessible information in quantum
  mechanics*, Phys. Rev. A **49**, 668–677 (1994).
- S. Goldstein, J. L. Lebowitz, R. Tumulka, and N. Zanghì, *On the distribution of the wave
  function for systems in thermal equilibrium*, J. Stat. Phys. **125**, 1193–1221 (2006),
  `arXiv:quant-ph/0309021`.
- R. Tumulka, *Thermal equilibrium of wave functions: Some open questions*, Rep. Math. Phys.
  **86**, 303–314 (2020), `arXiv:2004.14226`; see also `arXiv:2602.19993v2` (2026).
- A. Agote and A. J. Roncaglia, *Generalized Scrooge ensembles and hereditary wave-function
  distributions*, `arXiv:2611.36309` (2026).
- *Open Quantum Problems*, Problem F20: *Uniqueness of the GAP measure without continuity*,
  `https://openquantumproblems.com/p/F20`.
