# Uniform Three-Error Quantitative Stability and Self-Copy DFT Characterization of Finite-Dimensional GAP (Scrooge) Measures

For any **finite-dimensional** complex Hilbert space $\mathcal{H} = \mathbb{C}^d$ ($d \ge 1$) and
any density operator $\rho \in \mathcal{D}(\mathbb{C}^d)$ ($\rho \ge 0$, $\operatorname{Tr}\rho = 1$),
the **Gaussian Adjusted Projected (GAP)** measure — introduced in quantum information by Jozsa,
Robb, and Wootters (*Phys. Rev. A* **49**, 668, 1994) as the *Scrooge ensemble* minimizing
accessible information, and in quantum statistical mechanics by Goldstein, Lebowitz, Tumulka, and
Zanghì (*J. Stat. Phys.* **125**, 1193–1221, 2006) as the canonical thermal conditional
wave-function distribution — is constructed in three steps:

1. Sample $z \sim G(\rho) = \mathcal{CN}(0, \rho)$ on $\mathbb{C}^d$, the pushforward under
   $\sqrt{\rho}$ of the standard circularly symmetric complex Gaussian $\mathcal{CN}(0, I_d)$
   (`stdComplexGaussian d`, defined by scaling the real $2d$-dimensional standard Gaussian
   $N(0, I_{2d})$ by $1/\sqrt{2}$ so each complex coordinate has independent $N(0, 1/2)$ real and
   imaginary parts, $\mathbb{E}[|z_i|^2] = 1$, and real-inner-product characteristic function
   $\mathbb{E}[\exp(\mathrm{i}\operatorname{Re}\langle z, t\rangle)] = \exp(-\|t\|^2 / 4)$).
2. Reweight by the quadratic density $\|z\|^2$ to form the Gaussian Adjusted measure
   $\mathrm{GA}(\rho)(\mathrm{d}z) = \|z\|^2\, G(\rho)(\mathrm{d}z)$.
3. Project radially onto the unit sphere $\mathbb{S}(\mathbb{C}^d)$ via $z \mapsto z / \|z\|$ to
   obtain $\mathrm{GAP}(\rho)$ (`gapMeasure ρ`).

Goldstein, Lebowitz, Tumulka, and Zanghì (2006, §6.2 and §8.2) proved that $\mathrm{GAP}$ satisfies
three structural postulates:

- **(1) Density-operator recovery (first moment / barycenter)**:
  $$\int_{\mathbb{S}(\mathbb{C}^d)} \psi_i \overline{\psi_j}\, \mu(\rho)(\mathrm{d}\psi) = \rho_{ij}.$$
- **(2) Unitary covariance**:
  $$U_* \mu(\rho) = \mu(U \rho U^*)\quad \forall\, U \in U(d).$$
- **(3) Born-rule conditional wave-function heredity**: for every bipartite product state
  $\rho_1 \otimes \rho_2$ on $\mathbb{C}^{d_1} \otimes \mathbb{C}^{d_2}$ and every orthonormal
  basis $B = (b_1, \dots, b_{d_2})$ of $\mathbb{C}^{d_2}$, measuring the second subsystem in $B$
  on $\Psi \sim \mu(\rho_1 \otimes \rho_2)$ with Born outcome probability
  $\|\langle b_j | \Psi \rangle_2\|^2$ and normalized conditional state
  $\langle b_j | \Psi \rangle_2 / \|\langle b_j | \Psi \rangle_2\|$ yields marginal wave-function
  distribution equal to $\mu(\rho_1)$.

**Scope (finite-dimensional Hilbert spaces $\mathbb{C}^d$, $d \ge 1$).** While *Open Quantum
Problems F20* (`https://openquantumproblems.com/p/F20`) formulates uniqueness and quantitative
stability across all separable complex Hilbert spaces (including infinite-dimensional spaces and
infinite-rank trace-class states), every definition and theorem in this package is strictly
finite-dimensional (`CHilbert d = ℂ^d`, `DensityMatrix d`, `MeasureFamily` quantifying over finite
$d \ge 1$).

## Relation to Prior Work (Especially Nistal, `aiXiv:2612.04111`)

- **Exact uniqueness without continuity**: GLTZ (2006, Theorem 2) proved uniqueness of $\mathrm{GAP}$
  under Properties (1)–(3) assuming weak continuity of $\rho \mapsto \mu(\rho)$; Tumulka (*Rep.
  Math. Phys.* **86**, 303–313, 2020; *GAP Measures and Wave Function Collapse*,
  `arXiv:2602.19993v2`, 2026) established trace-norm-to-weak continuity of the $\mathrm{GAP}$
  construction itself; and Agote and Roncaglia (*Maximum Rényi entropy principle for the Scrooge
  ensemble from local filtering*, `arXiv:2611.36309`, 2026) characterized the full-rank
  finite-dimensional Scrooge ensemble via covariance under invertible local filters. Most recently,
  **J. Nistal (*Which bath measurements determine the Scrooge ensemble?*, `aiXiv:2612.04111`,
  12 December 2026, Theorems 1–2)** (noting also J. Gu's archived OQP F20 unrestricted uniqueness
  note) characterized which *fixed state-independent collections* $\mathcal{T} = \{(\tau, Y)\}$ of
  bath tests determine $\mathrm{GAP}$ without continuity on separable Hilbert spaces: uniqueness at
  all states holds if and only if the multiplicative group $G(\mathcal{T})$ of jointly visible
  positive bath eigenvalue ratios equals $\mathbb{R}_{>0}$ (for example, all diagonal qubit baths
  measured in the Hadamard basis). Accordingly, unrestricted discontinuity-free uniqueness is
  already known in the unformalized literature and is **not** claimed here as a newly solved open
  problem.
- **Comparison on quantitative stability (our primary novel contribution)**:
  In Nistal (`aiXiv:2612.04111`, §6–7, pp. 19–20), Properties (1) and (2) are assumed **exact**
  ($\varepsilon_1 = \varepsilon_2 = 0$), Theorem 15 constructs continuous rules proving that
  one-step tests of sublinear bath rank $r = o(d)$ cannot yield dimension-free uniform stability,
  and the uniform stability bound on $\mathbb{C}^d$ for approximate two-qubit tests (p. 20)
  **assumes an a priori common trace-norm continuity modulus**
  $d_{\mathrm{BL}}(\mu_\rho, \mu_\sigma) \le \omega(\|\rho - \sigma\|_1)$ with
  $\omega(\delta) \to 0$. Here, **with no continuity or measurability assumption on
  $\rho \mapsto \mu(\rho)$**, we establish an explicit, closed-form, state-uniform bounded-Lipschitz
  stability estimate (`boundedLipschitzDist_le_uniformStabilityBound`) allowing **simultaneous
  errors $(\varepsilon_1, \varepsilon_2, \varepsilon_3)$ in all three postulates**, tested on
  homogeneous self-copies up to copy count $m = \lceil 1/\varepsilon_1 \rceil$ (replica dimension
  $d^{m+2}$).
- **Genuinely restricted self-copy DFT product-basis heredity**:
  Both our three-error stability theorem and its zero-error uniqueness specialization require
  Born-rule heredity **solely** when a system in state $\rho \in \mathcal{D}(\mathbb{C}^d)$ is
  coupled to homogeneous i.i.d. replicas $\rho^{\otimes(m+1)}$ of **the same state $\rho$** and the
  environment is measured in the **single fixed canonical discrete Fourier transform product basis**
  $\mathrm{DFT}_d^{\otimes(m+1)}$ (`dftProdFrame d m`; see `IsSelfCopyDFTHereditaryCovariantFamily`
  and `IsApproxSelfCopyDFTHereditaryCovariantFamily`). Unlike unrestricted multi-copy heredity,
  setting $m = 0$ yields only $\rho \otimes \rho$ measured in the single fixed basis
  $\mathrm{DFT}_d$, and unitary covariance conjugates system and bath simultaneously, so neither
  independent bath states $\rho_2 \neq \rho$ nor arbitrary measurement bases can be synthesized.

## Summary of Machine-Checked Results

All proofs are self-contained in Lean 4 (`propext`, `Classical.choice`, `Quot.sound` only; zero
`sorry`, zero `native_decide`):

1. **Uniform State-Independent Non-Asymptotic Three-Error Quantitative Stability on $\mathbb{C}^d$**
   (`boundedLipschitzDist_le_uniformCopyStabilityBound`,
   `boundedLipschitzDist_le_uniformStabilityBound`,
   `exists_uniform_delta_approxSelfCopyDFTHereditary`):
   In the bounded-Lipschitz metric $d_{\mathrm{BL}}$ on $\mathcal{P}(\mathbb{S}(\mathbb{C}^d))$
   (proved to separate all probability measures via `boundedLipschitzDist_eq_zero_iff`), let $\mu$
   be any family satisfying `IsApproxSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃` uniformly
   across finite dimensions:
   - **First-moment trace-norm tolerance $\varepsilon_1$**: for every finite $D \ge 1$,
     $\sigma \in \mathcal{D}(\mathbb{C}^D)$, and orthonormal frame $B$ of $\mathbb{C}^D$,
     $$\sum_{k=1}^D \Bigl|\mathbb{E}_{\psi \sim \mu(\sigma)}\bigl[|\langle B_k, \psi\rangle|^2\bigr] - \langle B_k, \sigma B_k\rangle\Bigr| \le \varepsilon_1,$$
     which we prove in `forall_frame_first_moment_le_iff_traceNorm_le` to be **identically
     equivalent** to the Schatten-1 / trace-norm barycenter bound
     $\|\mathbb{E}_{\psi \sim \mu(\sigma)}[|\psi\rangle\langle\psi|] - \sigma\|_1 \le \varepsilon_1$;
   - **Unitary-covariance tolerance $\varepsilon_2$**:
     $d_{\mathrm{BL}}(U_* \mu(\sigma), \mu(U \sigma U^*)) \le \varepsilon_2$ for all $U \in U(D)$;
   - **Self-copy DFT heredity tolerance $\varepsilon_3$**:
     $d_{\mathrm{BL}}(\mathrm{bornConditionalMeasure}(\mathrm{DFT}_D^{\otimes(m+1)}, \mu(\sigma \otimes \sigma^{\otimes(m+1)})), \mu(\sigma)) \le \varepsilon_3$
     for all $m \in \mathbb{N}$.

   Then for **every** $d \ge 1$ and **every** $\rho \in \mathcal{D}(\mathbb{C}^d)$ (using $\mu$ at
   dimension $d$ and at homogeneous replica dimension $d^{m+2}$ with $m = \lceil 1/\varepsilon_1 \rceil$,
   with zero continuity assumption on $\rho \mapsto \mu(\rho)$ and zero blow-up near pure states),
   $$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     \varepsilon_3 + 5\varepsilon_2 +
     8\sqrt{d\sqrt{\varepsilon_1} + 2\varepsilon_1} +
     4\sqrt{\sqrt{3 d \varepsilon_1}}.$$
2. **Dimension-Free Powers–Størmer Continuity of $\mathrm{GAP}$ in Bounded-Lipschitz Distance**
   (`boundedLipschitzDist_gapMeasure_le`, `boundedLipschitzDist_gapMeasure_diag_le_l1`):
   $$d_{\mathrm{BL}}\bigl(\mathrm{GAP}(\sigma),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     4\,\|\sqrt{\sigma} - \sqrt{\rho}\|_{\mathrm{HS}}
     \quad\forall\, d \ge 1,\; \sigma, \rho \in \mathcal{D}(\mathbb{C}^d).$$
3. **Existence, Non-Vacuity, and Exact Finite-Dimensional Self-Copy DFT Characterization**
   (`gapMeasure_isHereditaryCovariantFamily`,
   `gapMeasure_isApproxHereditaryCovariantFamily`,
   `eq_gapMeasure_of_isSelfCopyDFTHereditaryCovariantFamily`,
   `isSelfCopyDFTHereditaryCovariantFamily_iff_eq_gapMeasure`,
   `isHereditaryCovariantFamily_iff_eq_gapMeasure`):
   `gapMeasure` satisfies exact Properties (1)–(3) for all $d \ge 1$ and all
   $\rho \in \mathcal{D}(\mathbb{C}^d)$ (including rank-deficient and pure states), and at
   $(\varepsilon_1, \varepsilon_2, \varepsilon_3) = (0, 0, 0)$ is uniquely characterized among
   finite-dimensional families without continuity even under self-copy DFT product-basis heredity
   alone (`IsSelfCopyDFTHereditaryCovariantFamily`).

## Proof Architecture

1. **Spectral Reduction and $U(1)$ Scalar-Phase Averaging Near Pure States**:
   By spectral diagonalization (`DensityMatrix.exists_unitary_conj_diag`), approximate unitary
   covariance reduces arbitrary $\rho \in \mathcal{D}(\mathbb{C}^d)$ to diagonal
   $\rho_{\mathrm{diag}} = \operatorname{diag}(p_1, \dots, p_d)$ at bounded-Lipschitz cost
   $\varepsilon_2$. Scalar phase unitaries $e^{\mathrm{i}\theta} I_d$ commute with every density
   matrix (`conj_scalarUnitary`); averaging over $U(1)$ Haar measure yields the near-pure estimate
   (`abs_integral_sub_pure_gapMeasure_le`)
   $$\left|\int f\,\mathrm{d}\mu(\rho_{\mathrm{diag}}) -
     \int f\,\mathrm{d}\mathrm{GAP}(\rho_{\mathrm{diag}})\right|
     \le \varepsilon_2 + \sqrt{2(1 - p_{a_0} + \varepsilon_1)} + 4\sqrt{2(1 - p_{a_0})}.$$
2. **Homogeneous $(m+1)$-Copy DFT Product-Basis Block-Haar–Gaussian Coupling**:
   On $\rho_{\mathrm{tot}} = \rho_{\mathrm{diag}}^{\otimes(m+2)}$, all computational basis tuples
   sharing an empirical count histogram $w$ (`ActiveHist d m`) have identical eigenvalue
   $\prod_a p_a^{w(a)}$ regardless of spectral rationality or rank (`TensorPowerFibers.lean`).
   Block-diagonal unitaries $U = \bigoplus_w U_w$ across the inhabited fibers `Fiber d m w` commute
   identically with $\rho_{\mathrm{tot}}$ (`conj_blockUnitary_kron_tensorPow_diag`). Measuring the
   $(m+1)$ environment copies in $\mathrm{DFT}_d^{\otimes(m+1)}$ (`dftProdFrame d m`, flat entrywise
   modulus squared $d^{-(m+1)}$), averaging over independent fiber Haar unitaries
   (`map_unitaryRightHaar_apply_eq`), coupling normalized fiber vectors to unnormalized complex
   Gaussians (`integral_norm_proj_sub_scaled_sq_le` with $|\mathrm{Fiber}(w)| \ge m + 2$ on all
   non-monochromatic fibers), and bounding empirical-frequency fluctuations via Powers–Størmer
   continuity and multinomial variance (`sum_multinomial_var_eq`) yields the non-asymptotic three-error
   estimate `abs_integral_sub_gapMeasure_of_dft_heredity_le`.
3. **Uniform Bernoulli Crossover Across All Purity Regimes**:
   Splitting at $1 - \max_a p_a \le \eta := (m + 2)^{-1/2}$ pairs the near-pure $U(1)$ bound with
   `log`-free Bernoulli decay $p_a^{m+2} \le ((m + 2)\eta)^{-1} = (m + 2)^{-1/2}$ on
   $p_a \le 1 - \eta$ (`pow_le_one_div_mul_of_le_one_sub`), giving the state-uniform copy-indexed
   bound `boundedLipschitzDist_le_uniformCopyStabilityBound` for every $m \in \mathbb{N}$. Choosing
   $m = \lceil 1/\varepsilon_1 \rceil$ when $\varepsilon_1 > 0$ (and passing $m \to \infty$ when
   $\varepsilon_1 = 0$) yields `boundedLipschitzDist_le_uniformStabilityBound`.

## Module Layout

| File | Description |
| :--- | :--- |
| `Defs.lean` | Finite-dimensional Hilbert spaces `ℂ^d`, unit spheres, density operators, tensor powers, `bornConditionalMeasure`, `stdComplexGaussian` ($1/\sqrt{2}$ scaling), `gaMeasure`, `gapMeasure`, `IsCovariantFirstMomentFamily`, `IsHereditaryCovariantFamily` |
| `UnitaryHaar.lean` | Compact topological group instances on `Matrix.unitaryGroup ι ℂ`, right-invariant Haar probability measure `unitaryRightHaar`, complex Householder reflections, and sphere transitivity `exists_unitary_apply_eq` |
| `ComplexGaussian.lean` | Unitary invariance and `{0}`-atomlessness of `stdComplexGaussianI`, Haar–Gaussian sphere bridge `map_unitaryRightHaar_apply_eq`, fourth radial moment and radial concentration `integral_norm_proj_sub_scaled_sq_le`, characteristic functions, and partial-inner-product Gaussian marginals |
| `GapProperties.lean` | Spectral reduction `DensityMatrix.exists_unitary_conj_diag`, quadratic-Lipschitz bound `abs_homogExt_sub_le`, existence theorem `gapMeasure_isHereditaryCovariantFamily`, Powers–Størmer continuity `abs_integral_gapMeasure_sub_le`, and bounded-Lipschitz measure separation `unitSphere_measure_ext_of_lipschitz` |
| `TensorPowerFibers.lean` | Single-copy and $(m+1)$-copy product DFT frames `dftFrame` / `dftProdFrame`, genuinely restricted `IsSelfCopyDFTHereditaryCovariantFamily`, empirical count histograms `ActiveHist d m`, inhabited fibers `Fiber d m w`, commuting block unitaries `conj_blockUnitary_kron_tensorPow_diag`, `card_fiber_ge_of_nonmono`, and `sum_multinomial_var_eq` |
| `Uniqueness.lean` | Scalar-phase near-pure estimate `abs_integral_sub_pure_gapMeasure_le`, pure-state uniqueness `eq_gapMeasure_of_pure_diag`, finite-$m$ three-error DFT coupling bound `abs_integral_sub_gapMeasure_of_dft_heredity_le`, and finite-dimensional self-copy DFT characterization `isSelfCopyDFTHereditaryCovariantFamily_iff_eq_gapMeasure` |
| `QuantitativeStability.lean` | Bounded-Lipschitz metric `boundedLipschitzDist` (`boundedLipschitzDist_eq_zero_iff`), trace-norm barycenter equivalence `forall_frame_first_moment_le_iff_traceNorm_le`, `IsApproxSelfCopyDFTHereditaryCovariantFamily`, and state-uniform three-error stability bounds `boundedLipschitzDist_le_uniformCopyStabilityBound` and `boundedLipschitzDist_le_uniformStabilityBound` |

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
- R. Tumulka, *Thermal equilibrium distribution in infinite-dimensional Hilbert spaces*, Rep. Math.
  Phys. **86**, 303–313 (2020), `arXiv:2004.14226`.
- R. Tumulka, *GAP Measures and Wave Function Collapse*, `arXiv:2602.19993v2` (2026).
- A. Agote and A. J. Roncaglia, *Maximum Rényi entropy principle for the Scrooge ensemble from local
  filtering*, `arXiv:2611.36309` (2026).
- J. Nistal, *Which bath measurements determine the Scrooge ensemble?*, `aiXiv:2612.04111`
  (12 December 2026).
- *Open Quantum Problems*, Problem F20: *Uniqueness of the GAP measure without continuity*,
  `https://openquantumproblems.com/p/F20`.
