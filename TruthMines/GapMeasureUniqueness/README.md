# One-Step Linear-Rank Three-Error Quantitative Stability of Finite-Dimensional GAP (Scrooge) Measures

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

**Scope (finite-dimensional Hilbert spaces $\mathbb{C}^d$, $d \ge 1$).** *Open Quantum Problems F20*
(`https://openquantumproblems.com/p/F20`, "What remains open") formulates both discontinuity-free
uniqueness and quantitative stability (*"a quantitative stability statement, that a family
approximately satisfying (1)–(3) is close to GAP"*) across all separable complex Hilbert spaces,
infinite-dimensional spaces and infinite-rank trace-class states included. Every definition and
theorem in this package is strictly finite-dimensional (`CHilbert d = ℂ^d`, `DensityMatrix d`,
`MeasureFamily` quantifying over finite $d \ge 1$).

## Relation to Prior Work (Especially OQP F20 and Nistal, `aiXiv:2612.04111`)

- **Exact uniqueness without continuity (prior art, not claimed as new)**:
  GLTZ (2006, Theorem 2) proved uniqueness of $\mathrm{GAP}$ under Properties (1)–(3) assuming weak
  continuity of $\rho \mapsto \mu(\rho)$; Tumulka (*Rep. Math. Phys.* **86**, 303–313, 2020; *GAP
  Measures and Wave Function Collapse*, `arXiv:2602.19993v2`, 2026) proved trace-norm-to-weak
  continuity of $\mathrm{GAP}$ itself; and Agote and Roncaglia (*Maximum Rényi entropy principle for
  the Scrooge ensemble from local filtering*, `arXiv:2611.36309`, 2026) characterized the full-rank
  finite-dimensional Scrooge rule via covariance under invertible local filters. Most recently,
  **J. Nistal (*Which bath measurements determine the Scrooge ensemble?*, `aiXiv:2612.04111`,
  12 December 2026, Theorems 1–2)** (citing also J. Gu's withdrawn OQP F20 submissions #47/#55)
  settled discontinuity-free exact uniqueness on separable Hilbert spaces by characterizing which
  fixed independent bath test collections $\mathcal{T} = \{(\tau, Y)\}$ determine $\mathrm{GAP}$
  ($G(\mathcal{T}) = \mathbb{R}_{>0}$ without continuity; e.g., all diagonal qubit baths in the
  Hadamard basis). Exact zero-error uniqueness is therefore already settled externally and appears
  here only as a `(0, 0, 0)` baseline sanity specialization.
- **Comparison on one-step linear-rank three-error quantitative stability (headline contribution)**:
  Nistal (`aiXiv:2612.04111`) proves two fundamental obstructions for one-step tests:
  1. **Proposition 14 (p. 18)**: without an a priori common continuity modulus on $\rho \mapsto \mu(\rho)$,
     *any finite list of fixed finite-dimensional independent bath spectra* fails uniform one-step
     stability even on a single qubit ($d = 2$);
  2. **Theorem 15 (p. 19)**: even allowing *all* independent baths of sublinear rank $r = o(d)$ and
     *all* bases fails dimension-uniform one-step stability, leaving open in §7 (p. 19) how large
     the tested bath ranks must be when a rule is tested at intermediate states (whereas one-shot
     tests require exponential bath rank $\exp(\Omega(d \log(1/\alpha)))$ by Theorem 7).

  In Nistal's stability estimates:
  - **§5.6 (p. 18)** gives a three-error bound $d_{\mathrm{BL}}(\mu_\rho, \mathrm{GAP}(\rho)) \le
    \varepsilon + 3\eta + \delta/2 + 3(1 + 1/\sqrt{2})\sqrt{\delta}$, **but** requires an
    uncountable family of independent baths generating $G = \mathbb{R}_{>0}$ and charges a *single*
    discrepancy $\varepsilon$ to **arbitrarily long whole products** ($m \to \infty$, unbounded bath
    dimension even at fixed $\delta, \eta, \varepsilon > 0$);
  - **§7 (pp. 19–20)** gives fixed-$d$ uniform stability from one-step two-qubit tests, **but**
    requires **exact** barycenter and covariance ($\varepsilon_1 = \varepsilon_2 = 0$) **plus** an
    **a priori common trace-norm continuity modulus**
    $d_{\mathrm{BL}}(\mu_\rho, \mu_\sigma) \le \omega(\|\rho - \sigma\|_1) \to 0$ (with non-explicit
    $\delta$-net exponent $A_\delta$).

  In contrast, our headline theorems (`boundedLipschitzDist_le_oneStepFiniteHorizonBound` and
  `boundedLipschitzDist_le_oneStepUniformStabilityBound`) assume **no continuity modulus** on
  $\rho \mapsto \mu(\rho)$, allow **simultaneous errors $(\varepsilon_1, \varepsilon_2, \varepsilon_3)$
  across all three postulates**, and test **only one-step single-copy baths $\tau = \rho$ of
  dimension $d$ and linear rank $\operatorname{rank}(\rho) \le d$** in the fixed basis `dftFrame d`
  across intermediate powers $\rho^{\otimes(k+1)} \otimes \rho \to \rho^{\otimes(k+1)}$ (evaluated
  only up to finite step horizon $m = \lfloor (d / \varepsilon_3^4)^{1/5} \rfloor$ when
  $\varepsilon_3 > 0$, requiring approximate axioms only on dimensions $d$ through $d^{m+2}$). Using
  the target state $\rho$ itself as the rank-$\le d$ bath bypasses Proposition 14's fixed-spectrum
  obstruction without continuity, operates right at the linear bath-rank scale $r \le d$ above
  Theorem 15's $r = o(d)$ obstruction (avoiding Theorem 7's exponential one-shot bath rank and
  §5.6's unbounded whole-product baths), and yields the explicit closed-form state-uniform bound
  $$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
    \varepsilon_3 + 5\varepsilon_2 + 14\,(d \varepsilon_3)^{1/5} +
    4\sqrt{\sqrt{2 d \varepsilon_1}} + 4\sqrt{\varepsilon_1}.$$
- **What self-copy fixed-DFT heredity genuinely restricts (exact covariance remark)**:
  Under *exact* unitary covariance ($\varepsilon_2 = 0$), for any single-copy orthonormal basis $B$
  of $\mathbb{C}^d$, choosing $U \in U(d)$ with $U B = \mathrm{DFT}_d$ and applying the fixed-DFT
  postulate to $U \rho U^*$ transports `dftFrame d` to $B$ on $\rho \otimes \rho$ (and transports
  `dftProdFrame d m` to homogeneous $B^{\otimes(m+1)}$ on $\rho \otimes \rho^{\otimes(m+1)}$; when
  $\varepsilon_2 > 0$, doing so incurs extra covariance error). What `IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily`
  genuinely restricts is: (i) **no independent environment state** $\rho_2 \neq \rho$ can be chosen
  independently of the base state $\rho$, and (ii) **only single-copy rank-$\le d$ baths**
  ($\rho^{\otimes(k+1)} \otimes \rho$ measured on the last $d$-dimensional factor in `dftFrame d`)
  are tested — never multi-copy baths in a single step, heterogeneous per-copy bases
  $B^{(0)} \otimes \dots \otimes B^{(m)}$, or entangled joint bath bases.

## Summary of Machine-Checked Results

All proofs are self-contained in Lean 4 (`propext`, `Classical.choice`, `Quot.sound` only; zero
`sorry`, zero `native_decide`):

1. **One-Step Linear-Rank (`dim(bath) = d`, `rank(bath) ≤ d`) Uniform Three-Error Quantitative Stability**
   (`boundedLipschitzDist_le_oneStepFiniteHorizonBound`,
   `boundedLipschitzDist_le_oneStepUniformStabilityBound`,
   `exists_uniform_delta_approxOneStepSelfCopyDFTHereditary`):
   Let $\mu$ satisfy `IsApproxOneStepSelfCopyDFTHereditaryCovariantFamily μ ε₁ ε₂ ε₃`:
   - **First-moment trace-norm tolerance $\varepsilon_1$**: in every orthonormal frame $B$ of
     $\mathbb{C}^D$,
     $$\sum_{k=1}^D \Bigl|\mathbb{E}_{\psi \sim \mu(\sigma)}\bigl[|\langle B_k, \psi\rangle|^2\bigr] - \langle B_k, \sigma B_k\rangle\Bigr| \le \varepsilon_1,$$
     proved in `forall_frame_first_moment_le_iff_traceNorm_le` to be **identically equivalent** to
     Schatten-1 / trace-norm barycenter error
     $\|\mathbb{E}_{\psi \sim \mu(\sigma)}[|\psi\rangle\langle\psi|] - \sigma\|_1 \le \varepsilon_1$;
   - **Unitary-covariance tolerance $\varepsilon_2$**:
     $d_{\mathrm{BL}}(U_* \mu(\sigma), \mu(U \sigma U^*)) \le \varepsilon_2$ for all $U \in U(D)$;
   - **One-step rank-$\le d$ self-copy DFT heredity tolerance $\varepsilon_3$**:
     $d_{\mathrm{BL}}(\mathrm{bornConditionalMeasure}(\mathrm{DFT}_d, \mu(\rho^{\otimes(k+1)} \otimes \rho)), \mu(\rho^{\otimes(k+1)})) \le \varepsilon_3$
     testing **only single-copy $d$-dimensional baths $\rho$** of rank $\operatorname{rank}(\rho) \le d$.

   At any fixed finite horizon $m \in \mathbb{N}$ (requiring the postulates only up to copy index
   $k \le m$, i.e., dimensions $\le d^{m+2}$), `boundedLipschitzDist_le_oneStepFiniteHorizonBound`
   gives for every $\rho \in \mathcal{D}(\mathbb{C}^d)$:
   $$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     (4 m + 1)\varepsilon_3 + 5\varepsilon_2 + 4\sqrt{\varepsilon_1} +
     4\sqrt{\sqrt{2 d \varepsilon_1}} + 10\sqrt{\sqrt{\frac{d}{m + 1}}}.$$
   Choosing $m = \lfloor (d / \varepsilon_3^4)^{1/5} \rfloor$ when $\varepsilon_3 > 0$ (and passing
   $m \to \infty$ when $\varepsilon_3 = 0$) yields `boundedLipschitzDist_le_oneStepUniformStabilityBound`:
   $$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     \varepsilon_3 + 5\varepsilon_2 + 14\,(d \varepsilon_3)^{1/5} +
     4\sqrt{\sqrt{2 d \varepsilon_1}} + 4\sqrt{\varepsilon_1}.$$
2. **Exact Born-Conditioning Associativity & Sharpened Multi-Copy Stability**
   (`bornConditionalMeasure_bornConditionalMeasure`,
   `boundedLipschitzDist_dftProdFrame_le_of_oneStep`,
   `boundedLipschitzDist_le_uniformStabilityBound`):
   Sequential single-copy Born measurements compose associatively into product frames (`B₂.kron B₃`)
   with linear telescoping error $(4 m + 1)\varepsilon_3$ (no $4^m$ blowup). When a single tolerance
   $\varepsilon_3$ holds on whole $(m+1)$-copy DFT tests (`IsApproxSelfCopyDFTHereditaryCovariantFamily`),
   passing $m \to \infty$ gives the sharpened bound
   $$d_{\mathrm{BL}}\bigl(\mu(\rho),\, \mathrm{GAP}(\rho)\bigr) \;\le\;
     \varepsilon_3 + 5\varepsilon_2 + 4\sqrt{\sqrt{2 d \varepsilon_1}} + 4\sqrt{\varepsilon_1}$$
   (removing the earlier $\sqrt{d}\,\varepsilon_1^{1/4}$ term via $\sum_a p_a^{m+2} \le (m+1)^{-1/2}$).
3. **Dimension-Free Powers–Størmer Continuity & Existence / Baseline Sanity Checks**
   (`boundedLipschitzDist_gapMeasure_le`, `gapMeasure_isHereditaryCovariantFamily`,
   `gapMeasure_isApproxOneStepSelfCopyDFTHereditaryCovariantFamily`,
   `eq_gapMeasure_of_isApproxOneStepSelfCopyDFTHereditaryCovariantFamily_zero`):
   $d_{\mathrm{BL}}(\mathrm{GAP}(\sigma), \mathrm{GAP}(\rho)) \le 4\|\sqrt{\sigma} - \sqrt{\rho}\|_{\mathrm{HS}}$
   for all $d \ge 1$ and $\sigma, \rho \in \mathcal{D}(\mathbb{C}^d)$, and `gapMeasure` satisfies all
   exact postulates at $(\varepsilon_1, \varepsilon_2, \varepsilon_3) = (0, 0, 0)$.

## Proof Architecture

1. **Exact Born-Conditioning Associativity & Linear One-Step Telescoping**:
   Because the 2-homogeneous extension `homogExt` cancels intermediate Born normalizations
   identically (`homogExt_bornTestFun`), sequential single-copy Born conditioning satisfies
   $\mathrm{Born}_{B_2}(\mathrm{Born}_{B_3}(\nu)) = \mathrm{Born}_{B_2 \otimes B_3}(\nu)$ up to
   `Nat.mul_assoc` with zero covariance penalty (`bornConditionalMeasure_bornConditionalMeasure`).
   Since any product frame $\mathrm{DFT}_d^{\otimes k}$ is itself a single orthonormal basis,
   `boundedLipschitzDist_bornConditionalMeasure_le_four_mul` contracts each intermediate step with a
   uniform factor $4$ (rather than $4^k$), telescoping $m + 1$ single-copy rank-$\le d$ tests to
   $(4 m + 1)\varepsilon_3$ (`boundedLipschitzDist_dftProdFrame_le_of_oneStep`).
2. **Three-Error Haar–Gaussian Coupling Engine & $U(1)$ Near-Pure Control**:
   Extending eigenspace Haar averaging and Gaussian reduction (cf. Nistal, `aiXiv:2612.04111`,
   Lemmas 3–4, pp. 4–5) to simultaneous $(\varepsilon_1, \varepsilon_2, \delta_3)$ perturbations on
   homogeneous self-copies $\rho_{\mathrm{diag}}^{\otimes(m+2)}$ (`Uniqueness.lean`:
   `abs_integral_sub_gapMeasure_of_dft_heredity_le`) and pairing with $U(1)$ scalar-phase averaging
   near pure states (`abs_integral_sub_pure_gapMeasure_le`) across the Bernoulli threshold
   $1 - \max_a p_a \le \eta := (m + 1)^{-1/2}$ (using $\sum_a p_a^{m+2} \le \eta \sum_a p_a = \eta$)
   yields `boundedLipschitzDist_le_finiteHorizonStabilityBound_of_local`, optimized at
   $m = \lfloor (d / \varepsilon_3^4)^{1/5} \rfloor$ for $\varepsilon_3 > 0$ (and $m \to \infty$ for
   $\varepsilon_3 = 0$).

## Module Layout

| File | Description |
| :--- | :--- |
| `Defs.lean` | Finite-dimensional Hilbert spaces `ℂ^d`, unit spheres, density operators, tensor powers, `bornConditionalMeasure`, `stdComplexGaussian` ($1/\sqrt{2}$ scaling), `gaMeasure`, `gapMeasure`, `IsCovariantFirstMomentFamily`, `IsHereditaryCovariantFamily` |
| `UnitaryHaar.lean` | Compact topological group instances on `Matrix.unitaryGroup ι ℂ`, right-invariant Haar probability measure `unitaryRightHaar`, complex Householder reflections, and sphere transitivity `exists_unitary_apply_eq` |
| `ComplexGaussian.lean` | Unitary invariance and `{0}`-atomlessness of `stdComplexGaussianI`, Haar–Gaussian sphere bridge `map_unitaryRightHaar_apply_eq`, fourth radial moment and radial concentration `integral_norm_proj_sub_scaled_sq_le`, characteristic functions, and partial-inner-product Gaussian marginals |
| `GapProperties.lean` | Spectral reduction `DensityMatrix.exists_unitary_conj_diag`, quadratic-Lipschitz bound `abs_homogExt_sub_le`, existence theorem `gapMeasure_isHereditaryCovariantFamily`, Powers–Størmer continuity `abs_integral_gapMeasure_sub_le`, and bounded-Lipschitz measure separation `unitSphere_measure_ext_of_lipschitz` |
| `TensorPowerFibers.lean` | Single-copy and $(m+1)$-copy product DFT frames `dftFrame` / `dftProdFrame`, `IsSelfCopyDFTHereditaryCovariantFamily`, empirical count histograms `ActiveHist d m`, inhabited fibers `Fiber d m w`, commuting block unitaries `conj_blockUnitary_kron_tensorPow_diag`, `card_fiber_ge_of_nonmono`, and `sum_multinomial_var_eq` |
| `Uniqueness.lean` | Scalar-phase near-pure estimate `abs_integral_sub_pure_gapMeasure_le`, three-error non-asymptotic Haar–Gaussian DFT coupling engine `abs_integral_sub_gapMeasure_of_dft_heredity_le`, and `(0, 0, 0)` exact baseline sanity corollaries |
| `QuantitativeStability.lean` | Bounded-Lipschitz metric `boundedLipschitzDist`, Born-conditioning associativity `bornConditionalMeasure_bornConditionalMeasure`, trace-norm barycenter equivalence `forall_frame_first_moment_le_iff_traceNorm_le`, one-step rank-$\le d$ telescoping `boundedLipschitzDist_dftProdFrame_le_of_oneStep`, and state-uniform three-error stability theorems `boundedLipschitzDist_le_oneStepFiniteHorizonBound`, `boundedLipschitzDist_le_oneStepUniformStabilityBound`, and `boundedLipschitzDist_le_uniformStabilityBound` |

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
- *Open Quantum Problems*, Problem F20: *Uniqueness of the GAP measure as a hereditary covariant
  family*, `https://openquantumproblems.com/p/F20`.
