# Buckling and Clamped Plate Eigenvalue Ratio Bounds (`BucklingPlateRatio`)

Formal Lean 4 (`v4.35.0`) proofs of universal upper bounds on the fundamental eigenvalue ratios
$\Lambda_2(\Omega)/\Lambda_1(\Omega)$ of the fourth-order buckling problem
($\Delta^2 u = -\Lambda \Delta u$ in $H^2_0(\Omega)$) and $\Gamma_2(\Omega)/\Gamma_1(\Omega)$ of
the clamped plate problem ($\Delta^2 u = \Gamma u$ in $H^2_0(\Omega)$):

1. **Planar moment-SDP bounds over $H^2_0(\Omega)$** (`PlanarSobolev.lean`,
   `PlanarNormalFormBridge.lean`, `PlanarMomentSystem.lean`, `PlanarMomentSoundness.lean`,
   `PlanarBucklingCertificates.lean`, `PlanarClampedPlateCertificates.lean`,
   `PlanarRatioBounds.lean`, accompanying `papers/buckling-plate-eigenvalue-ratio-bounds/main.tex`):
   $$\frac{\Lambda_2(\Omega)}{\Lambda_1(\Omega)} < \frac{991}{500} = 1.982
     \qquad\text{and}\qquad
     \frac{\Gamma_2(\Omega)}{\Gamma_1(\Omega)} < \frac{2501}{500} = 5.002$$
   for every nonempty bounded open planar domain $\Omega \subset \mathbb{R}^2$ admitting a weak
   spectral datum `PlanarWeakEigenSystem` over `H2Zero Ω` (no boundary regularity, connectedness,
   eigenfunction sign, or simplicity assumptions; the classical elliptic-PDE bridge from the
   operator spectrum to this weak eigenpair interface is taken as input). These sharpen the
   planar upper bounds of Hile and Yeh (1984: $2.5$ and $< 7.103$) and narrow the universal planar
   supremum intervals opened after the perforated-ball counterexamples of Dai, Sun, and Zhang
   (`arXiv:2611.13018v2` Remark 6.1(i) and `arXiv:2611.17606v2` Section 1) to
   $1.79639 < \sup_\Omega \Lambda_2/\Lambda_1 \le 1.982$ and
   $4.33108 < \sup_\Omega \Gamma_2/\Gamma_1 \le 5.002$.
2. **All-dimension closed-form algebraic bounds for $n \ge 2$** (`AllDimensions.lean`, accompanying
   [`experiments/buckling-plate-ratio-all-dimensions`](../../experiments/buckling-plate-ratio-all-dimensions/README.md)
   and [`hexagon:2612.00376v1`](https://hexagonmath.org/2612.00376v1)):
   $$\frac{\Lambda_2}{\Lambda_1} \le 1 + \frac{4(n + 4)^2}{(n + 2)\bigl(\sqrt{n(n + 2)} + 2\sqrt{2}\bigr)^2}
     = 1 + \frac{4(n + 4)^2}{(n + 2)\bigl(n^2 + 2n + 8 + 4\sqrt{2n(n + 2)}\bigr)},$$
   $$\frac{\Gamma_2}{\Gamma_1} \le 1 + \frac{64(n + 2)}{8n^2 + 12n - 1},$$
   strictly improving Hile and Yeh (1984) in every dimension $n \ge 2$ (yielding $17/8 = 2.125$ for
   planar buckling, $< 1.873$ for $3\mathrm{D}$ buckling, and $427/107 < 3.991$ for $3\mathrm{D}$
   clamped plate, together with `plate_ratio_bound_of_disc` yielding $\approx 5.640119$ in $n = 2$
   and $\approx 3.987621$ in $n = 3$).

## Modules

- `AllDimensions.lean`: Algebraic half of the all-dimension universal ratio bounds for $n \ge 2$
  (`buckling_ratio_bound`, `bucklingExcess_eq`, `bucklingExcess_two`, `bucklingExcess_lt_hileYeh`,
  `plate_ratio_bound_of_disc`, `plateTest_rational`, `plate_ratio_bound`,
  `plateBound_lt_hileYeh`, `bucklingExcess_three_lt`, `plateBound_three`).
- `PlanarMomentSystem.lean`: Pure Lean 4 (`Init`-only) formalization of the planar symbolic
  bivariate polynomial and 2-jet moment algebra, divergence and null integration-by-parts
  identities, shifted Rayleigh–Ritz matrices, zero-division 4-level structural moment accumulator,
  and pure-integer Cholesky + diagonal-dominance interval SDP-Farkas certificate checker
  `checkAllCellsInt`.
- `PlanarBucklingCertificates.lean`: Kernel-checked (`decide +kernel`) integer certificate cover of
  $\mathbb{R}$ across all 35 cells for planar buckling at scale $\Lambda_1 = 15$, establishing
  `planarBucklingCertificates_valid : checkAllCellsInt .buckling 15 991 500 30 ... = true`.
- `PlanarClampedPlateCertificates.lean`: Kernel-checked (`decide +kernel`) integer certificate
  cover of $\mathbb{R}$ across all 16 cells for the planar clamped plate at scale $\Gamma_1 = 100$,
  establishing `planarClampedPlateCertificates_valid : checkAllCellsInt .plate 100 2501 500 34 ... = true`.
- `PlanarMomentSoundness.lean`: Complete real-valued soundness theorem `checkAllCellsInt_sound`
  proving that any `PlanarNormalFormMoments` realization is refuted across every interval cell when
  $\lambda_2 \ge (t_{\mathrm{num}} / t_{\mathrm{den}}) \lambda_1$, yielding the strict inequality
  $\lambda_2 < (t_{\mathrm{num}} / t_{\mathrm{den}}) \lambda_1$.
- `PlanarSobolev.lean`: Concrete planar calculus and functional-analytic foundation over arbitrary
  sets $\Omega \subseteq \mathbb{R} \times \mathbb{R}$: smooth test space
  `SmoothCompactSupport Ω` ($C^\infty_c(\Omega)$), Schwarz symmetry, Fubini + 1D Fundamental
  Theorem of Calculus compact-support zero-integral identities, concrete Sobolev space
  `H2Zero Ω : Submodule ℝ (JetL2 Ω)` as the $L^2(\Omega)^6$ 2-jet closure (with automatic
  `CompleteSpace` instance), `ContDiffBump` nontriviality on every nonempty open planar domain,
  Lemma 2.1 norm equivalence and strict positivity of $a_\Omega, b_{\mathrm{B}}, b_{\mathrm{P}}$
  on bounded domains, and continuous bounded multipliers `mulContLp` on $L^2(\Omega)$.
- `PlanarNormalFormBridge.lean`: Minimal weak spectral datum `PlanarWeakEigenSystem` over
  `H2Zero Ω` (assuming only a nonzero weak first eigenfunction and orthogonal second-eigenvalue
  Rayleigh–Ritz inequality on `H2Zero Ω`) and the complete proof of Sections 3–5 of `main.tex`
  (`PlanarWeakEigenSystem.exists_normalFormMoments`): smooth multiplier closure `mulSmoothH2` on
  `H2Zero Ω`, radical half-angle similarity frame construction (`exists_rotation_killing_quadrupole`),
  master `innerForm` evaluation identity `evalForm_innerForm_eq_inner`, divergence and null
  identities `h2Zero_divergence_zero` and `h2Zero_null_zero`, Gram matrix positive
  semidefiniteness, similarity gauges, and polynomial trial Rayleigh–Ritz admissibility.
- `PlanarRatioBounds.lean`: End-to-end planar ratio theorems:
  - Normal-form theorems `planar_buckling_normal_form_ratio_lt` / `_le` and
    `planar_clamped_plate_normal_form_ratio_lt` / `_le`.
  - Concrete planar domain theorems `planar_buckling_eigenvalue_ratio_lt` / `_le`,
    `planar_buckling_open_domain_ratio_lt`, `planar_clamped_plate_eigenvalue_ratio_lt` / `_le`, and
    `planar_clamped_plate_open_domain_ratio_lt` over `H2Zero Ω`.
- `Questions.lean`: `@[open_question]` frontier registration for the settled planar bounds
  (`PlanarBucklingEigenvalueRatioBound`, `PlanarClampedPlateEigenvalueRatioBound`) and the open
  planar supremum-attainment questions of Dai, Sun, and Zhang
  (`PlanarBucklingSupremumAttainedQuestion`, `PlanarClampedPlateSupremumAttainedQuestion`).

## Verification

```bash
check-lean-claim --standalone --timeout 900 TruthMines/BucklingPlateRatio/*.lean
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```
