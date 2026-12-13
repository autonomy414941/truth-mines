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
3. **Higher-dimensional $O(n)$-invariant 31-moment SDP bounds over $H^2_0(\Omega)$ for $3 \le n \le 10$**
   (`HigherDimSobolev.lean`, `HigherDimNormalFormBridge.lean`, `HigherDimMomentSystem.lean`,
   `HigherDimMomentSoundness.lean`, `HigherDimBucklingCertificates.lean`,
   `HigherDimClampedPlateCertificates.lean`, `HigherDimRatioBounds.lean`): end-to-end concrete
   Sobolev $H^2_0(\Omega)$ proofs over arbitrary bounded domains $\Omega \subset \mathbb{R}^n$
   admitting a weak spectral datum `WeakEigenSystemNd` (incorporating the $O(n)$-invariant
   traceless-Hessian $6 \times 6$ Gram block `gramNT_psd` and orthogonalized radial quadratic trial
   $w_\perp = |x|^2 u - \kappa u$), sharpening both Hile–Yeh (1984) and the closed-form bounds of
   `AllDimensions.lean` in every dimension $3 \le n \le 10$:

   | $n$ | Buckling $\Lambda_2/\Lambda_1 <$ | Decimal | `AllDimensions` | Clamped plate $\Gamma_2/\Gamma_1 <$ | Decimal | `AllDimensions` |
   | --- | --- | --- | --- | --- | --- | --- |
   | $3$ | $16/9$ | $1.7778$ | $1.8729$ | $3631/1000$ | $3.6310$ | $3.9907$ |
   | $4$ | $823/500$ | $1.6460$ | $1.7145$ | $74/25$ | $2.9600$ | $3.1943$ |
   | $5$ | $777/500$ | $1.5540$ | $1.6053$ | $641/250$ | $2.5640$ | $2.7297$ |
   | $6$ | $743/500$ | $1.4860$ | $1.5253$ | $23/10$ | $2.3000$ | $2.4262$ |
   | $7$ | $179/125$ | $1.4320$ | $1.4640$ | $53/25$ | $2.1200$ | $2.2126$ |
   | $8$ | $174/125$ | $1.3920$ | $1.4156$ | $989/500$ | $1.9780$ | $2.0544$ |
   | $9$ | $1357/1000$ | $1.3570$ | $1.3764$ | $1869/1000$ | $1.8690$ | $1.9325$ |
   | $10$ | $166/125$ | $1.3280$ | $1.3439$ | $897/500$ | $1.7940$ | $1.8357$ |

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
- `Questions.lean`: `@[open_question]` frontier registration for the settled planar and higher-dimensional ($3 \le n \le 10$) bounds (`PlanarBucklingEigenvalueRatioBound`, `PlanarClampedPlateEigenvalueRatioBound`, `Dim3..Dim10` buckling and clamped plate bounds) and the open planar supremum-attainment questions of Dai, Sun, and Zhang (`PlanarBucklingSupremumAttainedQuestion`, `PlanarClampedPlateSupremumAttainedQuestion`).
- `HigherDimMomentSystem.lean`: Dimension-parametric (`n : ℕ`) pure Lean 4 (`Init`-only) formalization of the $O(n)$-invariant 31-moment system, 20 kinematic integration-by-parts identities, 4 PDE normal-form identities, 4 Gram PSD blocks ($S, V, A, N_T$), affine linear/radial Rayleigh–Ritz trial forms, and integer SDP-Farkas certificate checker `checkAllCellsNd`.
- `HigherDimMomentSoundness.lean`: Real-valued soundness theorem `checkAllCellsNd_sound` proving that any `NormalFormMomentsNd` realization is refuted across every interval cell when $\lambda_2 \ge (t_{\mathrm{num}} / t_{\mathrm{den}}) \lambda_1$.
- `HigherDimBucklingCertificates.lean`: Kernel-checked (`decide +kernel`) integer certificate covers establishing `bucklingDim3Certificates_valid` through `bucklingDim10Certificates_valid` ($\Lambda_2/\Lambda_1 < 16/9, 823/500, 777/500, 743/500, 179/125, 174/125, 1357/1000, 166/125$).
- `HigherDimClampedPlateCertificates.lean`: Kernel-checked (`decide +kernel`) integer certificate covers establishing `clampedPlateDim3Certificates_valid` through `clampedPlateDim10Certificates_valid` ($\Gamma_2/\Gamma_1 < 3631/1000, 74/25, 641/250, 23/10, 53/25, 989/500, 1869/1000, 897/500$).
- `HigherDimSobolev.lean`: Concrete $n$-dimensional calculus and functional-analytic foundation over arbitrary sets $\Omega \subseteq \mathbb{R}^n$: $C^\infty_c(\Omega)$ test space `SmoothCompactSupportNd n Ω`, concrete Sobolev space `H2ZeroNd n Ω` as the $L^2(\Omega)$ 2-jet closure, `ContDiffBump` nontriviality on nonempty open sets, norm equivalence, and positivity of $a_\Omega, b_{\mathrm{B}}, b_{\mathrm{P}}$.
- `HigherDimNormalFormBridge.lean`: Minimal weak spectral datum `WeakEigenSystemNd` over `H2ZeroNd n Ω` and the complete proof of `WeakEigenSystemNd.exists_normalFormMomentsNd` (31-moment evaluation, 20 kinematic identities, 4 Gram PSD blocks including the traceless-Hessian $6\times 6$ $O(n)$-invariant Gram block `gramNT_psd`, scale/translation gauges, and linear/radial Rayleigh–Ritz admissibility).
- `HigherDimRatioBounds.lean`: End-to-end $3 \le n \le 10$ ratio theorems (`buckling_dim{3..10}_eigenvalue_ratio_lt` / `_le` / `_second_eigenvalue_le` / `_open_domain_ratio_lt`, and `clamped_plate_dim{3..10}_eigenvalue_ratio_lt` / `_le` / `_second_eigenvalue_le` / `_open_domain_ratio_lt`).

## Verification

```bash
check-lean-claim --standalone --timeout 900 TruthMines/BucklingPlateRatio/*.lean
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```
