# 3D Unit-Distance-Avoiding Upper Density Bound (`TruthMines.Results.UnitDistanceDensity3D`)

Unconditional Lean 4 (`v4.35.0`) formalization of the three-dimensional unit-distance-avoiding upper
density bound

$$m_1(\mathbb{R}^3) \le \frac{185537}{1250000} = 0.1484296 < \frac{14843}{100000} = 0.148430$$

for every Lebesgue-measurable (`NullMeasurableSet · volume`) subset $A \subseteq \mathbb{R}^3$
avoiding Euclidean distance $1$ (see `papers/unit-distance-density-2d-3d-4d/main.tex` and
`experiments/unit-distance-density/RADIAL-DERIVATIVE.md`).

All 27 Lean modules compile with `set_option autoImplicit false`, targeted `Mathlib.*` imports,
**zero `sorry`**, **zero `native_decide`**, **zero custom axioms or external analytic assumptions**,
and depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Headline Theorems (`MainBound.lean`, `Statement.lean`, and `Solution.lean`)

- `unitDistanceSupremeDensity_le_185537_div_1250000` —
  `unitDistanceSupremeDensity ≤ 185537 / 1250000` (`= 0.1484296`)
- `unitDistanceSupremeDensity_lt_14843_div_100000` / `unitDistanceSupremeDensity_le_14843_div_100000` —
  `unitDistanceSupremeDensity < 14843 / 100000` (`= 0.148430`)
- `upperCubeDensity_le_185537_div_1250000` / `upperCubeDensity_lt_14843_div_100000` /
  `upperCubeDensity_le_14843_div_100000` —
  for every `A : Set Space3` satisfying `NullMeasurableSet A volume` and `IsUnitDistanceAvoiding A`,
  `upperCubeDensity A ≤ 185537 / 1250000 < 14843 / 100000`
- `unitDistanceSupremeDensity_lt_crocker_bound` —
  strict improvement over Carson Crocker's November 2026 rational bound
  `74226299721 / 500000000000 = 0.148452599442`
- `unitDistanceDensity3DBound185537Div1250000_proved` and
  `unitDistanceAvoidingMeasurableSetBound14843Div100000_proved` (`Statement.lean` / `Solution.lean`) —
  kernel-checked proofs of the two settled claims over all
  Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding sets

## Comparison with `experiments/unit-distance-density/RADIAL-DERIVATIVE.md`

This package supersedes the Python/Arb certificate in
`experiments/unit-distance-density/RADIAL-DERIVATIVE.md` on both the numerical bound and the
verification trust base:

| Aspect | `experiments/unit-distance-density/RADIAL-DERIVATIVE.md` | `TruthMines.Results.UnitDistanceDensity3D` (Lean 4) |
| --- | --- | --- |
| Certified upper bound on $m_1(\mathbb{R}^3)$ | $14843 / 100000 = 0.148430$ | $185537 / 1250000 = 0.1484296$ (tighter by $1 / 2500000 = 4 \times 10^{-7}$) |
| Gain over Crocker ($74226299721 / 500000000000$) | $0.000022599442$ | $11499721 / 500000000000 = 0.000022999442$ |
| Boolean quadric cuts | $112$ (arities $3$ and $5$) | $96$ (arities $3$ and $5$) |
| Distinct positive radii | $806$ | $702$ (organized into $26$ prefix tiers) |
| Cosine multiplier $b$ in embedded certificate | $-259767347 / 5000000000000 \approx -5.195 \times 10^{-5}$ | $0$ (`certHeader.cosAbsNum = 0`; the analytic framework and verifier also support arbitrary $b \in \mathbb{R}$) |
| Finite frequency domain & tail cutoff | $34{,}757$ Arb intervals on $(0, 32768]$, tail $t \ge 32768$ | Near-origin Lipschitz bound on $(0, 1/4]$, $3{,}401$ degree-9 macro blocks across $16$ contiguous bands on $[1/4, 10432]$, tail $t \ge 10432$ |
| Analytic reduction | Prose argument (compact inner regularity, periodization, radial derivative) | Machine-checked in Lean 4 for all `NullMeasurableSet A volume` (`TruthMines.Core.Geometry.EuclideanPeriodization`, `RotationalAverage`, `SpectralDual`) |
| Certificate checker trust base | Python + `python-flint 0.9.0` (Arb interval arithmetic) | Pure Lean 4 kernel (`decide +kernel`, zero `native_decide`, standard 3 axioms only) |

Both bounds remain above $1/7 \approx 0.142857$, so the measurable eight-coloring threshold
$m_1(\mathbb{R}^3) < 1/7$ stays open in `Questions.lean`.

## Proof Architecture & Module Guide

### 1. Analytic & Spectral Dual Foundation (Zero External Assumptions)

- `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization` — Provide `Space3 = EuclideanSpace ℝ (Fin 3)`, `centeredCube L = [-L/2, L/2]³`,
  `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet` (over
  all `NullMeasurableSet A volume`), and `unitDistanceSupremeDensity`. Proves the
  Borel-subset-of-equal-measure reduction (`exists_measurable_subset_avoiding_eq_density`) and
  inner-regularity reduction (`upperCubeDensity_le_of_compact_volume_bound_of_measurableSet`,
  `upperCubeDensity_le_of_compact_volume_bound`,
  `unitDistanceSupremeDensity_le_of_compact_volume_bound`) from arbitrary Lebesgue-measurable
  unit-distance-avoiding sets in `ℝ³` to compact subsets `K ⊆ [-L/2, L/2]³` inside a periodized box
  of side `L + 2`. The same Core module proves `exists_thickened_unit_distance_gap` (upgrading unit-distance
  avoidance on compact `K` to avoidance of `(1 - η, 1 + η)` with `0 < η < 1 / 2`), embeds
  `(L + 2)⁻¹ • K` into `UnitAddTorus (Fin 3) = (ℝ / ℤ)³`, proves exact Haar probability volume
  `integral_indicator_scaledTorusSet` (`(volume K).toReal / (L + 2)³`), and proves periodic torus
  distance avoidance `scaledTorusSet_disjoint_shift`.
- `RotationalAverage.lean` — Proves the exact `SO(3)` rotational average
  `setIntegral_cos_inner_quatRotMap` over `quatBall = B⁴ \ {0}` (`cos ⟨ξ, quatRotMap q v⟩`
  integrates to `Real.sinc (‖ξ‖ * ‖v‖) * (volume quatBall).toReal` via Fubini and
  `TruthMines.Core.Geometry.QuaternionRotation.volume_b4_cap_eq`), together with the scale-derivative formula
  `hasDerivAt_sinc_scale` (`d/dρ sinc(ρ t) = (cos(ρ t) - sinc(ρ t)) / ρ`) and uniform difference
  quotient bound `abs_sinc_diff_quotient_le`.
- `SpectralDual.lean` — Proves the multivariate torus Parseval autocorrelation formula
  `torus_autocorrelation_hasSum`, the isotropic torus-rotation correlation identity
  `isotropic_correlation_eq_tsum`, Davies's radial-derivative Fourier constraint
  `∑' n, ‖f̂(n)‖² cos ‖ξ(n)‖ = 0`, Boolean quadric cut spectral nonnegativity
  `validRealCut_spectral_nonneg`, and the unconditional master dual theorems
  `upperCubeDensity_le_of_dualProfile` and `unitDistanceSupremeDensity_le_of_dualProfile`.

### 2. Fixed-Point Taylor Verifier & Soundness Bridge

- `TrigTaylorChecker.lean` — Pure-`Nat`/`Bool` fixed-point verifier (`decide +kernel`-friendly,
  zero `Int`/`Rat` terms in kernel reduction):
  - `checkGlobalData` verifies 96 Boolean quadric cuts across `{0, 1}^m`, exact rational squared
    radii and multiplier aggregation over `10^14` via a depth-10 radix trie, fixed-point radius
    weights (`B_HI = 2^48`, `B_W = 2^36`, `B_LO = 2^31`), origin positivity `H(0) ≥ 1`, near-origin
    Lipschitz bound on `(0, 1/4]`, and asymptotic tail positivity on `[10432, ∞)`.
  - `checkBlockChain` / `checkMacroBlock` verifies nonnegativity on `[1/4, 10432]` via quadrant
    reduction modulo `π / 2` (`PI_HALF_HI = 442139859501777`), Horner trigonometric evaluation,
    degree-9 macro-block Taylor polynomials, and dyadic Ruffini-Horner subdivision.
- `GlobalCertSoundness.lean` — Proves `checkGlobalData_master`, constructing certified
  `ValidRealCut` witnesses, exact radial sine/cosine decompositions of `(B_W : ℝ) * t * H(t)`, and
  analytic positivity at `t = 0`, `t ∈ (0, 1/4]`, and `t ≥ 10432`.
- `TrigHornerSoundness.lean` — Specializes the shared 20-digit `π / 2` enclosure, quadrant-reduced
  `2^31`-scale Horner trigonometric soundness (`evalSinCosNat_sound`, `≤ 5` ulp), and generic
  Lagrange Taylor remainder bounds from `TruthMines.Core.Verification.TrigHornerSoundness` to the
  degree-9 3D macro-block bounds `abs_sin_taylor10_sub_le` and `abs_tCos_taylor10_sub_le`.
- `TrigTaylorSoundness.lean` — Proves `taylorShiftPoly10_eval`, `polyLowerBoundUnit_le`,
  `checkSubdivCells_sound`, `buildBlockPolyAndErr_sound`, `checkMacroBlock_sound`,
  `checkBlockChain_sound`, and `dualProfile_valid_of_global_and_chain`.

### 3. Kernel-Checked Certificate & Result Interface

- `CertificateData.lean` — Compact rational dual certificate (`B = 185537 / 1250000`, `b = 0`,
  `96` Boolean quadric cuts of arities `3` and `5`, `702` positive radii, `26` prefix tiers) and
  `certGlobalData_valid` (`by decide +kernel`).
- `CertificateOriginToLowResonance.lean` through `CertificateHighAsymptoticBand.lean` (16 modules) —
  Contiguous macro-block chains (`3,401` macro blocks total) verified by `decide +kernel` across
  `[16/64, 667648/64] = [1/4, 10432]`.
- `MainBound.lean` — Chains all 16 frequency bands (`certBlockChain_valid`) and proves the headline
  measurable-set and supreme density bounds.
- `Statement.lean` / `Solution.lean` — Settled claim specifications and kernel-checked proofs.
- `Questions.lean` — Open follow-up problems (`m₁(ℝ³) < 1 / 7` for `χ_m(ℝ³) ≥ 8`, and `m₁(ℝ³) ≤ 1 / 10` toward Croft's 1967 tortoise lower bound `≈ 0.07257`).

## Context & Attribution

Prior upper bounds on $m_1(\mathbb{R}^3)$ include de Oliveira Filho–Vallentin (2010, $0.165609$),
DeCorte–de Oliveira Filho–Vallentin (2022, $0.1532996$), Galán (2026, $0.15158538$), Wong (2026,
$0.149564$), our earlier sinc-only rational certificate (`experiments/unit-distance-density/README.md`,
$93/625 = 0.148800$), Crocker (`doi:10.5281/zenodo.23887544`, November 2, 2026,
$74226299721 / 500000000000 = 0.148452599442$), and our Python/Arb radial-derivative certificate
(`experiments/unit-distance-density/RADIAL-DERIVATIVE.md`, $14843 / 100000 = 0.148430$).

The three-dimensional Boolean cut templates in this certificate adapt geometric configurations from
Carson Crocker's November 2, 2026 release (`doi:10.5281/zenodo.23887544`, licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The analytic framework in
`SpectralDual.lean` and the fixed-point verifier in `TrigTaylorChecker.lean` also formalize and
support the radial-derivative Fourier constraint of James Davies (`arXiv:2610.12301`, Theorem 8.1),
although the compact 96-cut certificate in `CertificateData.lean` already attains
$185537 / 1250000$ with $b = 0$.
