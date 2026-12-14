# Dujella's Open Problem 2.8: Quadratic-Field Prescribed Torsion Rank (`ℤ/13ℤ`, `ℤ/15ℤ`, `ℤ/18ℤ`) — Archived Research & Height Obstruction Report

## Problem Statement and World-Record Baseline

Andrej Dujella's **Open Problem 2.8** (*Open Problems on Elliptic Curves and Diophantine Tuples*, Section 2, p. 7; live record table *High rank elliptic curves with prescribed torsion over quadratic fields*) asks:

> *Is there an elliptic curve over a quadratic field with torsion group `ℤ/13ℤ`, `ℤ/15ℤ`, or `ℤ/18ℤ` and rank `≥ 3`?*

All three groups share the world-record Mordell–Weil rank bound **`B(T) = 2`**:

- `ℤ/13ℤ`: rank `≥ 2` over `ℚ(√193)` (Rabath, 2013; Bosman–Bruin–Dujella–Najman, *IMRN* 2014);
- `ℤ/15ℤ`: rank `≥ 2` over `ℚ(√190)` (Voznyy, 2021);
- `ℤ/18ℤ`: rank `≥ 2` over `ℚ(√9049)` (Bosman–Bruin–Dujella–Najman, 2014; Voznyy, 2021).

## Quantitative Obstruction Diagnosis Across All Three Torsion Groups

Combining Tate-certified `2`- and `3`-isogeny Selmer computations, full `[2]`-Selmer descent over quartic extensions, Birch–Swinnerton-Dyer regulator/period prefactors on minimal integral models, and split/inert baby-step giant-step Mestre–Nagao sums through `X = 1,000,000` establishes why direct low-parameter specialization + lattice torsor search hits a steep canonical-height barrier across all three modular curves:

1. **`Y₁(18)` (`ℤ/18ℤ`, false CM forces even rank `≥ 4`)**:
   - The order-`3` automorphism `σ₃(u) = -1 / (u + 1)` cycles `(-∞, -1) → (0, ∞) → (-1, 0)`, so every `ℚ`-orbit on `X₁(18) / ⟨ι⟩` has a unique positive-`u` representative.
   - Across all `16,285` rational orbits in `[-550, 550] × [1, 550]` with `d_sqf ≤ 2 × 10¹²`, every candidate with moderate fourth-root BSD height prefactor (`bsd^(1/4) ≤ 1000`, including `u ∈ {1/5, 1/12, 3/17, 13/8, 17/10, 11/12, 35/3, 13/24, 20/9, 12/25, 6/35, 27/17, 24/31, 29/26, 41/8, 35/37, 15/86}`) drops to true analytic rank `≤ 2` — either eliminated by full `[2]`-Selmer over `L = K(√(A² - 4B))` (`Ш[φ̂₂] ≠ 0`) or plateauing at `X = 10⁶` via `Ш(E₂/K)[4] ≅ (ℤ/4ℤ)²` (e.g., `u = 1/5` at `d = 26,521` has `rk_full2 = 4`, recovers one generator pair at `ĥ_K = 6.3312`, and plateaus at `MN1M = 31.19`, slope `-0.44` from `2 × 10⁵` to `10⁶`).
   - The smallest verified genuine rank-`4` curve (`u = 2/147`, `d = 10,374,460,887,337`, `h_K = 2`, `MN50k = 37.01 → MN200k = 44.97 → MN1M = 55.99`, `rk_est1M = 4.235`) has `bsd^(1/4) = 7341.70` on its integral `2`-isogenous model `E₂`, corresponding to generator canonical height `ĥ_K(P) ≈ 1.8 × 10⁴` (`4`-covering height `≫ 10⁹⁰⁰`).
2. **`Y₁(13)` (`ℤ/13ℤ`, false CM forces even rank `≥ 4`, real quadratic only)**:
   - Because the hyperelliptic involution on `X₁(13)` is the diamond operator `⟨5⟩` (`5² ≡ -1 (mod 13)`), `D(u) = (u³ + u² + 1)² + 4 u (u + 1) > 0` on all of `ℝ`, `j(E) ∈ ℚ`, and `Res_{K/ℚ}(E)` carries `ℤ[i]`-endomorphisms forcing even rank `≥ 4` without any rational `2`- or `3`-isogeny. Across all `2,271` positive-`u` orbits in `[1, 600]²` with `d_sqf ≤ 10¹¹`, every candidate with `MN200k ≥ 32` has `bsd^(1/4) ≥ 92.47` (`ĥ_K(P) ≈ 230`, Weierstrass coordinate height `~ 10⁵⁰`).
3. **`Y₁(15)` (`ℤ/15ℤ`, genus `1`, allows odd analytic rank `3`)**:
   - Exhaustive `3`-isogeny Selmer and BSD screening across all three Bosman–Bruin–Dujella–Najman rational pencils on `X₁(15)` identifies genuine odd-parity (`w = -1`) analytic-rank-`3` curves (minimum BSD regulator estimate `D-2667` over `ℚ(√(-2667))`, `h_K = 8`, `exact_phi3 = 3`, `bsd^(1/3) = 47.60`; semistable class-number-coprime `im358kHessianCurve` over `ℚ(√(-358739))`; real-quadratic `D-43367` and `D-600951`). However, even on `D-2667` after exact `p`-adic valuation tightening across all `13` projective `φ₃`-cubics, the `1 : 25.83` `𝒪_K` aspect skew and `|Δ|^(1/3)` covolume factor place the three independent generators beyond `6`-dimensional OpenMP cubic sieve reach (`R = 85,000..300,000`).
   - Overcoming this height barrier requires constructing a high-rank parametric subfamily (base-change / Mestre–Elkies polynomial section over `ℚ(t)`) rather than direct lattice search on individual specializations.

## Archived Pure-Kernel Lean 4 Formalization (Preserved on `fork/dujella-z15-quadratic-rank`)

- `QuadraticFieldAndHessianThreeDescent.lean`:
  - `QuadField d := QuadraticAlgebra ℚ (d : ℚ) 0` and `neg_three_not_sq_im358k`.
  - Hessian `3`-torsion curve `hessianThreeCurve α β : y² + α x y + β y = x³`, discriminant `β³ (α³ - 27 β)`, and exact `3`-torsion classification `isThreeTorsion_hessian_iff`.
  - Complete `φ̂₃`-Kummer group homomorphism `hessianKummerHom : (hessianThreeCurve α β).toAffine.Point →+ Additive (CubeClass F)` proved across all chord, tangent, and `3`-torsion boundary cases.
  - Homogeneous `φ̂₃`-cubic torsor lifting `hessianCubicTorsorLift` and height-free Mordell–Weil `ℤ`-linear independence criterion `linearIndependent_int_of_three_torsion_kummer`.
- `ModularCurveY15AndTargetModels.lean`:
  - Vélu `3`-isogenous curve `veluThreeIsogenousCurve α β`, universal `φ₃` norm-form identity `veluThreeIsogenous_normForm_identity`, and single-cubic lifting theorem `veluThreeIsogenous_normForm_lift`.
  - Tate `5`-torsion normal form `tateFiveCurve γ` and Fisher `5`-isogeny Kummer syzygy `tateFiveCurve_factor_syzygy`.
  - Certified model `im358kHessianCurve` over `ℚ(√(-358739))` with verified exact order-`15` point `addOrderOf_im358kP15`.
- `Questions.lean`:
  - Formal problem statements `dujellaOpenProblem2_8_Z13`, `dujellaOpenProblem2_8_Z15`, `dujellaOpenProblem2_8_Z18`, and `dujellaOpenProblem2_8`.
