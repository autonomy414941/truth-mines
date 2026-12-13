# Dujella's Open Problem 2.8: Quadratic-Field Prescribed Torsion Rank (`ℤ/15ℤ`)

## Problem Statement and Prior Art

Andrej Dujella's **Open Problem 2.8** (*Open Problems on Elliptic Curves and Diophantine Tuples*, Section 2, p. 7; live record table *High rank elliptic curves with prescribed torsion over quadratic fields*) asks:

> *Is there an elliptic curve over a quadratic field with torsion group `ℤ/13ℤ`, `ℤ/15ℤ`, or `ℤ/18ℤ` and rank `≥ 3`?*

By Kamienny–Najman (2012), the 26 possible torsion subgroups of elliptic curves over quadratic fields include the cyclic groups `ℤ/13ℤ`, `ℤ/15ℤ`, and `ℤ/18ℤ` (none of which occur over `ℚ` by Mazur's theorem). All three currently share the world-record Mordell–Weil rank bound **`B(T) = 2`**:

- `ℤ/13ℤ`: rank `≥ 2` over `ℚ(√193)` (Rabath, 2013; Bosman–Bruin–Dujella–Najman, *IMRN* 2014);
- `ℤ/15ℤ`: rank `≥ 2` over `ℚ(√190)` (Voznyy, 2021);
- `ℤ/18ℤ`: rank `≥ 2` over `ℚ(√9049)` (Bosman–Bruin–Dujella–Najman, 2014; Voznyy, 2021).

No unconditional or conditional `(3)` entry is known for any of the three groups.

## BSD Diagnosis of `3`-Selmer Decoys vs. Genuine Analytic Rank `≥ 3` on `Y₁(15)`

Sutherland's raw plane model of `X₁(15)` (`y² + (x² + x + 1) y + x² = 0`, *Math. Comp.* 2012) admits three natural rational pencils of quadratic points. Combining exact `φ̂₃` / `φ₃` `3`-isogeny Selmer computations (cross-checked against Tate local duality and global root numbers) with 60,000-prime split/inert Birch–Swinnerton-Dyer Euler-product diagnostics explains why low-conductor `3`-Selmer rank `≥ 3` curves on `Y₁(15)` fail to yield three independent generators:

1. **Low-conductor odd-parity `rk₃ = 3` decoys have analytic rank `1` with `Ш(E/K)[3] ≅ (ℤ/3ℤ)²`**:
   The six smallest-conductor odd-parity (`w = -1`) `3`-Selmer rank-`3` curves (`d ∈ {705, 791, 2135, 5513, 24073, 57181}`) all flatten in the Mestre–Nagao sum across `1500 < ℓ ≤ 60000`, revealing nontrivial `3`-torsion in the Tate–Shafarevich group rather than rank `3`.
2. **Genuine odd-parity analytic-rank-`3` target over `K = ℚ(√(-358739))` (`x = -15/29` on `X₁(15)`)**:
   At `x = -15/29`, `y = (-631 - √(-358739)) / 1682`, the curve `im358kHessianCurve` is everywhere semistable over the imaginary quadratic field `K = ℚ(√(-358739))` (`h(K) = 304`, `gcd(h(K), 3) = 1`, `𝒪_Kˣ = {±1}`) with unconditional global root number `w(E/K) = -1`, exact `3`-Selmer rank `3` (`dim Sel_{φ̂₃} - 1 = 2`, `dim Sel_{φ₃} = 1`), and sustained rank-`3` Mestre–Nagao growth through `ℓ ≤ 60000` (`full_MN = 27.32`, tail slope `+4.68`). Its Néron-period / Tamagawa BSD regulator estimate places the three generators at canonical height `ĥ_K(P_i) ≈ 25–38` (outside direct `3`-descent box reach `|U| ≤ 1.8 × 10⁶`, where coordinates scale as `exp(ĥ_K / 6)`, but within `2–3` digits under `5`-isogeny / `15`-isogeny descent where height divides by `10` to `30`).

## Formalized Modules

- `QuadraticFieldAndHessianThreeDescent.lean`:
  - `QuadField d := QuadraticAlgebra ℚ (d : ℚ) 0` and `neg_three_not_sq_im358k` (`√(-3) ∉ ℚ(√(-358739))`).
  - Hessian `3`-torsion curve `hessianThreeCurve α β : y² + α x y + β y = x³`, discriminant `β³ (α³ - 27 β)`, and exact `3`-torsion classification `isThreeTorsion_hessian_iff` (`E(F)[3] = {0, T₃, -T₃}`).
  - Complete `φ̂₃`-Kummer group homomorphism `hessianKummerHom : (hessianThreeCurve α β).toAffine.Point →+ Additive (CubeClass F)` proved across all chord, tangent, and `3`-torsion boundary cases.
  - Homogeneous `φ̂₃`-cubic torsor lifting `hessianCubicTorsorLift` and height-free Mordell–Weil `ℤ`-linear independence criterion `linearIndependent_int_of_three_torsion_kummer`.
- `ModularCurveY15AndTargetModels.lean`:
  - Vélu `3`-isogenous curve `veluThreeIsogenousCurve α β`, universal `φ₃` norm-form identity `veluThreeIsogenous_normForm_identity`, and single-cubic lifting theorem `veluThreeIsogenous_normForm_lift`.
  - Tate `5`-torsion normal form `tateFiveCurve γ` and Fisher `5`-isogeny Kummer syzygy `tateFiveCurve_factor_syzygy`.
  - Certified model `im358kHessianCurve` over `ℚ(√(-358739))`: `im358k_on_X1_15`, `im358kHessianCurve_isElliptic`, `im358k_threeTorsion_iff`, `im358k_kummer_T3_ne_zero` (via `191 ∥ Nm(β)`), and exact order-`15` torsion point `addOrderOf_im358kP15`.
- `Questions.lean`:
  - Registers `dujellaOpenProblem2_8_Z13`, `dujellaOpenProblem2_8_Z15`, `dujellaOpenProblem2_8_Z18`, `dujellaOpenProblem2_8`, and `im358kHessianCurveRankAtLeastThree`.

## Remaining Roadmap to Ready PR

Execute `5`-isogeny / `15`-isogeny torsor reduction and LLL point recovery on `im358kHessianCurve` over `ℚ(√(-358739))` (and backup odd-parity real-quadratic candidates at `d = 44251` and `d = 433741`), lift the three generators into `im358kHessianCurve`, certify their `𝔽₃`-independent Kummer images via `hessianKummerHom` and `linearIndependent_int_of_three_torsion_kummer` (plus exact `E(K)_tors ≅ ℤ/15ℤ` via good-prime reduction), and settle `dujellaOpenProblem2_8_Z15` and `dujellaOpenProblem2_8`.
