/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.BlackHoleUniqueness.Statement

/-!
# Pointwise Kerr–Schild Model-Fidelity Calibration for `TruthMines.Results.BlackHoleUniqueness`

Machine-verifies (zero proof placeholders) the algebraic, causal, horizon, ergoregion,
temporal-coordinate, and spin-parity properties of the unified pole-free 4D Cartesian Kerr–Schild
target family in `Statement.lean` across the entire physical black-hole parameter triangle
`0 < M_mass`, `|a_spin| ≤ M_mass` (complemented by full manifold `LorentzianMetric` vacuum
realization and a complete `SmoothStationaryVacuumBlackHole4` + `IsStationaryKerrExteriorIsometry4`
Schwarzschild inhabitant in `Inhabitant.lean`):

1. **Unified Parameter Coverage & Exclusion of Unphysical Regimes**:
   * Schwarzschild (`a_spin = 0`): `kerrHorizonRadius M 0 = 2 M`, `kerrSchildRadius 0 x = ‖spatialProj4 x‖`,
     and `kerrExteriorDomain4 M 0 = outerEndCylinder4 (2 M)`.
   * Subextremal Kerr (`|a_spin| < M_mass`): `M_mass < kerrHorizonRadius M_mass a_spin ≤ 2 M_mass`.
   * Extremal Kerr (`|a_spin| = M_mass`): `kerrHorizonRadius M_mass a_spin = M_mass`.
   * Non-emptiness of `kerrExteriorDomain4 M_mass a_spin` right on the rotation axis `x₁ = x₂ = 0`
     for every `0 < M_mass`, `|a_spin| ≤ M_mass`, and explicit exclusion of `M_mass ≤ 0` (Minkowski /
     negative-mass) and `|a_spin| > M_mass` (super-extremal naked-singularity) targets from
     `IsStationaryKerrExteriorIsometry4`.
2. **Oblate-Spheroidal Identity & Exact Minkowski Nullness of `kerrSchildNullCovec4`**:
   * `(x₁² + x₂²) / (r² + a²) + x₃² / r² = 1` and `l₁² + l₂² + l₃² = 1` (`η⁻¹(l, l) = 0`) everywhere
     on `{kerrSchildRadius a x > 0}`.
3. **Lorentzian Signature `(-, +, +, +)`, Global Future Observer, Ergoregion, and Event Horizon**:
   * `g_KS(V_fut, V_fut) = -(H + 3) / (H + 1)² < 0` and `g_KS(V_fut, e_0) = -2 / (1 + H) < 0`
     everywhere on `{r_KS > 0}` (even inside the ergoregion).
   * `{t_KS = const}` spatial slice coercivity `g_KS(u, u) ≥ ‖spatialProj4 u‖²` (`u 0 = 0`), certifying
     exact Lorentzian index `(1, 3)` (`(-, +, +, +)`).
   * Equatorial ergoregion witness (`g_KS(e_0, e_0) > 0` for `a ≠ 0`, `r_+ < r_KS < 2 M`, `x₃ = 0`) vs
     outer asymptotic timelikeness (`g_KS(e_0, e_0) < 0` for `r_KS > 2 M`).
   * Exact future-nullness of the horizon Killing generator `K_KS = e_0 + Ω_+ ∂_φ`
     (`Ω_+ = a / (r_+² + a²)`) on `{r_KS = r_+}` across all `0 < M_mass`, `|a_spin| ≤ M_mass`
     (including extremal Kerr `|a_spin| = M_mass` and both poles `x₁ = x₂ = 0`).
4. **Spin-Parity Global Isometry `Kerr(M_mass, -a_spin) ≅ Kerr(M_mass, a_spin)`**:
   * Spatial reflection `(t, x₁, x₂, x₃) ↦ (t, x₁, -x₂, x₃)` preserves `kerrExteriorDomain4`,
     `kerrSchildBilin4`, `kerrFutureObserver4`, and `Φ_T`-equivariance while flipping `a_spin ↦ -a_spin`,
     canonically normalizing `|a_spin| ≤ M_mass` to `0 ≤ a_spin ≤ M_mass`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TruthMines.Results.BlackHoleUniqueness

/-! ## 1. Coordinate Helpers and Parameter Regime Coverage -/

theorem basisVec4_apply (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then (1 : ℝ) else 0 := by
  fin_cases μ <;> fin_cases ν <;> rfl

theorem spatialProj4_apply (x : Vec4) (i : Fin 3) :
    spatialProj4 x i = x i.succ := rfl

theorem spatialProj4_norm_sq (x : Vec4) :
    ‖spatialProj4 x‖ ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, spatialProj4_apply, Real.norm_eq_abs, sq_abs]

theorem spacetimePoint4_zero (t : ℝ) (u : Vec3) :
    spacetimePoint4 t u 0 = t := rfl

theorem spacetimePoint4_succ (t : ℝ) (u : Vec3) (i : Fin 3) :
    spacetimePoint4 t u i.succ = u i := rfl

/-- Non-negativity of `kerrSchildRadiusSq a_spin x` on all of `ℝ⁴`. -/
theorem kerrSchildRadiusSq_nonneg (a_spin : ℝ) (x : Vec4) :
    0 ≤ kerrSchildRadiusSq a_spin x := by
  unfold kerrSchildRadiusSq
  set R_sq : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2
  have hle : (a_spin ^ 2 - R_sq) ^ 2 ≤ (R_sq - a_spin ^ 2) ^ 2 + 4 * a_spin ^ 2 * (x 3) ^ 2 := by
    have h4 : 0 ≤ 4 * a_spin ^ 2 * (x 3) ^ 2 := by positivity
    linarith [show (a_spin ^ 2 - R_sq) ^ 2 = (R_sq - a_spin ^ 2) ^ 2 by ring]
  have hsqrt : a_spin ^ 2 - R_sq ≤
      Real.sqrt ((R_sq - a_spin ^ 2) ^ 2 + 4 * a_spin ^ 2 * (x 3) ^ 2) := by
    calc a_spin ^ 2 - R_sq ≤ |a_spin ^ 2 - R_sq| := le_abs_self _
      _ = Real.sqrt ((a_spin ^ 2 - R_sq) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((R_sq - a_spin ^ 2) ^ 2 + 4 * a_spin ^ 2 * (x 3) ^ 2) :=
        Real.sqrt_le_sqrt hle
  linarith

theorem sq_kerrSchildRadius (a_spin : ℝ) (x : Vec4) :
    kerrSchildRadius a_spin x ^ 2 = kerrSchildRadiusSq a_spin x :=
  Real.sq_sqrt (kerrSchildRadiusSq_nonneg a_spin x)

/-- Schwarzschild specialization (`a_spin = 0`): `r_+(M, 0) = 2 M` for `M ≥ 0`. -/
theorem kerrHorizonRadius_zero_spin {M_mass : ℝ} (hM : 0 ≤ M_mass) :
    kerrHorizonRadius M_mass 0 = 2 * M_mass := by
  unfold kerrHorizonRadius
  simp [Real.sqrt_sq hM]
  ring

/-- Schwarzschild specialization (`a_spin = 0`): `r_KS(0, x) = ‖spatialProj4 x‖`. -/
theorem kerrSchildRadius_zero_spin (x : Vec4) :
    kerrSchildRadius 0 x = ‖spatialProj4 x‖ := by
  unfold kerrSchildRadius kerrSchildRadiusSq
  have hR_nonneg : 0 ≤ (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by positivity
  have hsq :
      (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - 0 ^ 2) +
        Real.sqrt (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - 0 ^ 2) ^ 2 +
          4 * 0 ^ 2 * (x 3) ^ 2)) / 2 =
      ‖spatialProj4 x‖ ^ 2 := by
    simp [Real.sqrt_sq hR_nonneg, spatialProj4_norm_sq]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Schwarzschild specialization (`a_spin = 0`): the Kerr exterior coincides with the Euclidean
outer cylinder `{‖spatialProj4 x‖ > 2 M}`. -/
theorem kerrExteriorDomain4_zero_spin {M_mass : ℝ} (hM : 0 ≤ M_mass) :
    kerrExteriorDomain4 M_mass 0 = outerEndCylinder4 (2 * M_mass) := by
  ext x
  simp [kerrExteriorDomain4, outerEndCylinder4,
    kerrHorizonRadius_zero_spin hM, kerrSchildRadius_zero_spin]

/-- Extremal Kerr specialization (`|a_spin| = M_mass ≥ 0`): `r_+(M, a) = M`. -/
theorem kerrHorizonRadius_extremal {M_mass a_spin : ℝ}
    (_hM : 0 ≤ M_mass) (hext : |a_spin| = M_mass) :
    kerrHorizonRadius M_mass a_spin = M_mass := by
  unfold kerrHorizonRadius
  have ha2 : a_spin ^ 2 = M_mass ^ 2 := by
    rw [← sq_abs a_spin, hext]
  simp [ha2]

/-- Subextremal Kerr bounds (`0 < M_mass`, `|a_spin| < M_mass`): `M < r_+(M, a) ≤ 2 M`. -/
theorem kerrHorizonRadius_subextremal_bounds {M_mass a_spin : ℝ}
    (hM : 0 < M_mass) (hsub : |a_spin| < M_mass) :
    M_mass < kerrHorizonRadius M_mass a_spin ∧
      kerrHorizonRadius M_mass a_spin ≤ 2 * M_mass := by
  unfold kerrHorizonRadius
  have ha2 : a_spin ^ 2 < M_mass ^ 2 := by
    rw [← sq_abs a_spin, ← sq_abs M_mass, abs_of_pos hM]
    exact sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hM])
  have hpos : 0 < Real.sqrt (M_mass ^ 2 - a_spin ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ha2)
  have hle : Real.sqrt (M_mass ^ 2 - a_spin ^ 2) ≤ M_mass := by
    calc Real.sqrt (M_mass ^ 2 - a_spin ^ 2)
        ≤ Real.sqrt (M_mass ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a_spin])
      _ = M_mass := Real.sqrt_sq hM.le
  exact ⟨by linarith, by linarith⟩

/-- Uniform lower bound `M_mass ≤ r_+(M_mass, a_spin)` across all parameters, hence
`M_mass < r_KS(a_spin, x)` and `0 < r_KS(a_spin, x)` on `kerrExteriorDomain4 M_mass a_spin`
whenever `0 < M_mass`. -/
theorem kerrSchildRadius_gt_mass_of_mem_exterior {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hx : x ∈ kerrExteriorDomain4 M_mass a_spin) :
    M_mass < kerrSchildRadius a_spin x ∧ 0 < kerrSchildRadius a_spin x := by
  have hge : M_mass ≤ kerrHorizonRadius M_mass a_spin := by
    unfold kerrHorizonRadius
    linarith [Real.sqrt_nonneg (M_mass ^ 2 - a_spin ^ 2)]
  have hlt : M_mass < kerrSchildRadius a_spin x := lt_of_le_of_lt hge hx
  exact ⟨hlt, lt_trans hM hlt⟩

/-- Explicit on-axis witness `(t, 0, 0, 3 M)` proving `kerrExteriorDomain4 M_mass a_spin` is
non-empty (and pole-free on the symmetry axis `x₁ = x₂ = 0`) for every `0 < M_mass` and
`|a_spin| ≤ M_mass`. -/
theorem kerrExteriorDomain4_nonempty {M_mass a_spin : ℝ}
    (hM : 0 < M_mass) (ha : |a_spin| ≤ M_mass) :
    (kerrExteriorDomain4 M_mass a_spin).Nonempty := by
  let u : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 3 * M_mass]
  let x : Vec4 := spacetimePoint4 0 u
  refine ⟨x, ?_⟩
  change kerrHorizonRadius M_mass a_spin < kerrSchildRadius a_spin x
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = 0 := rfl
  have hx3 : x 3 = 3 * M_mass := rfl
  have hrad_sq : kerrSchildRadiusSq a_spin x = (3 * M_mass) ^ 2 := by
    unfold kerrSchildRadiusSq
    dsimp only
    rw [hx1, hx2, hx3]
    have hsum :
        ((0 ^ 2 + 0 ^ 2 + (3 * M_mass) ^ 2 - a_spin ^ 2) ^ 2 +
          4 * a_spin ^ 2 * (3 * M_mass) ^ 2) =
        ((3 * M_mass) ^ 2 + a_spin ^ 2) ^ 2 := by ring
    rw [hsum, Real.sqrt_sq (by positivity)]
    ring
  have hrad : kerrSchildRadius a_spin x = 3 * M_mass := by
    unfold kerrSchildRadius
    rw [hrad_sq, Real.sqrt_sq (by positivity)]
  have hhor : kerrHorizonRadius M_mass a_spin ≤ 2 * M_mass := by
    unfold kerrHorizonRadius
    have hle : Real.sqrt (M_mass ^ 2 - a_spin ^ 2) ≤ M_mass := by
      calc Real.sqrt (M_mass ^ 2 - a_spin ^ 2)
          ≤ Real.sqrt (M_mass ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a_spin])
        _ = M_mass := Real.sqrt_sq hM.le
    linarith
  have h_spin_used : |a_spin| ≤ M_mass := ha
  linarith [h_spin_used]

/-- Non-positive mass (`M_mass ≤ 0`, including Minkowski `M_mass = 0`) is strictly excluded from
`IsStationaryKerrExteriorIsometry4`. -/
theorem isEmpty_isStationaryKerrExteriorIsometry4_of_mass_nonpos
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : TruthMines.Core.Geometry.Lorentzian.LorentzianMetric 𝓘(ℝ, Vec4) M}
    {T_orient : TruthMines.Core.Geometry.Lorentzian.TimeOrientation g}
    {Φ_T : ℝ → M → M} {D : Set M} {M_mass a_spin : ℝ}
    (hM : M_mass ≤ 0) :
    IsEmpty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T D M_mass a_spin) :=
  ⟨fun h => not_lt_of_ge hM h.mass_pos⟩

/-- Super-extremal naked-singularity parameters (`M_mass < |a_spin|`) are strictly excluded from
`IsStationaryKerrExteriorIsometry4`. -/
theorem isEmpty_isStationaryKerrExteriorIsometry4_of_superextremal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : TruthMines.Core.Geometry.Lorentzian.LorentzianMetric 𝓘(ℝ, Vec4) M}
    {T_orient : TruthMines.Core.Geometry.Lorentzian.TimeOrientation g}
    {Φ_T : ℝ → M → M} {D : Set M} {M_mass a_spin : ℝ}
    (hsup : M_mass < |a_spin|) :
    IsEmpty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T D M_mass a_spin) :=
  ⟨fun h => not_le_of_gt hsup h.spin_le_mass⟩
/-! ## 2. Oblate-Spheroidal Identity and Minkowski Nullness of `kerrSchildNullCovec4` -/

/-- Fundamental polynomial identity satisfied by `r = kerrSchildRadius a_spin x`:
`r⁴ - r² ((x₁² + x₂² + x₃²) - a²) = a² x₃²`. -/
theorem kerrSchildRadius_quartic_eq (a_spin : ℝ) (x : Vec4) :
    let r : ℝ := kerrSchildRadius a_spin x
    r ^ 4 - r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a_spin ^ 2) =
      a_spin ^ 2 * (x 3) ^ 2 := by
  intro r
  have hr2 : r ^ 2 = kerrSchildRadiusSq a_spin x := sq_kerrSchildRadius a_spin x
  unfold kerrSchildRadiusSq at hr2
  set R_sq : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2
  set D : ℝ := Real.sqrt ((R_sq - a_spin ^ 2) ^ 2 + 4 * a_spin ^ 2 * (x 3) ^ 2)
  have hD_sq : D ^ 2 = (R_sq - a_spin ^ 2) ^ 2 + 4 * a_spin ^ 2 * (x 3) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2r : 2 * r ^ 2 - (R_sq - a_spin ^ 2) = D := by linarith
  have hsq : (2 * r ^ 2 - (R_sq - a_spin ^ 2)) ^ 2 = D ^ 2 := by rw [h2r]
  rw [hD_sq] at hsq
  linarith [show (2 * r ^ 2 - (R_sq - a_spin ^ 2)) ^ 2 - (R_sq - a_spin ^ 2) ^ 2 =
    4 * (r ^ 4 - r ^ 2 * (R_sq - a_spin ^ 2)) by ring]

/-- Exact oblate-spheroid coordinate identity on `{r_KS(a, x) > 0}`:
`((x 1)² + (x 2)²) / (r² + a²) + (x 3)² / r² = 1`. -/
theorem kerrSchildRadius_oblate_spheroid_eq {a_spin : ℝ} {x : Vec4}
    (hr : 0 < kerrSchildRadius a_spin x) :
    let r : ℝ := kerrSchildRadius a_spin x
    ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a_spin ^ 2) + (x 3) ^ 2 / r ^ 2 = 1 := by
  intro r
  have hq := kerrSchildRadius_quartic_eq a_spin x
  change r ^ 4 - r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a_spin ^ 2) =
    a_spin ^ 2 * (x 3) ^ 2 at hq
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hra_pos : 0 < r ^ 2 + a_spin ^ 2 := by positivity
  rw [div_add_div _ _ hra_pos.ne' hr2_pos.ne', div_eq_iff (mul_pos hra_pos hr2_pos).ne']
  linarith [hq, show (((x 1) ^ 2 + (x 2) ^ 2) * r ^ 2 + (r ^ 2 + a_spin ^ 2) * (x 3) ^ 2) -
    1 * ((r ^ 2 + a_spin ^ 2) * r ^ 2) =
    -(r ^ 4 - r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a_spin ^ 2) -
      a_spin ^ 2 * (x 3) ^ 2) by ring]

/-- Unit spatial Euclidean norm of the Kerr–Schild covector `(l₁, l₂, l₃)` everywhere on
`{r_KS(a, x) > 0}`, directly implying Minkowski nullness `-l₀² + l₁² + l₂² + l₃² = 0`. -/
theorem kerrSchildNullCovec4_spatial_sq_sum {a_spin : ℝ} {x : Vec4}
    (hr : 0 < kerrSchildRadius a_spin x) :
    kerrSchildNullCovec4 a_spin x 1 ^ 2 +
      kerrSchildNullCovec4 a_spin x 2 ^ 2 +
      kerrSchildNullCovec4 a_spin x 3 ^ 2 = 1 := by
  set r : ℝ := kerrSchildRadius a_spin x
  have hra_pos : 0 < r ^ 2 + a_spin ^ 2 := by positivity
  have hl0 : kerrSchildNullCovec4 a_spin x 1 ^ 2 + kerrSchildNullCovec4 a_spin x 2 ^ 2 =
      ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a_spin ^ 2) := by
    change ((r * x 1 + a_spin * x 2) / (r ^ 2 + a_spin ^ 2)) ^ 2 +
      ((r * x 2 - a_spin * x 1) / (r ^ 2 + a_spin ^ 2)) ^ 2 =
      ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a_spin ^ 2)
    rw [div_pow, div_pow, ← add_div]
    have hbf : (r * x 1 + a_spin * x 2) ^ 2 + (r * x 2 - a_spin * x 1) ^ 2 =
        ((x 1) ^ 2 + (x 2) ^ 2) * (r ^ 2 + a_spin ^ 2) := by ring
    rw [hbf, sq (r ^ 2 + a_spin ^ 2), mul_div_mul_right _ _ hra_pos.ne']
  have hl3 : kerrSchildNullCovec4 a_spin x 3 ^ 2 = (x 3) ^ 2 / r ^ 2 := by
    change (x 3 / r) ^ 2 = (x 3) ^ 2 / r ^ 2
    exact div_pow (x 3) r 2
  rw [hl0, hl3]
  exact kerrSchildRadius_oblate_spheroid_eq hr

/-- Exact Minkowski nullness `∑ μ ν, η_{μν} l_μ l_ν = 0` of `kerrSchildNullCovec4` on
`{r_KS(a, x) > 0}`. -/
theorem kerrSchildNullCovec4_minkowski_null {a_spin : ℝ} {x : Vec4}
    (hr : 0 < kerrSchildRadius a_spin x) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      minkowskiMat4 μ ν * kerrSchildNullCovec4 a_spin x μ *
        kerrSchildNullCovec4 a_spin x ν = 0 := by
  have hspatial := kerrSchildNullCovec4_spatial_sq_sum hr
  have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
  simp [Fin.sum_univ_four, minkowskiMat4, hl0]
  linarith [hspatial,
    sq (kerrSchildNullCovec4 a_spin x 1),
    sq (kerrSchildNullCovec4 a_spin x 2),
    sq (kerrSchildNullCovec4 a_spin x 3)]

/-! ## 3. Lorentzian Signature `(-, +, +, +)`, Future Observer, Ergoregion & Event Horizon -/

/-- Decomposition of `kerrSchildBilin4 M a x u v` into `η(u, v) + H (l · u) (l · v)`. -/
theorem kerrSchildBilin4_eq (M_mass a_spin : ℝ) (x u v : Vec4) :
    kerrSchildBilin4 M_mass a_spin x u v =
      (-(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) +
      kerrSchildProfileH M_mass a_spin x *
        (∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ) *
        (∑ ν : Fin 4, kerrSchildNullCovec4 a_spin x ν * v ν) := by
  unfold kerrSchildBilin4 kerrSchildMetricMat4
  simp [Fin.sum_univ_four, minkowskiMat4]
  ring

theorem kerrSchildBilin4_symm (M_mass a_spin : ℝ) (x u v : Vec4) :
    kerrSchildBilin4 M_mass a_spin x u v = kerrSchildBilin4 M_mass a_spin x v u := by
  rw [kerrSchildBilin4_eq, kerrSchildBilin4_eq]
  ring

/-- Strict positivity of `kerrSchildProfileH M a x` across `{r_KS(a, x) > 0}` for `M > 0`. -/
theorem kerrSchildProfileH_pos {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x) :
    0 < kerrSchildProfileH M_mass a_spin x := by
  unfold kerrSchildProfileH
  exact div_pos (by positivity) (by positivity)

/-- Exact closed-form timelike norm of `kerrFutureObserver4`:
`g_KS(V_fut, V_fut) = -(H + 3) / (H + 1)² < 0` at every point of `{r_KS(a, x) > 0}` with `M > 0`. -/
theorem kerrFutureObserver4_norm_eq {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x) :
    let H : ℝ := kerrSchildProfileH M_mass a_spin x
    kerrSchildBilin4 M_mass a_spin x
      (kerrFutureObserver4 M_mass a_spin x)
      (kerrFutureObserver4 M_mass a_spin x) =
    -(H + 3) / (1 + H) ^ 2 := by
  intro H
  have hH_pos : 0 < H := kerrSchildProfileH_pos hM hr
  have h1H : 1 + H ≠ 0 := by linarith
  have hspatial := kerrSchildNullCovec4_spatial_sq_sum hr
  rw [kerrSchildBilin4_eq]
  have hV0 : kerrFutureObserver4 M_mass a_spin x 0 = 1 + 1 / (1 + H) := rfl
  have hV1 : kerrFutureObserver4 M_mass a_spin x 1 = -kerrSchildNullCovec4 a_spin x 1 := rfl
  have hV2 : kerrFutureObserver4 M_mass a_spin x 2 = -kerrSchildNullCovec4 a_spin x 2 := rfl
  have hV3 : kerrFutureObserver4 M_mass a_spin x 3 = -kerrSchildNullCovec4 a_spin x 3 := rfl
  have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
  simp only [Fin.sum_univ_four, hV0, hV1, hV2, hV3, hl0]
  have hlV : 1 * (1 + 1 / (1 + H)) +
      (kerrSchildNullCovec4 a_spin x 1 * -kerrSchildNullCovec4 a_spin x 1 +
        kerrSchildNullCovec4 a_spin x 2 * -kerrSchildNullCovec4 a_spin x 2 +
        kerrSchildNullCovec4 a_spin x 3 * -kerrSchildNullCovec4 a_spin x 3) =
      1 / (1 + H) := by
    linarith [hspatial,
      sq (kerrSchildNullCovec4 a_spin x 1),
      sq (kerrSchildNullCovec4 a_spin x 2),
      sq (kerrSchildNullCovec4 a_spin x 3)]
  have hsp2 : -kerrSchildNullCovec4 a_spin x 1 * -kerrSchildNullCovec4 a_spin x 1 +
      -kerrSchildNullCovec4 a_spin x 2 * -kerrSchildNullCovec4 a_spin x 2 +
      -kerrSchildNullCovec4 a_spin x 3 * -kerrSchildNullCovec4 a_spin x 3 = 1 := by
    linarith [hspatial,
      sq (kerrSchildNullCovec4 a_spin x 1),
      sq (kerrSchildNullCovec4 a_spin x 2),
      sq (kerrSchildNullCovec4 a_spin x 3)]
  change (-((1 + 1 / (1 + H)) * (1 + 1 / (1 + H))) +
      -kerrSchildNullCovec4 a_spin x 1 * -kerrSchildNullCovec4 a_spin x 1 +
      -kerrSchildNullCovec4 a_spin x 2 * -kerrSchildNullCovec4 a_spin x 2 +
      -kerrSchildNullCovec4 a_spin x 3 * -kerrSchildNullCovec4 a_spin x 3) +
    H *
      (1 * (1 + 1 / (1 + H)) +
        kerrSchildNullCovec4 a_spin x 1 * -kerrSchildNullCovec4 a_spin x 1 +
        kerrSchildNullCovec4 a_spin x 2 * -kerrSchildNullCovec4 a_spin x 2 +
        kerrSchildNullCovec4 a_spin x 3 * -kerrSchildNullCovec4 a_spin x 3) *
      (1 * (1 + 1 / (1 + H)) +
        kerrSchildNullCovec4 a_spin x 1 * -kerrSchildNullCovec4 a_spin x 1 +
        kerrSchildNullCovec4 a_spin x 2 * -kerrSchildNullCovec4 a_spin x 2 +
        kerrSchildNullCovec4 a_spin x 3 * -kerrSchildNullCovec4 a_spin x 3) =
    -(H + 3) / (1 + H) ^ 2
  have hlV' : 1 * (1 + 1 / (1 + H)) +
      kerrSchildNullCovec4 a_spin x 1 * -kerrSchildNullCovec4 a_spin x 1 +
      kerrSchildNullCovec4 a_spin x 2 * -kerrSchildNullCovec4 a_spin x 2 +
      kerrSchildNullCovec4 a_spin x 3 * -kerrSchildNullCovec4 a_spin x 3 =
      1 / (1 + H) := by linarith [hlV]
  rw [hlV']
  field_simp [h1H]
  nlinarith [hspatial]

theorem kerrFutureObserver4_timelike {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x) :
    kerrSchildBilin4 M_mass a_spin x
      (kerrFutureObserver4 M_mass a_spin x)
      (kerrFutureObserver4 M_mass a_spin x) < 0 := by
  rw [kerrFutureObserver4_norm_eq hM hr]
  have hH_pos : 0 < kerrSchildProfileH M_mass a_spin x := kerrSchildProfileH_pos hM hr
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Pairing `g_KS(V_fut, e_0) = -2 / (1 + H) < 0` with the stationary Killing generator `e_0`
everywhere on `{r_KS(a, x) > 0}` (including inside the ergoregion). -/
theorem kerrFutureObserver4_pair_time_basis {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x) :
    kerrSchildBilin4 M_mass a_spin x
      (kerrFutureObserver4 M_mass a_spin x) (basisVec4 0) =
    -2 / (1 + kerrSchildProfileH M_mass a_spin x) := by
  set H : ℝ := kerrSchildProfileH M_mass a_spin x
  have hH_pos : 0 < H := kerrSchildProfileH_pos hM hr
  have h1H : 1 + H ≠ 0 := by linarith
  have hspatial := kerrSchildNullCovec4_spatial_sq_sum hr
  rw [kerrSchildBilin4_eq]
  have hV0 : kerrFutureObserver4 M_mass a_spin x 0 = 1 + 1 / (1 + H) := rfl
  have hV1 : kerrFutureObserver4 M_mass a_spin x 1 = -kerrSchildNullCovec4 a_spin x 1 := rfl
  have hV2 : kerrFutureObserver4 M_mass a_spin x 2 = -kerrSchildNullCovec4 a_spin x 2 := rfl
  have hV3 : kerrFutureObserver4 M_mass a_spin x 3 = -kerrSchildNullCovec4 a_spin x 3 := rfl
  have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
  have hlV' : ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ *
      (kerrFutureObserver4 M_mass a_spin x) μ = 1 / (1 + H) := by
    simp only [Fin.sum_univ_four, hV0, hV1, hV2, hV3, hl0]
    linarith [hspatial,
      sq (kerrSchildNullCovec4 a_spin x 1),
      sq (kerrSchildNullCovec4 a_spin x 2),
      sq (kerrSchildNullCovec4 a_spin x 3)]
  have hleb : ∑ ν : Fin 4, kerrSchildNullCovec4 a_spin x ν * (basisVec4 0) ν = 1 := by
    simp [basisVec4_apply, hl0]
  rw [hlV', hleb]
  simp only [basisVec4_apply, hV0, Fin.isValue, ↓reduceIte, one_ne_zero,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero]
  change -(1 + 1 / (1 + H)) + H * (1 / (1 + H)) = -2 / (1 + H)
  field_simp [h1H]
  ring

/-- Coercivity of `g_KS` on the 3D spatial hyperplane `{u 0 = 0}`:
`g_KS(u, u) ≥ ‖spatialProj4 u‖²` whenever `0 < M_mass` and `0 < r_KS(a, x)`. Combined with
`kerrFutureObserver4_timelike`, this certifies exact `(1, 3)` Lorentzian signature `(-, +, +, +)`
at every point of `{r_KS > 0}`. -/
theorem kerrSchildBilin4_spatial_coercive {M_mass a_spin : ℝ} {x u : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x) (hu0 : u 0 = 0) :
    ‖spatialProj4 u‖ ^ 2 ≤ kerrSchildBilin4 M_mass a_spin x u u := by
  have hH : 0 ≤ kerrSchildProfileH M_mass a_spin x := (kerrSchildProfileH_pos hM hr).le
  rw [kerrSchildBilin4_eq, spatialProj4_norm_sq, hu0]
  have hsq : 0 ≤ kerrSchildProfileH M_mass a_spin x *
      (∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ) *
      (∑ ν : Fin 4, kerrSchildNullCovec4 a_spin x ν * u ν) := by
    have : (∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ) *
        (∑ ν : Fin 4, kerrSchildNullCovec4 a_spin x ν * u ν) =
        (∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ) ^ 2 := (sq _).symm
    nlinarith [sq_nonneg (∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ)]
  linarith [sq (u 1), sq (u 2), sq (u 3)]

/-- Global Kerr–Schild temporal-coordinate property: at every point of `{r_KS > 0}`, every
future-directed causal vector `u` (`g_KS(u, u) ≤ 0` and `g_KS(V_fut, u) < 0`) satisfies `0 < u 0`
(making `x ↦ x 0` a global smooth temporal function across the entire Kerr–Schild manifold,
including the ergoregion and the event horizon). -/
theorem kerrSchildBilin4_dx0_pos_of_futureCausal {M_mass a_spin : ℝ} {x u : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x)
    (hcausal : kerrSchildBilin4 M_mass a_spin x u u ≤ 0)
    (hfut : kerrSchildBilin4 M_mass a_spin x (kerrFutureObserver4 M_mass a_spin x) u < 0) :
    0 < u 0 := by
  set H : ℝ := kerrSchildProfileH M_mass a_spin x
  have hH : 0 < H := kerrSchildProfileH_pos hM hr
  have h1H : 0 < 1 + H := by linarith
  have hspatial := kerrSchildNullCovec4_spatial_sq_sum hr
  set l1 : ℝ := kerrSchildNullCovec4 a_spin x 1
  set l2 : ℝ := kerrSchildNullCovec4 a_spin x 2
  set l3 : ℝ := kerrSchildNullCovec4 a_spin x 3
  set s : ℝ := l1 * u 1 + l2 * u 2 + l3 * u 3
  have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
  have hlu : ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ = u 0 + s := by
    simp only [Fin.sum_univ_four, hl0, one_mul, l1, l2, l3, s]
    ring
  have hcausal' : -(u 0) ^ 2 + ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) + H * (u 0 + s) ^ 2 ≤ 0 := by
    have hq := hcausal
    rw [kerrSchildBilin4_eq, hlu] at hq
    linarith [hq, sq (u 0), sq (u 1), sq (u 2), sq (u 3), sq (u 0 + s)]
  have hcs : s ^ 2 ≤ (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
    have hlag : (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) - s ^ 2 =
        (l1 * u 2 - l2 * u 1) ^ 2 + (l2 * u 3 - l3 * u 2) ^ 2 + (l3 * u 1 - l1 * u 3) ^ 2 := by
      dsimp only [s]; ring
    have hnn : 0 ≤ (l1 * u 2 - l2 * u 1) ^ 2 + (l2 * u 3 - l3 * u 2) ^ 2 +
        (l3 * u 1 - l1 * u 3) ^ 2 := by positivity
    have hlsum : l1 ^ 2 + l2 ^ 2 + l3 ^ 2 = 1 := hspatial
    nlinarith
  have hs_le_u0 : s ^ 2 ≤ (u 0) ^ 2 := by
    nlinarith [sq_nonneg (u 0 + s), hH]
  have hV0 : kerrFutureObserver4 M_mass a_spin x 0 = 1 + 1 / (1 + H) := rfl
  have hV1 : kerrFutureObserver4 M_mass a_spin x 1 = -l1 := rfl
  have hV2 : kerrFutureObserver4 M_mass a_spin x 2 = -l2 := rfl
  have hV3 : kerrFutureObserver4 M_mass a_spin x 3 = -l3 := rfl
  have hlV : ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ *
      (kerrFutureObserver4 M_mass a_spin x) μ = 1 / (1 + H) := by
    simp only [Fin.sum_univ_four, hV0, hV1, hV2, hV3, hl0]
    linarith [hspatial, sq l1, sq l2, sq l3]
  have hfut' : -(2 * u 0 + s) / (1 + H) < 0 := by
    have hf := hfut
    rw [kerrSchildBilin4_eq, hlV, hlu] at hf
    change -((1 + 1 / (1 + H)) * u 0) + -l1 * u 1 + -l2 * u 2 + -l3 * u 3 +
        H * (1 / (1 + H)) * (u 0 + s) < 0 at hf
    have h1H_ne : 1 + H ≠ 0 := ne_of_gt h1H
    have hid : -((1 + 1 / (1 + H)) * u 0) + -l1 * u 1 + -l2 * u 2 + -l3 * u 3 +
        H * (1 / (1 + H)) * (u 0 + s) = -(2 * u 0 + s) / (1 + H) := by
      dsimp only [s]
      field_simp [h1H_ne]
      ring
    linarith
  by_contra! hu0_le
  have hs_le : s ≤ -u 0 :=
    (abs_le_of_sq_le_sq' (show s ^ 2 ≤ (-u 0) ^ 2 by linarith) (by linarith)).2
  have hnum_nonneg : 0 ≤ -(2 * u 0 + s) := by linarith
  have hquot_nonneg : 0 ≤ -(2 * u 0 + s) / (1 + H) := div_nonneg hnum_nonneg h1H.le
  linarith

/-- Exact stationary norm `g_KS(e_0, e_0) = -1 + H(M, a, x)`, witnessing both strict timelikeness
outside `{r_KS > 2 M}` (`H < 1`) and the equatorial ergoregion (`H = 2 M / r_KS > 1` for
`0 < r_KS < 2 M`, `x₃ = 0`, which intersects `kerrExteriorDomain4 M a` whenever `a ≠ 0`). -/
theorem kerrSchildBilin4_time_basis_norm (M_mass a_spin : ℝ) (x : Vec4) :
    kerrSchildBilin4 M_mass a_spin x (basisVec4 0) (basisVec4 0) =
      -1 + kerrSchildProfileH M_mass a_spin x := by
  rw [kerrSchildBilin4_eq]
  have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
  have hleb : ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * (basisVec4 0) μ = 1 := by
    simp [basisVec4_apply, hl0]
  rw [hleb]
  simp [basisVec4_apply]

/-- Outer timelikeness of `e_0`: whenever `0 < M_mass` and `2 * M_mass < r_KS(a, x)`,
`g_KS(e_0, e_0) < 0`. -/
theorem kerrSchildBilin4_time_basis_timelike_of_gt_two_mass {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hr : 2 * M_mass < kerrSchildRadius a_spin x) :
    kerrSchildBilin4 M_mass a_spin x (basisVec4 0) (basisVec4 0) < 0 := by
  rw [kerrSchildBilin4_time_basis_norm]
  unfold kerrSchildProfileH
  set r : ℝ := kerrSchildRadius a_spin x
  have hr_pos : 0 < r := by linarith
  have hden : 0 < r ^ 4 + a_spin ^ 2 * (x 3) ^ 2 := by positivity
  have hlt : 2 * M_mass * r ^ 3 < r ^ 4 + a_spin ^ 2 * (x 3) ^ 2 := by
    have h1 : 2 * M_mass * r ^ 3 < r * r ^ 3 :=
      mul_lt_mul_of_pos_right hr (pow_pos hr_pos 3)
    have h2 : 0 ≤ a_spin ^ 2 * (x 3) ^ 2 := by positivity
    linarith [show r * r ^ 3 = r ^ 4 by ring]
  have hH_lt : 2 * M_mass * r ^ 3 / (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2) < 1 :=
    (div_lt_one hden).mpr hlt
  linarith

/-- Axial rotation vector field `∂_φ = (0, -x₂, x₁, 0)` on `ℝ⁴`. -/
def kerrAxialVec4 (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, -(x 2), x 1, 0]

/-- Outer event-horizon angular velocity `Ω_+(M, a) = a / (r_+² + a²)` (`= a / (2 M r_+)`). -/
def kerrHorizonAngularVelocity (M_mass a_spin : ℝ) : ℝ :=
  let r_plus : ℝ := kerrHorizonRadius M_mass a_spin
  a_spin / (r_plus ^ 2 + a_spin ^ 2)

/-- Horizon-generating Killing vector `K_KS(M, a, x) = e_0 + Ω_+(M, a) ∂_φ(x)`. -/
def kerrHorizonGenerator4 (M_mass a_spin : ℝ) (x : Vec4) : Vec4 :=
  basisVec4 0 + kerrHorizonAngularVelocity M_mass a_spin • kerrAxialVec4 x

/-- Key Kerr horizon polynomial identity `r_+(M, a)² + a² = 2 M r_+(M, a)` for `0 ≤ M`, `|a| ≤ M`. -/
theorem kerrHorizonRadius_sq_add_spin_sq {M_mass a_spin : ℝ}
    (hM : 0 ≤ M_mass) (ha : |a_spin| ≤ M_mass) :
    kerrHorizonRadius M_mass a_spin ^ 2 + a_spin ^ 2 =
      2 * M_mass * kerrHorizonRadius M_mass a_spin := by
  unfold kerrHorizonRadius
  have ha2 : a_spin ^ 2 ≤ M_mass ^ 2 := by
    rw [← sq_abs a_spin, ← sq_abs M_mass, abs_of_nonneg hM]
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hM])
  have hsq : Real.sqrt (M_mass ^ 2 - a_spin ^ 2) ^ 2 = M_mass ^ 2 - a_spin ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ha2)
  linarith [show (M_mass + Real.sqrt (M_mass ^ 2 - a_spin ^ 2)) ^ 2 + a_spin ^ 2 =
    M_mass ^ 2 + 2 * M_mass * Real.sqrt (M_mass ^ 2 - a_spin ^ 2) +
      Real.sqrt (M_mass ^ 2 - a_spin ^ 2) ^ 2 + a_spin ^ 2 by ring]

/-- Exact future-nullness of `K_KS = e_0 + Ω_+ ∂_φ` at every point of the event horizon
`{kerrSchildRadius a x = kerrHorizonRadius M a}` across all `0 < M_mass`, `|a_spin| ≤ M_mass`
(uniformly covering Schwarzschild `a = 0`, subextremal Kerr `0 < |a| < M`, extremal Kerr
`|a| = M`, and both rotation-axis poles `x₁ = x₂ = 0`). -/
theorem kerrHorizonGenerator4_future_null_on_horizon {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (ha : |a_spin| ≤ M_mass)
    (hhor : kerrSchildRadius a_spin x = kerrHorizonRadius M_mass a_spin) :
    kerrSchildBilin4 M_mass a_spin x
      (kerrHorizonGenerator4 M_mass a_spin x)
      (kerrHorizonGenerator4 M_mass a_spin x) = 0 ∧
    kerrSchildBilin4 M_mass a_spin x
      (kerrFutureObserver4 M_mass a_spin x)
      (kerrHorizonGenerator4 M_mass a_spin x) < 0 := by
  set r : ℝ := kerrSchildRadius a_spin x
  have hr_pos : 0 < r := by
    rw [hhor]
    unfold kerrHorizonRadius
    linarith [Real.sqrt_nonneg (M_mass ^ 2 - a_spin ^ 2)]
  have h2Mr : r ^ 2 + a_spin ^ 2 = 2 * M_mass * r := by
    rw [hhor]
    exact kerrHorizonRadius_sq_add_spin_sq hM.le ha
  have hobl := kerrSchildRadius_oblate_spheroid_eq (a_spin := a_spin) (x := x) hr_pos
  change ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a_spin ^ 2) + (x 3) ^ 2 / r ^ 2 = 1 at hobl
  set ρ_sq : ℝ := (x 1) ^ 2 + (x 2) ^ 2
  set A : ℝ := r ^ 2 + a_spin ^ 2
  have hA_pos : 0 < A := by positivity
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hx3_eq : A * (x 3) ^ 2 = r ^ 2 * (A - ρ_sq) := by
    have h1 := (div_add_div ρ_sq ((x 3) ^ 2) hA_pos.ne' hr2_pos.ne').symm.trans hobl
    have h2 := (div_eq_iff (mul_pos hA_pos hr2_pos).ne').mp h1
    linarith
  have hSigma_pos : 0 < r ^ 4 + a_spin ^ 2 * (x 3) ^ 2 := by positivity
  have hA_Sigma : A * (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2) = r ^ 2 * (A ^ 2 - a_spin ^ 2 * ρ_sq) := by
    calc A * (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2)
        = A * r ^ 4 + a_spin ^ 2 * (A * (x 3) ^ 2) := by ring
      _ = A * r ^ 4 + a_spin ^ 2 * (r ^ 2 * (A - ρ_sq)) := by rw [hx3_eq]
      _ = r ^ 2 * (A * r ^ 2 + a_spin ^ 2 * (A - ρ_sq)) := by ring
      _ = r ^ 2 * (A * (r ^ 2 + a_spin ^ 2) - a_spin ^ 2 * ρ_sq) := by ring
      _ = r ^ 2 * (A ^ 2 - a_spin ^ 2 * ρ_sq) := by
          have hAA : A * (r ^ 2 + a_spin ^ 2) = A ^ 2 := (sq A).symm
          rw [hAA]
  have hnum_pos : 0 < A ^ 2 - a_spin ^ 2 * ρ_sq := by
    nlinarith [mul_pos hA_pos hSigma_pos, hA_Sigma]
  set Ω : ℝ := kerrHorizonAngularVelocity M_mass a_spin
  have hΩ_eq : Ω = a_spin / A := by
    unfold Ω kerrHorizonAngularVelocity
    rw [← hhor]
  have hK0 : kerrHorizonGenerator4 M_mass a_spin x 0 = 1 := by
    simp [kerrHorizonGenerator4, basisVec4_apply, kerrAxialVec4]
  have hK1 : kerrHorizonGenerator4 M_mass a_spin x 1 = -Ω * x 2 := by
    unfold Ω
    simp [kerrHorizonGenerator4, basisVec4_apply, kerrAxialVec4, neg_mul]
  have hK2 : kerrHorizonGenerator4 M_mass a_spin x 2 = Ω * x 1 := by
    unfold Ω
    simp [kerrHorizonGenerator4, basisVec4_apply, kerrAxialVec4]
  have hK3 : kerrHorizonGenerator4 M_mass a_spin x 3 = 0 := by
    simp [kerrHorizonGenerator4, basisVec4_apply, kerrAxialVec4]
  have hlK : ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ *
      kerrHorizonGenerator4 M_mass a_spin x μ = (A ^ 2 - a_spin ^ 2 * ρ_sq) / A ^ 2 := by
    have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
    have hl1 : kerrSchildNullCovec4 a_spin x 1 = (r * x 1 + a_spin * x 2) / A := rfl
    have hl2 : kerrSchildNullCovec4 a_spin x 2 = (r * x 2 - a_spin * x 1) / A := rfl
    simp only [Fin.sum_univ_four, hl0, hl1, hl2, hK0, hK1, hK2, hK3, hΩ_eq]
    field_simp [hA_pos.ne']
    ring
  have hH_eq : kerrSchildProfileH M_mass a_spin x = A ^ 2 / (A ^ 2 - a_spin ^ 2 * ρ_sq) := by
    unfold kerrSchildProfileH
    change 2 * M_mass * r ^ 3 / (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2) =
      A ^ 2 / (A ^ 2 - a_spin ^ 2 * ρ_sq)
    rw [div_eq_div_iff hSigma_pos.ne' hnum_pos.ne']
    have h2Mr3 : 2 * M_mass * r ^ 3 = A * r ^ 2 := by
      calc 2 * M_mass * r ^ 3 = (2 * M_mass * r) * r ^ 2 := by ring
        _ = A * r ^ 2 := by rw [← h2Mr]
    rw [h2Mr3]
    calc A * r ^ 2 * (A ^ 2 - a_spin ^ 2 * ρ_sq)
        = A * (r ^ 2 * (A ^ 2 - a_spin ^ 2 * ρ_sq)) := by ring
      _ = A * (A * (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2)) := by rw [← hA_Sigma]
      _ = A ^ 2 * (r ^ 4 + a_spin ^ 2 * (x 3) ^ 2) := by ring
  constructor
  · rw [kerrSchildBilin4_eq, hlK, hH_eq, hK0, hK1, hK2, hK3, hΩ_eq]
    field_simp [hA_pos.ne', hnum_pos.ne']
    ring
  · set H : ℝ := kerrSchildProfileH M_mass a_spin x
    have hH_pos : 0 < H := kerrSchildProfileH_pos hM hr_pos
    have h1H : 1 + H ≠ 0 := by linarith
    have hspatial := kerrSchildNullCovec4_spatial_sq_sum (a_spin := a_spin) (x := x) hr_pos
    rw [kerrSchildBilin4_eq, hlK]
    have hV0 : kerrFutureObserver4 M_mass a_spin x 0 = 1 + 1 / (1 + H) := rfl
    have hV1 : kerrFutureObserver4 M_mass a_spin x 1 = -kerrSchildNullCovec4 a_spin x 1 := rfl
    have hV2 : kerrFutureObserver4 M_mass a_spin x 2 = -kerrSchildNullCovec4 a_spin x 2 := rfl
    have hV3 : kerrFutureObserver4 M_mass a_spin x 3 = -kerrSchildNullCovec4 a_spin x 3 := rfl
    have hl0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
    have hlV : ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ *
        kerrFutureObserver4 M_mass a_spin x μ = 1 / (1 + H) := by
      simp only [Fin.sum_univ_four, hl0, hV0, hV1, hV2, hV3]
      linarith [hspatial,
        sq (kerrSchildNullCovec4 a_spin x 1),
        sq (kerrSchildNullCovec4 a_spin x 2),
        sq (kerrSchildNullCovec4 a_spin x 3)]
    rw [hlV]
    have h_eta_VK :
        -(kerrFutureObserver4 M_mass a_spin x 0 * kerrHorizonGenerator4 M_mass a_spin x 0) +
          kerrFutureObserver4 M_mass a_spin x 1 * kerrHorizonGenerator4 M_mass a_spin x 1 +
          kerrFutureObserver4 M_mass a_spin x 2 * kerrHorizonGenerator4 M_mass a_spin x 2 +
          kerrFutureObserver4 M_mass a_spin x 3 * kerrHorizonGenerator4 M_mass a_spin x 3 =
        -(1 / (1 + H)) - (A ^ 2 - a_spin ^ 2 * ρ_sq) / A ^ 2 := by
      have hsum := hlK
      simp only [Fin.sum_univ_four, hl0, hK0, hK3] at hsum
      rw [hV0, hV1, hV2, hV3, hK0, hK3]
      linarith
    rw [h_eta_VK]
    have hH_val : H = A ^ 2 / (A ^ 2 - a_spin ^ 2 * ρ_sq) := hH_eq
    have hprod : H * (1 / (1 + H)) * ((A ^ 2 - a_spin ^ 2 * ρ_sq) / A ^ 2) = 1 / (1 + H) := by
      rw [hH_val]
      field_simp [hA_pos.ne', hnum_pos.ne', h1H]
    rw [hprod]
    have hquot_pos : 0 < (A ^ 2 - a_spin ^ 2 * ρ_sq) / A ^ 2 :=
      div_pos hnum_pos (sq_pos_of_pos hA_pos)
    linarith

/-! ## 4. Stationary Translation Invariance & Spin-Parity Isometry `Kerr(M, -a) ≅ Kerr(M, a)` -/

/-- Exact invariance of `kerrSchildRadius`, `kerrExteriorDomain4`, `kerrSchildMetricMat4`,
`kerrSchildBilin4`, and `kerrFutureObserver4` under stationary time translations
`x ↦ x + s • basisVec4 0`. -/
theorem kerrSchildRadius_add_time (a_spin s : ℝ) (x : Vec4) :
    kerrSchildRadius a_spin (x + s • basisVec4 0) = kerrSchildRadius a_spin x := by
  unfold kerrSchildRadius kerrSchildRadiusSq
  simp [basisVec4_apply]

theorem mem_kerrExteriorDomain4_add_time (M_mass a_spin s : ℝ) (x : Vec4) :
    x + s • basisVec4 0 ∈ kerrExteriorDomain4 M_mass a_spin ↔
      x ∈ kerrExteriorDomain4 M_mass a_spin := by
  simp [kerrExteriorDomain4, kerrSchildRadius_add_time]

theorem kerrSchildMetricMat4_add_time (M_mass a_spin s : ℝ) (x : Vec4) (μ ν : Fin 4) :
    kerrSchildMetricMat4 M_mass a_spin (x + s • basisVec4 0) μ ν =
      kerrSchildMetricMat4 M_mass a_spin x μ ν := by
  unfold kerrSchildMetricMat4 kerrSchildProfileH kerrSchildNullCovec4
  rw [kerrSchildRadius_add_time]
  fin_cases μ <;> fin_cases ν <;> simp [basisVec4_apply]

/-- Spatial reflection `(t, x₁, x₂, x₃) ↦ (t, x₁, -x₂, x₃)` realizing the global stationary
time-orientation-preserving isometry `Kerr(M, a) ≅ Kerr(M, -a)`. -/
def spinParityCLM4 : Vec4 →L[ℝ] Vec4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x 0, x 1, -(x 2), x 3]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> (simp [Matrix.cons_val_zero, Matrix.cons_val_one]; try ring)
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] }

theorem spinParityCLM4_involutive (x : Vec4) :
    spinParityCLM4 (spinParityCLM4 x) = x := by
  ext i
  fin_cases i <;> simp [spinParityCLM4]

theorem spinParityCLM4_basisVec0 :
    spinParityCLM4 (basisVec4 0) = basisVec4 0 := by
  ext i
  fin_cases i <;> simp [spinParityCLM4, basisVec4_apply]

theorem kerrSchildRadius_spinParity (a_spin : ℝ) (x : Vec4) :
    kerrSchildRadius (-a_spin) (spinParityCLM4 x) = kerrSchildRadius a_spin x := by
  unfold kerrSchildRadius kerrSchildRadiusSq
  have h0 : spinParityCLM4 x 1 = x 1 := rfl
  have h1 : spinParityCLM4 x 2 = -(x 2) := rfl
  have h2 : spinParityCLM4 x 3 = x 3 := rfl
  rw [h0, h1, h2]
  simp

theorem mapsTo_spinParity_kerrExteriorDomain4 (M_mass a_spin : ℝ) :
    MapsTo spinParityCLM4
      (kerrExteriorDomain4 M_mass a_spin)
      (kerrExteriorDomain4 M_mass (-a_spin)) := by
  intro x hx
  unfold kerrExteriorDomain4 at hx ⊢
  change kerrHorizonRadius M_mass (-a_spin) < kerrSchildRadius (-a_spin) (spinParityCLM4 x)
  rw [kerrSchildRadius_spinParity]
  have hhor : kerrHorizonRadius M_mass (-a_spin) = kerrHorizonRadius M_mass a_spin := by
    unfold kerrHorizonRadius
    simp
  rwa [hhor]

theorem kerrSchildProfileH_spinParity (M_mass a_spin : ℝ) (x : Vec4) :
    kerrSchildProfileH M_mass (-a_spin) (spinParityCLM4 x) =
      kerrSchildProfileH M_mass a_spin x := by
  unfold kerrSchildProfileH
  rw [kerrSchildRadius_spinParity]
  have h3 : spinParityCLM4 x 3 = x 3 := rfl
  rw [h3]
  simp

theorem kerrSchildNullCovec4_spinParity_pair (a_spin : ℝ) (x u : Vec4) :
    ∑ μ : Fin 4, kerrSchildNullCovec4 (-a_spin) (spinParityCLM4 x) μ *
        (spinParityCLM4 u) μ =
      ∑ μ : Fin 4, kerrSchildNullCovec4 a_spin x μ * u μ := by
  have hr := kerrSchildRadius_spinParity a_spin x
  have hl0 : kerrSchildNullCovec4 (-a_spin) (spinParityCLM4 x) 0 = 1 := rfl
  have hl1 : kerrSchildNullCovec4 (-a_spin) (spinParityCLM4 x) 1 =
      kerrSchildNullCovec4 a_spin x 1 := by
    change (kerrSchildRadius (-a_spin) (spinParityCLM4 x) * (spinParityCLM4 x) 1 +
        (-a_spin) * (spinParityCLM4 x) 2) /
      (kerrSchildRadius (-a_spin) (spinParityCLM4 x) ^ 2 + (-a_spin) ^ 2) =
      (kerrSchildRadius a_spin x * x 1 + a_spin * x 2) /
      (kerrSchildRadius a_spin x ^ 2 + a_spin ^ 2)
    rw [hr]
    have hx1 : spinParityCLM4 x 1 = x 1 := rfl
    have hx2 : spinParityCLM4 x 2 = -(x 2) := rfl
    rw [hx1, hx2]
    ring
  have hl2 : kerrSchildNullCovec4 (-a_spin) (spinParityCLM4 x) 2 =
      -kerrSchildNullCovec4 a_spin x 2 := by
    change (kerrSchildRadius (-a_spin) (spinParityCLM4 x) * (spinParityCLM4 x) 2 -
        (-a_spin) * (spinParityCLM4 x) 1) /
      (kerrSchildRadius (-a_spin) (spinParityCLM4 x) ^ 2 + (-a_spin) ^ 2) =
      -((kerrSchildRadius a_spin x * x 2 - a_spin * x 1) /
      (kerrSchildRadius a_spin x ^ 2 + a_spin ^ 2))
    rw [hr]
    have hx1 : spinParityCLM4 x 1 = x 1 := rfl
    have hx2 : spinParityCLM4 x 2 = -(x 2) := rfl
    rw [hx1, hx2]
    ring
  have hl3 : kerrSchildNullCovec4 (-a_spin) (spinParityCLM4 x) 3 =
      kerrSchildNullCovec4 a_spin x 3 := by
    change (spinParityCLM4 x) 3 / kerrSchildRadius (-a_spin) (spinParityCLM4 x) =
      x 3 / kerrSchildRadius a_spin x
    rw [hr]
    rfl
  have hu0 : spinParityCLM4 u 0 = u 0 := rfl
  have hu1 : spinParityCLM4 u 1 = u 1 := rfl
  have hu2 : spinParityCLM4 u 2 = -(u 2) := rfl
  have hu3 : spinParityCLM4 u 3 = u 3 := rfl
  have hm0 : kerrSchildNullCovec4 a_spin x 0 = 1 := rfl
  simp only [Fin.sum_univ_four, hl0, hl1, hl2, hl3, hm0, hu0, hu1, hu2, hu3]
  ring

theorem kerrSchildBilin4_spinParity (M_mass a_spin : ℝ) (x u v : Vec4) :
    kerrSchildBilin4 M_mass (-a_spin) (spinParityCLM4 x)
      (spinParityCLM4 u) (spinParityCLM4 v) =
    kerrSchildBilin4 M_mass a_spin x u v := by
  rw [kerrSchildBilin4_eq, kerrSchildBilin4_eq,
    kerrSchildProfileH_spinParity,
    kerrSchildNullCovec4_spinParity_pair,
    kerrSchildNullCovec4_spinParity_pair]
  have hu0 : spinParityCLM4 u 0 = u 0 := rfl
  have hu1 : spinParityCLM4 u 1 = u 1 := rfl
  have hu2 : spinParityCLM4 u 2 = -(u 2) := rfl
  have hu3 : spinParityCLM4 u 3 = u 3 := rfl
  have hv0 : spinParityCLM4 v 0 = v 0 := rfl
  have hv1 : spinParityCLM4 v 1 = v 1 := rfl
  have hv2 : spinParityCLM4 v 2 = -(v 2) := rfl
  have hv3' : spinParityCLM4 v 3 = v 3 := rfl
  rw [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3']
  ring

theorem kerrFutureObserver4_spinParity (M_mass a_spin : ℝ) (x : Vec4) :
    kerrFutureObserver4 M_mass (-a_spin) (spinParityCLM4 x) =
      spinParityCLM4 (kerrFutureObserver4 M_mass a_spin x) := by
  have hH := kerrSchildProfileH_spinParity M_mass a_spin x
  have hr := kerrSchildRadius_spinParity a_spin x
  ext i
  fin_cases i
  · change 1 + 1 / (1 + kerrSchildProfileH M_mass (-a_spin) (spinParityCLM4 x)) =
      1 + 1 / (1 + kerrSchildProfileH M_mass a_spin x)
    rw [hH]
  · change -((kerrSchildRadius (-a_spin) (spinParityCLM4 x) * (spinParityCLM4 x) 1 +
        (-a_spin) * (spinParityCLM4 x) 2) /
      (kerrSchildRadius (-a_spin) (spinParityCLM4 x) ^ 2 + (-a_spin) ^ 2)) =
      -((kerrSchildRadius a_spin x * x 1 + a_spin * x 2) /
      (kerrSchildRadius a_spin x ^ 2 + a_spin ^ 2))
    rw [hr]
    have hx1 : spinParityCLM4 x 1 = x 1 := rfl
    have hx2 : spinParityCLM4 x 2 = -(x 2) := rfl
    rw [hx1, hx2]
    ring
  · change -((kerrSchildRadius (-a_spin) (spinParityCLM4 x) * (spinParityCLM4 x) 2 -
        (-a_spin) * (spinParityCLM4 x) 1) /
      (kerrSchildRadius (-a_spin) (spinParityCLM4 x) ^ 2 + (-a_spin) ^ 2)) =
      -(-((kerrSchildRadius a_spin x * x 2 - a_spin * x 1) /
      (kerrSchildRadius a_spin x ^ 2 + a_spin ^ 2)))
    rw [hr]
    have hx1 : spinParityCLM4 x 1 = x 1 := rfl
    have hx2 : spinParityCLM4 x 2 = -(x 2) := rfl
    rw [hx1, hx2]
    ring
  · change -((spinParityCLM4 x) 3 / kerrSchildRadius (-a_spin) (spinParityCLM4 x)) =
      -(x 3 / kerrSchildRadius a_spin x)
    rw [hr]
    rfl

/-- Composing any `IsStationaryKerrExteriorIsometry4` with `spinParityCLM4` flips `a_spin ↦ -a_spin`
while preserving smoothness, `Φ_T`-equivariance, time orientation, and the Lorentzian metric. -/
def IsStationaryKerrExteriorIsometry4.negSpin
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : TruthMines.Core.Geometry.Lorentzian.LorentzianMetric 𝓘(ℝ, Vec4) M}
    {T_orient : TruthMines.Core.Geometry.Lorentzian.TimeOrientation g}
    {Φ_T : ℝ → M → M} {D : Set M} {M_mass a_spin : ℝ}
    (hD_open : IsOpen D)
    (iso : IsStationaryKerrExteriorIsometry4 g T_orient Φ_T D M_mass a_spin) :
    IsStationaryKerrExteriorIsometry4 g T_orient Φ_T D M_mass (-a_spin) where
  mass_pos := iso.mass_pos
  spin_le_mass := by simpa using iso.spin_le_mass
  F := spinParityCLM4 ∘ iso.F
  F_inv := iso.F_inv ∘ spinParityCLM4
  F_smooth := spinParityCLM4.contDiff.contMDiff.comp_contMDiffOn iso.F_smooth
  F_inv_smooth := iso.F_inv_smooth.comp
    spinParityCLM4.contDiff.contMDiff.contMDiffOn
    (fun x hx => by
      simpa using mapsTo_spinParity_kerrExteriorDomain4 M_mass (-a_spin) hx)
  F_maps := (mapsTo_spinParity_kerrExteriorDomain4 M_mass a_spin).comp iso.F_maps
  F_inv_maps := iso.F_inv_maps.comp (fun x hx => by
    simpa using mapsTo_spinParity_kerrExteriorDomain4 M_mass (-a_spin) hx)
  F_left_inv := fun p hp => by
    simp [Function.comp_apply, spinParityCLM4_involutive, iso.F_left_inv p hp]
  F_right_inv := fun x hx => by
    have hx' : spinParityCLM4 x ∈ kerrExteriorDomain4 M_mass a_spin := by
      simpa using mapsTo_spinParity_kerrExteriorDomain4 M_mass (-a_spin) hx
    simp [Function.comp_apply, iso.F_right_inv _ hx', spinParityCLM4_involutive]
  F_equivariant_T := fun s p hp => by
    simp [Function.comp_apply, iso.F_equivariant_T s p hp, map_add, map_smul,
      spinParityCLM4_basisVec0]
  F_preserves_time_orientation := fun p hp => by
    have hdiffF : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p :=
      (iso.F_smooth p hp).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        (hD_open.mem_nhds hp)
    have hdiffP : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) spinParityCLM4 (iso.F p) :=
      (spinParityCLM4.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    let w : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p (T_orient.field p)
    have hmf : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 ∘ iso.F) p
        (T_orient.field p) : Vec4) = spinParityCLM4 w := by
      rw [mfderiv_comp p hdiffP hdiffF, ContinuousLinearMap.coe_comp, Function.comp_apply]
      change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 : Vec4 → Vec4) (iso.F p)) w =
        spinParityCLM4 w
      rw [mfderiv_eq_fderiv, spinParityCLM4.fderiv]
      rfl
    have heq :
        kerrSchildBilin4 M_mass (-a_spin) ((spinParityCLM4 ∘ iso.F) p)
          (kerrFutureObserver4 M_mass (-a_spin) ((spinParityCLM4 ∘ iso.F) p))
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 ∘ iso.F) p (T_orient.field p)) =
        kerrSchildBilin4 M_mass a_spin (iso.F p)
          (kerrFutureObserver4 M_mass a_spin (iso.F p)) w := by
      simp only [Function.comp_apply, kerrFutureObserver4_spinParity, hmf]
      exact kerrSchildBilin4_spinParity M_mass a_spin (iso.F p)
        (kerrFutureObserver4 M_mass a_spin (iso.F p)) w
    rw [heq]
    exact iso.F_preserves_time_orientation p hp
  F_isometry := fun p hp u v => by
    have hdiffF : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p :=
      (iso.F_smooth p hp).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        (hD_open.mem_nhds hp)
    have hdiffP : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) spinParityCLM4 (iso.F p) :=
      (spinParityCLM4.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    let wu : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p u
    let wv : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p v
    have hmf (z : TangentSpace 𝓘(ℝ, Vec4) p) :
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 ∘ iso.F) p z : Vec4) =
        spinParityCLM4 (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p z : Vec4) := by
      let wz : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) iso.F p z
      rw [mfderiv_comp p hdiffP hdiffF, ContinuousLinearMap.coe_comp, Function.comp_apply]
      change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 : Vec4 → Vec4) (iso.F p)) wz =
        spinParityCLM4 wz
      rw [mfderiv_eq_fderiv, spinParityCLM4.fderiv]
      rfl
    have heq :
        kerrSchildBilin4 M_mass (-a_spin) ((spinParityCLM4 ∘ iso.F) p)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 ∘ iso.F) p u)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (spinParityCLM4 ∘ iso.F) p v) =
        kerrSchildBilin4 M_mass a_spin (iso.F p) wu wv := by
      simp only [Function.comp_apply, hmf u, hmf v]
      exact kerrSchildBilin4_spinParity M_mass a_spin (iso.F p) wu wv
    exact heq.trans (iso.F_isometry p hp u v)

end TruthMines.Results.BlackHoleUniqueness
