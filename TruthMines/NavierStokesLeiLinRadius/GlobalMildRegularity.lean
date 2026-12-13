module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import TruthMines.NavierStokesLeiLinRadius.SolenoidalTensorDuality

/-!
# Infinite-Dimensional Global Mild Regularity and `𝒳¹(𝕋³)` Persistence Below `R_μ = (32 / 11) μ`

Establishes global-in-time mild existence, uniqueness in `C([0, ∞); 𝒳⁰(𝕋³))`, persistence of
`𝒳¹(𝕋³)` regularity, `𝒳⁻¹(𝕋³)` Lyapunov monotonicity, global `L¹(0, ∞; 𝒳¹(𝕋³))` viscous
dissipation, and uniform global `𝒳⁰(𝕋³)` bounds for the full infinite-dimensional 3D
incompressible periodic Navier–Stokes system on `𝕋³ = (ℝ / 2πℤ)³` for every divergence-free,
mean-zero, Hermitian reality-symmetric initial velocity field `u₀ ∈ 𝒳¹(𝕋³)` satisfying the
critical Lei–Lin smallness condition

`‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ ≈ 2.9090909 μ`.

On `𝕋³`, Ambrose, Lopes Filho, and Nussenzveig Lopes (`arXiv:2205.12383`, Theorem 1) proved
global mild well-posedness for rough data `u₀ ∈ 𝒳⁻¹(𝕋³)` below an unspecified sufficiently small
threshold `ε₀ > 0`; on `ℝ³` (for general rough data `u₀ ∈ 𝒳⁻¹(ℝ³)`, up to the `(2π)^{-3}` continuous
Fourier normalization factor), Lei & Lin (2011), Dascaliuc–Pham–Thomann (2024), and Zhang & Liu
(`arXiv:2612.05338v1`, Theorem 1) obtained explicit thresholds corresponding in unit-normalized
conventions to `μ`, `2 μ`, and `(3 √3 / 2) μ ≈ 2.5980762 μ`. Using the `11 / 32` solenoidal
tensor-duality bilinear bound on `𝕋³`, this module establishes the explicit `𝒳⁻¹(𝕋³)` global
regularity threshold `(32 / 11) μ` for the smoother periodic initial-data class `u₀ ∈ 𝒳¹(𝕋³)`
(`TorusSummableXOne u₀`), with uniqueness among all mean-zero, divergence-free, Hermitian
reality-symmetric Duhamel mild solutions in `C([0, ∞); 𝒳⁰(𝕋³))` (`IsTorusNavierStokesMildSolution`),
and exhibits an explicit divergence-free 3D initial velocity field `u₀ ∈ 𝒳¹(𝕋³)` with nonvanishing
convective nonlinearity `𝒩_{𝕋³}(u₀) ≠ 0` inside `(3 √3 / 2) μ < ‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace TruthMines.NavierStokesLeiLinRadius

/-! ## Global Mild Solution Predicate and Critical Regularity Radii on `𝕋³` -/

/-- Continuity of a time-dependent periodic velocity field `u : ℝ → TorusVelocity` on `S ⊆ ℝ`
with respect to the Wiener Fourier-`L¹` metric `‖u(t') - u(t)‖_{𝒳⁰(𝕋³)}`. -/
def IsContinuousInXZeroOn (S : Set ℝ) (u : ℝ → TorusVelocity) : Prop :=
  ∀ t ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t' ∈ S, |t' - t| < δ → torusXZeroNorm (u t' - u t) < ε

/-- Continuity of a time-dependent periodic velocity field `u : ℝ → TorusVelocity` on `S ⊆ ℝ`
with respect to the dissipative Lei–Lin metric `‖u(t') - u(t)‖_{𝒳¹(𝕋³)}`. -/
def IsContinuousInXOneOn (S : Set ℝ) (u : ℝ → TorusVelocity) : Prop :=
  ∀ t ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t' ∈ S, |t' - t| < δ → torusXOneNorm (u t' - u t) < ε

/-- Infinite-dimensional Duhamel mild solution of the 3D incompressible periodic Navier–Stokes
equations `∂_t u - μ Δ u + ℙ[(u · ∇) u] = 0`, `∇ · u = 0` on `[0, T] × 𝕋³`. -/
def IsTorusNavierStokesMildSolutionOn (μ T : ℝ) (u₀ : TorusVelocity)
    (u : ℝ → TorusVelocity) : Prop :=
  u 0 = u₀ ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    IsMeanZero (u t) ∧
    IsTorusDivergenceFree (u t) ∧
    IsTorusRealitySymmetric (u t) ∧
    TorusSummableXZero (u t)) ∧
  IsContinuousInXZeroOn (Icc (0 : ℝ) T) u ∧
  ∀ t ∈ Icc (0 : ℝ) T, ∀ k : Wavevector, ∀ j : Fin 3,
    u t k j =
      ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * u₀ k j +
        ∫ s in (0 : ℝ)..t,
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (u s) k j

/-- Global-in-time infinite-dimensional Duhamel mild solution of the 3D incompressible periodic
Navier–Stokes equations on `[0, ∞) × 𝕋³` in `C([0, ∞); 𝒳⁰(𝕋³))`. -/
def IsTorusNavierStokesMildSolution (μ : ℝ) (u₀ : TorusVelocity)
    (u : ℝ → TorusVelocity) : Prop :=
  u 0 = u₀ ∧
  (∀ t : ℝ, 0 ≤ t →
    IsMeanZero (u t) ∧
    IsTorusDivergenceFree (u t) ∧
    IsTorusRealitySymmetric (u t) ∧
    TorusSummableXZero (u t)) ∧
  IsContinuousInXZeroOn (Ici (0 : ℝ)) u ∧
  ∀ t : ℝ, 0 ≤ t → ∀ k : Wavevector, ∀ j : Fin 3,
    u t k j =
      ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * u₀ k j +
        ∫ s in (0 : ℝ)..t,
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (u s) k j

/-- Unit-normalized critical Lei–Lin threshold `(3 √3 / 2) μ ≈ 2.5980762 μ` corresponding to
Zhang & Liu's pointwise constant `C_* = 2 / (3 √3)` (`arXiv:2612.05338v1`, Theorem 1 on `ℝ³`,
where `(2π)^{-3}` Fourier normalization scales the threshold by `(2π)³`). -/
noncomputable def zhangLiuRadius (μ : ℝ) : ℝ :=
  (3 * Real.sqrt 3 / 2) * μ

/-- Expanded critical Lei–Lin global regularity threshold `(32 / 11) μ ≈ 2.9090909 μ`
established via traceless outer-product solenoidal tensor duality. -/
noncomputable def solenoidalDualityRadius (μ : ℝ) : ℝ :=
  (32 / 11 : ℝ) * μ

/-- Strict global regularity radius expansion `(3 √3 / 2) μ < (32 / 11) μ` for every `μ > 0`. -/
theorem zhangLiuRadius_lt_solenoidalDualityRadius {μ : ℝ} (hμ : 0 < μ) :
    zhangLiuRadius μ < solenoidalDualityRadius μ := by
  unfold zhangLiuRadius solenoidalDualityRadius
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := eleven_div_32_lt_zhang_liu_constant
  have h2 : 3 * Real.sqrt 3 / 2 < (32 / 11 : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at h1
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  exact mul_lt_mul_of_pos_right h2 hμ

/-! ## Elementary Vector, Lei–Lin Norm, and Bilinear Difference Estimates -/

private theorem cVecNorm_neg (a : Vec3C) : cVecNorm (-a) = cVecNorm a := by
  have : (-a) = fun j => (-1 : ℂ) * a j := by ext j; simp
  rw [this, cVecNorm_smul]; simp

private theorem cVecNorm_sub_le (a b : Vec3C) : cVecNorm (a - b) ≤ cVecNorm a + cVecNorm b := by
  rw [sub_eq_add_neg, ← cVecNorm_neg b]
  exact cVecNorm_triangle a (-b)

private theorem cVecNorm_abs_sub_le (a b : Vec3C) :
    |cVecNorm a - cVecNorm b| ≤ cVecNorm (a - b) := by
  rw [abs_le]
  have h1 : cVecNorm a ≤ cVecNorm (a - b) + cVecNorm b := by
    simpa [sub_add_cancel] using cVecNorm_triangle (a - b) b
  have h2 : cVecNorm b ≤ cVecNorm (a - b) + cVecNorm a := by
    have := cVecNorm_triangle (b - a) a
    rw [sub_add_cancel] at this
    have hneg : -(a - b) = b - a := by ext j; simp
    rw [← hneg, cVecNorm_neg] at this
    exact this
  constructor <;> linarith

private theorem vecNorm_add_le (p q : Vec3R) : vecNorm (p + q) ≤ vecNorm p + vecNorm q := by
  have hexp : vecNormSq (p + q) = vecNormSq p + vecNormSq q + 2 * vecDot p q := by
    unfold vecNormSq vecDot; simp only [Pi.add_apply, Fin.sum_univ_three]; ring
  have hdot : vecDot p q ≤ vecNorm p * vecNorm q := (le_abs_self _).trans (vecDot_abs_le p q)
  have hle : vecNormSq (p + q) ≤ (vecNorm p + vecNorm q) ^ 2 := by
    have : (vecNorm p + vecNorm q) ^ 2 =
        vecNormSq p + vecNormSq q + 2 * (vecNorm p * vecNorm q) := by
      rw [add_sq, vecNorm_sq, vecNorm_sq]; ring
    linarith
  rw [← Real.sqrt_sq (add_nonneg (vecNorm_nonneg p) (vecNorm_nonneg q))]
  exact Real.sqrt_le_sqrt hle

private theorem torusSummableXZero_add {u v : TorusVelocity}
    (hu : TorusSummableXZero u) (hv : TorusSummableXZero v) :
    TorusSummableXZero (u + v) := by
  refine Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _])
    (fun k => ?_) (hu.add hv)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Pi.add_apply]; exact cVecNorm_triangle (u k) (v k)

private theorem torusSummableXZero_neg {u : TorusVelocity} (hu : TorusSummableXZero u) :
    TorusSummableXZero (-u) := by
  have : (fun k : Wavevector => if k = 0 then (0 : ℝ) else cVecNorm ((-u) k)) =
      fun k => if k = 0 then 0 else cVecNorm (u k) := by
    ext k; split_ifs <;> [rfl; exact cVecNorm_neg (u k)]
  unfold TorusSummableXZero; rwa [this]

private theorem torusSummableXZero_sub {u v : TorusVelocity}
    (hu : TorusSummableXZero u) (hv : TorusSummableXZero v) :
    TorusSummableXZero (u - v) := by
  rw [sub_eq_add_neg]; exact torusSummableXZero_add hu (torusSummableXZero_neg hv)

private theorem torusSummableXOne_add {u v : TorusVelocity}
    (hu : TorusSummableXOne u) (hv : TorusSummableXOne v) :
    TorusSummableXOne (u + v) := by
  refine Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)])
    (fun k => ?_) (hu.add hv)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Pi.add_apply]
    calc vecNorm (intToRealVec k) * cVecNorm (u k + v k)
        ≤ vecNorm (intToRealVec k) * (cVecNorm (u k) + cVecNorm (v k)) :=
          mul_le_mul_of_nonneg_left (cVecNorm_triangle _ _) (vecNorm_nonneg _)
      _ = vecNorm (intToRealVec k) * cVecNorm (u k) +
          vecNorm (intToRealVec k) * cVecNorm (v k) := by ring

private theorem torusSummableXOne_neg {u : TorusVelocity} (hu : TorusSummableXOne u) :
    TorusSummableXOne (-u) := by
  have : (fun k : Wavevector => if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm ((-u) k)) =
      fun k => if k = 0 then 0 else vecNorm (intToRealVec k) * cVecNorm (u k) := by
    ext k; split_ifs <;> [rfl; rw [Pi.neg_apply, cVecNorm_neg]]
  unfold TorusSummableXOne; rwa [this]

private theorem torusSummableXOne_sub {u v : TorusVelocity}
    (hu : TorusSummableXOne u) (hv : TorusSummableXOne v) :
    TorusSummableXOne (u - v) := by
  rw [sub_eq_add_neg]; exact torusSummableXOne_add hu (torusSummableXOne_neg hv)

private theorem torusXZeroNorm_neg (u : TorusVelocity) :
    torusXZeroNorm (-u) = torusXZeroNorm u := by
  unfold torusXZeroNorm
  refine tsum_congr fun k => ?_
  split_ifs <;> [rfl; exact cVecNorm_neg (u k)]

private theorem torusXZeroNorm_sub_comm (u v : TorusVelocity) :
    torusXZeroNorm (u - v) = torusXZeroNorm (v - u) := by
  have : u - v = -(v - u) := by ext k j; simp
  rw [this, torusXZeroNorm_neg]

private theorem torusXZeroNorm_add_le {u v : TorusVelocity}
    (hu : TorusSummableXZero u) (hv : TorusSummableXZero v) :
    torusXZeroNorm (u + v) ≤ torusXZeroNorm u + torusXZeroNorm v := by
  unfold torusXZeroNorm
  rw [← hu.tsum_add hv]
  refine (torusSummableXZero_add hu hv).tsum_le_tsum (fun k => ?_) (hu.add hv)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Pi.add_apply]; exact cVecNorm_triangle (u k) (v k)

private theorem torusXZeroNorm_triangle {u v w : TorusVelocity}
    (hu : TorusSummableXZero u) (hv : TorusSummableXZero v) (hw : TorusSummableXZero w) :
    torusXZeroNorm (u - w) ≤ torusXZeroNorm (u - v) + torusXZeroNorm (v - w) := by
  have : u - w = (u - v) + (v - w) := by ext k j; simp
  rw [this]
  exact torusXZeroNorm_add_le (torusSummableXZero_sub hu hv) (torusSummableXZero_sub hv hw)

private theorem torusXZeroNorm_abs_sub_le {u v : TorusVelocity}
    (hu : TorusSummableXZero u) (hv : TorusSummableXZero v) :
    |torusXZeroNorm u - torusXZeroNorm v| ≤ torusXZeroNorm (u - v) := by
  rw [abs_le]
  have h1 : torusXZeroNorm u ≤ torusXZeroNorm (u - v) + torusXZeroNorm v := by
    have : u = (u - v) + v := by ext k j; simp
    conv_lhs => rw [this]
    exact torusXZeroNorm_add_le (torusSummableXZero_sub hu hv) hv
  have h2 : torusXZeroNorm v ≤ torusXZeroNorm (u - v) + torusXZeroNorm u := by
    have : v = (v - u) + u := by ext k j; simp
    conv_lhs => rw [this]
    rw [torusXZeroNorm_sub_comm u v]
    exact torusXZeroNorm_add_le (torusSummableXZero_sub hv hu) hu
  constructor <;> linarith

private theorem torusXOneNorm_neg (u : TorusVelocity) :
    torusXOneNorm (-u) = torusXOneNorm u := by
  unfold torusXOneNorm
  refine tsum_congr fun k => ?_
  split_ifs <;> [rfl; rw [Pi.neg_apply, cVecNorm_neg]]

private theorem torusXOneNorm_sub_comm (u v : TorusVelocity) :
    torusXOneNorm (u - v) = torusXOneNorm (v - u) := by
  have : u - v = -(v - u) := by ext k j; simp
  rw [this, torusXOneNorm_neg]

private theorem torusXOneNorm_add_le {u v : TorusVelocity}
    (hu : TorusSummableXOne u) (hv : TorusSummableXOne v) :
    torusXOneNorm (u + v) ≤ torusXOneNorm u + torusXOneNorm v := by
  unfold torusXOneNorm
  rw [← hu.tsum_add hv]
  refine (torusSummableXOne_add hu hv).tsum_le_tsum (fun k => ?_) (hu.add hv)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Pi.add_apply]
    calc vecNorm (intToRealVec k) * cVecNorm (u k + v k)
        ≤ vecNorm (intToRealVec k) * (cVecNorm (u k) + cVecNorm (v k)) :=
          mul_le_mul_of_nonneg_left (cVecNorm_triangle _ _) (vecNorm_nonneg _)
      _ = vecNorm (intToRealVec k) * cVecNorm (u k) +
          vecNorm (intToRealVec k) * cVecNorm (v k) := by ring

private theorem torusXOneNorm_triangle {u v w : TorusVelocity}
    (hu : TorusSummableXOne u) (hv : TorusSummableXOne v) (hw : TorusSummableXOne w) :
    torusXOneNorm (u - w) ≤ torusXOneNorm (u - v) + torusXOneNorm (v - w) := by
  have : u - w = (u - v) + (v - w) := by ext k j; simp
  rw [this]
  exact torusXOneNorm_add_le (torusSummableXOne_sub hu hv) (torusSummableXOne_sub hv hw)

private theorem torusXOneNorm_abs_sub_le {u v : TorusVelocity}
    (hu : TorusSummableXOne u) (hv : TorusSummableXOne v) :
    |torusXOneNorm u - torusXOneNorm v| ≤ torusXOneNorm (u - v) := by
  rw [abs_le]
  have h1 : torusXOneNorm u ≤ torusXOneNorm (u - v) + torusXOneNorm v := by
    have : u = (u - v) + v := by ext k j; simp
    conv_lhs => rw [this]
    exact torusXOneNorm_add_le (torusSummableXOne_sub hu hv) hv
  have h2 : torusXOneNorm v ≤ torusXOneNorm (u - v) + torusXOneNorm u := by
    have : v = (v - u) + u := by ext k j; simp
    conv_lhs => rw [this]
    rw [torusXOneNorm_sub_comm u v]
    exact torusXOneNorm_add_le (torusSummableXOne_sub hv hu) hu
  constructor <;> linarith

private theorem torusXZeroNorm_le_torusXOneNorm {u : TorusVelocity}
    (hu1 : TorusSummableXOne u) :
    torusXZeroNorm u ≤ torusXOneNorm u := by
  unfold torusXZeroNorm torusXOneNorm
  refine (torusSummable_zero_of_one hu1).tsum_le_tsum (fun k => ?_) hu1
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    simpa using mul_le_mul_of_nonneg_right (one_le_vecNorm_intToRealVec hk) (cVecNorm_nonneg (u k))

private theorem torusXMinusOneNorm_le_torusXZeroNorm {u : TorusVelocity}
    (hu0 : TorusSummableXZero u) :
    torusXMinusOneNorm u ≤ torusXZeroNorm u := by
  unfold torusXMinusOneNorm torusXZeroNorm
  refine (torusSummable_minusOne_of_zero hu0).tsum_le_tsum (fun k => ?_) hu0
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    exact div_le_self (cVecNorm_nonneg (u k)) (one_le_vecNorm_intToRealVec hk)

/-- Bilinear convective mode bound `‖ℬ(u, v)_k‖₂ ≤ |k| ∑_p ‖u_p‖₂ ‖v_{k - p}‖₂` for divergence-free
`u` with `u, v ∈ 𝒳⁰(𝕋³)`. -/
private theorem torusConvectiveBilinear_mode_norm_le {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u)
    (hu0 : TorusSummableXZero u) (hv0 : TorusSummableXZero v) (k : Wavevector) :
    cVecNorm (torusConvectiveBilinear u v k) ≤
      vecNorm (intToRealVec k) * ∑' p : Wavevector, cVecNorm (u p) * cVecNorm (v (k - p)) := by
  have hu0_z : u 0 = 0 := hmz_u
  have hv0_z : v 0 = 0 := hmz_v
  have hprod_s : Summable fun p : Wavevector => cVecNorm (u p) * cVecNorm (v (k - p)) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (cVecNorm_nonneg _) (cVecNorm_nonneg _)) (fun p => ?_)
      (hu0.mul_right (torusXZeroNorm v))
    by_cases hp : p = 0
    · rw [hp, hu0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
    · simp only [hp, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (cVecNorm_le_torusXZeroNorm hmz_v hv0 (k - p))
        (cVecNorm_nonneg _)
  by_cases hk : k = 0
  · subst hk
    simp [torusConvectiveBilinear, intToRealVec_zero, (cVecNorm_eq_zero_iff 0).mpr rfl,
      (vecNorm_eq_zero_iff 0).mpr rfl]
  · unfold torusConvectiveBilinear
    simp only [hk, ↓reduceIte]
    rw [cVecNorm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (lerayProject_norm_le _ _).trans ?_
    set f : Wavevector → Vec3C := fun p m =>
      realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m
    have hf_s : ∀ m : Fin 3, Summable fun p => f p m :=
      summable_convective_mode hmz_u hmz_v hdiv_u hu0 hv0 k
    have hf_norm_le : ∀ p : Wavevector,
        cVecNorm (f p) ≤ vecNorm (intToRealVec k) * (cVecNorm (u p) * cVecNorm (v (k - p))) := by
      intro p
      have hdot : realComplexDot (intToRealVec (k - p)) (u p) =
          realComplexDot (intToRealVec k) (u p) := by
        have : realComplexDot (intToRealVec (k - p)) (u p) =
            realComplexDot (intToRealVec k) (u p) - realComplexDot (intToRealVec p) (u p) := by
          rw [intToRealVec_sub]; unfold realComplexDot
          simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
        rw [this, hdiv_u p, sub_zero]
      have hf_smul : f p = fun m => realComplexDot (intToRealVec k) (u p) * v (k - p) m := by
        ext m; dsimp [f]; rw [hdot]
      rw [hf_smul, cVecNorm_smul]
      calc ‖realComplexDot (intToRealVec k) (u p)‖ * cVecNorm (v (k - p))
          ≤ (vecNorm (intToRealVec k) * cVecNorm (u p)) * cVecNorm (v (k - p)) :=
            mul_le_mul_of_nonneg_right (realComplexDot_norm_le _ _) (cVecNorm_nonneg _)
        _ = vecNorm (intToRealVec k) * (cVecNorm (u p) * cVecNorm (v (k - p))) := by ring
    have hf_norm_s : Summable fun p => cVecNorm (f p) :=
      Summable.of_nonneg_of_le (fun _ => cVecNorm_nonneg _) hf_norm_le
        (hprod_s.mul_left (vecNorm (intToRealVec k)))
    -- Bound cVecNorm (∑' p, f p) ≤ ∑' p, cVecNorm (f p)
    have htsum_vec : cVecNorm (fun m => ∑' p : Wavevector, f p m) ≤
        ∑' p : Wavevector, cVecNorm (f p) := by
      set V : Vec3C := fun m => ∑' p : Wavevector, f p m
      by_cases hV0 : cVecNorm V = 0
      · rw [hV0]; exact tsum_nonneg fun p => cVecNorm_nonneg (f p)
      · have hV_pos : 0 < cVecNorm V := lt_of_le_of_ne (cVecNorm_nonneg V) (Ne.symm hV0)
        have hre_s : ∀ j : Fin 3, Summable fun p => (f p j).re := fun j =>
          Complex.reCLM.summable (hf_s j)
        have him_s : ∀ j : Fin 3, Summable fun p => (f p j).im := fun j =>
          Complex.imCLM.summable (hf_s j)
        have hre_sum : ∀ j : Fin 3, (V j).re = ∑' p : Wavevector, (f p j).re := fun j =>
          Complex.reCLM.map_tsum (hf_s j)
        have him_sum : ∀ j : Fin 3, (V j).im = ∑' p : Wavevector, (f p j).im := fun j =>
          Complex.imCLM.map_tsum (hf_s j)
        have hV_sq : cVecNorm V ^ 2 =
            ∑' p : Wavevector, ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) := by
          rw [cVecNorm_sq]; unfold cVecNormSq
          have hterm : ∀ j : Fin 3, Complex.normSq (V j) =
              ∑' p : Wavevector, ((f p j).re * (V j).re + (f p j).im * (V j).im) := by
            intro j
            have hns : Complex.normSq (V j) =
                (∑' p : Wavevector, (f p j).re) * (V j).re +
                  (∑' p : Wavevector, (f p j).im) * (V j).im := by
              rw [Complex.normSq_apply]
              exact congrArg₂ (· + ·) (congrArg (· * (V j).re) (hre_sum j))
                (congrArg (· * (V j).im) (him_sum j))
            rw [hns, ← tsum_mul_right, ← tsum_mul_right,
              ← ((hre_s j).mul_right (V j).re).tsum_add ((him_s j).mul_right (V j).im)]
          simp_rw [hterm]
          exact (Summable.tsum_finsetSum fun j _ =>
            ((hre_s j).mul_right (V j).re).add ((him_s j).mul_right (V j).im)).symm
        have hpt : ∀ p : Wavevector,
            ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) ≤
            cVecNorm (f p) * cVecNorm V := by
          intro p
          have heq : ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) =
              (cHermDot (f p) V).re := by
            unfold cHermDot
            simp [Fin.sum_univ_three, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          rw [heq]; exact (Complex.re_le_norm _).trans (cHermDot_norm_le (f p) V)
        have hsum_lhs : Summable fun p : Wavevector =>
            ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) :=
          summable_sum fun j _ =>
            ((hre_s j).mul_right (V j).re).add ((him_s j).mul_right (V j).im)
        have hle_sq : cVecNorm V ^ 2 ≤ (∑' p : Wavevector, cVecNorm (f p)) * cVecNorm V := by
          rw [hV_sq, ← tsum_mul_right]
          exact hsum_lhs.tsum_le_tsum hpt (hf_norm_s.mul_right (cVecNorm V))
        nlinarith
    refine htsum_vec.trans ?_
    rw [← tsum_mul_left]
    exact hf_norm_s.tsum_le_tsum hf_norm_le (hprod_s.mul_left _)

/-- Bilinear convective decomposition `𝒩(u) - 𝒩(v) = ℬ(u - v, u) + ℬ(v, u - v)` on `𝒳⁰(𝕋³)`. -/
private theorem torusConvectiveNonlinearity_sub_eq {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u) (hdiv_v : IsTorusDivergenceFree v)
    (hu0 : TorusSummableXZero u) (hv0 : TorusSummableXZero v) :
    torusConvectiveNonlinearity u - torusConvectiveNonlinearity v =
      torusConvectiveBilinear (u - v) u + torusConvectiveBilinear v (u - v) := by
  have hmz_sub : IsMeanZero (u - v) := by
    change u 0 - v 0 = 0; rw [hmz_u, hmz_v, sub_self]
  have hdiv_sub : IsTorusDivergenceFree (u - v) := by
    intro p
    have : realComplexDot (intToRealVec p) ((u - v) p) =
        realComplexDot (intToRealVec p) (u p) - realComplexDot (intToRealVec p) (v p) := by
      unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
    rw [this, hdiv_u p, hdiv_v p, sub_zero]
  have hsub0 : TorusSummableXZero (u - v) := torusSummableXZero_sub hu0 hv0
  ext k j
  by_cases hk : k = 0
  · subst hk; simp [torusConvectiveNonlinearity, torusConvectiveBilinear]
  · change torusConvectiveNonlinearity u k j - torusConvectiveNonlinearity v k j =
      torusConvectiveBilinear (u - v) u k j + torusConvectiveBilinear v (u - v) k j
    simp only [torusConvectiveNonlinearity, torusConvectiveBilinear, hk, ↓reduceIte]
    have hsum_split : (fun m : Fin 3 =>
        (∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m) -
        (∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (v p) * v (k - p) m)) =
        (fun m => ∑' p : Wavevector,
          realComplexDot (intToRealVec (k - p)) ((u - v) p) * u (k - p) m) +
        (fun m => ∑' p : Wavevector,
          realComplexDot (intToRealVec (k - p)) (v p) * (u - v) (k - p) m) := by
      ext m
      have hs_uu := summable_convective_mode hmz_u hmz_u hdiv_u hu0 hu0 k m
      have hs_vv := summable_convective_mode hmz_v hmz_v hdiv_v hv0 hv0 k m
      have hs_du := summable_convective_mode hmz_sub hmz_u hdiv_sub hsub0 hu0 k m
      have hs_vd := summable_convective_mode hmz_v hmz_sub hdiv_v hv0 hsub0 k m
      simp only [Pi.add_apply]
      rw [← hs_uu.tsum_sub hs_vv, ← hs_du.tsum_add hs_vd]
      refine tsum_congr fun p => ?_
      unfold realComplexDot
      simp only [Pi.sub_apply, Fin.sum_univ_three]
      ring
    have hlp_sub : ∀ (a b : Vec3C),
        lerayProject (intToRealVec k) a j - lerayProject (intToRealVec k) b j =
          lerayProject (intToRealVec k) (fun m => a m - b m) j := by
      intro a b
      have : a = (fun m => a m - b m) + b := by ext m; simp
      conv_lhs => rw [this, lerayProject_add]
      simp
    have hfactor : (-Complex.I) * lerayProject (intToRealVec k)
          (fun m => ∑' p, realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m) j -
        (-Complex.I) * lerayProject (intToRealVec k)
          (fun m => ∑' p, realComplexDot (intToRealVec (k - p)) (v p) * v (k - p) m) j =
        (-Complex.I) * (lerayProject (intToRealVec k)
          (fun m => ∑' p, realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m) j -
          lerayProject (intToRealVec k)
          (fun m => ∑' p, realComplexDot (intToRealVec (k - p)) (v p) * v (k - p) m) j) := by ring
    rw [hfactor, hlp_sub, hsum_split, lerayProject_add]
    simp only [Pi.add_apply]; ring

/-- Convolution `𝒳⁻¹` bound for `ℬ(u, v)`:
`∑_{k ∈ F} |k|⁻¹ ‖ℬ(u, v)_k‖₂ ≤ ‖u‖_{𝒳⁰} ‖v‖_{𝒳⁰}` for every finite mode set `F ⊂ ℤ³`. -/
private theorem torusConvectiveBilinear_finset_xMinusOne_le {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u)
    (hu0 : TorusSummableXZero u) (hv0 : TorusSummableXZero v) (F : Finset Wavevector) :
    (∑ k ∈ F, if k = 0 then (0 : ℝ)
      else cVecNorm (torusConvectiveBilinear u v k) / vecNorm (intToRealVec k)) ≤
      torusXZeroNorm u * torusXZeroNorm v := by
  have hu0_z : u 0 = 0 := hmz_u
  have hv0_z : v 0 = 0 := hmz_v
  set g : Wavevector → Wavevector → ℝ := fun k p =>
    if k = 0 then 0 else cVecNorm (u p) * cVecNorm (v (k - p))
  have hg_s : ∀ k : Wavevector, Summable (g k) := by
    intro k; dsimp [g]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (cVecNorm_nonneg _) (cVecNorm_nonneg _)) (fun p => ?_)
        (hu0.mul_right (torusXZeroNorm v))
      by_cases hp : p = 0
      · rw [hp, hu0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
      · simp only [hp, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (cVecNorm_le_torusXZeroNorm hmz_v hv0 (k - p))
          (cVecNorm_nonneg _)
  have hstep1 : (∑ k ∈ F, if k = 0 then (0 : ℝ)
      else cVecNorm (torusConvectiveBilinear u v k) / vecNorm (intToRealVec k)) ≤
      ∑ k ∈ F, ∑' p : Wavevector, g k p := by
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp [g]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
      have hkn_pos : 0 < vecNorm (intToRealVec k) := (vecNorm_pos_iff _).mpr hkR
      rw [div_le_iff₀ hkn_pos, mul_comm]
      exact torusConvectiveBilinear_mode_norm_le hmz_u hmz_v hdiv_u hu0 hv0 k
  rw [← Summable.tsum_finsetSum (fun k _ => hg_s k)] at hstep1
  refine hstep1.trans ?_
  have houter_eq : (∑' p : Wavevector,
      (if p = 0 then (0 : ℝ) else cVecNorm (u p)) * torusXZeroNorm v) =
      torusXZeroNorm u * torusXZeroNorm v := tsum_mul_right
  rw [← houter_eq]
  refine (summable_sum (s := F) fun k _ => hg_s k).tsum_le_tsum (fun p => ?_)
    (hu0.mul_right (torusXZeroNorm v))
  by_cases hp : p = 0
  · subst hp
    have : ∀ k ∈ F, g k 0 = 0 := fun k _ => by
      dsimp [g]; rw [hu0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
    simp [Finset.sum_eq_zero this]
  · simp only [hp, ↓reduceIte]
    have hle_img : (∑ k ∈ F, g k p) ≤
        ∑ k ∈ F, cVecNorm (u p) *
          (if k - p = 0 then (0 : ℝ) else cVecNorm (v (k - p))) := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [g]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        exact mul_nonneg (cVecNorm_nonneg _)
          (by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _])
      · simp only [hk, ↓reduceIte]
        by_cases hkp : k - p = 0
        · rw [hkp, hv0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
        · simp [hkp]
    rw [← Finset.mul_sum] at hle_img
    refine hle_img.trans (mul_le_mul_of_nonneg_left ?_ (cVecNorm_nonneg (u p)))
    have himg : (∑ k ∈ F, if k - p = 0 then (0 : ℝ) else cVecNorm (v (k - p))) =
        ∑ q ∈ F.image (fun k => k - p), if q = 0 then (0 : ℝ) else cVecNorm (v q) := by
      rw [Finset.sum_image]; intro k1 _ k2 _ h; exact sub_left_inj.mp h
    rw [himg]
    exact hv0.sum_le_tsum _ fun q _ => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]

/-- Convolution `𝒳⁰` bound for `ℬ(u, v)` when `u, v ∈ 𝒳¹(𝕋³)`:
`∑_{k ∈ F} ‖ℬ(u, v)_k‖₂ ≤ ‖u‖_{𝒳¹} ‖v‖_{𝒳⁰} + ‖u‖_{𝒳⁰} ‖v‖_{𝒳¹}` for every finite `F ⊂ ℤ³`. -/
private theorem torusConvectiveBilinear_finset_xZero_le {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u)
    (hu1 : TorusSummableXOne u) (hv1 : TorusSummableXOne v) (F : Finset Wavevector) :
    (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (torusConvectiveBilinear u v k)) ≤
      torusXOneNorm u * torusXZeroNorm v + torusXZeroNorm u * torusXOneNorm v := by
  have hu0 : TorusSummableXZero u := torusSummable_zero_of_one hu1
  have hv0 : TorusSummableXZero v := torusSummable_zero_of_one hv1
  have hu0_z : u 0 = 0 := hmz_u
  have hv0_z : v 0 = 0 := hmz_v
  set g : Wavevector → Wavevector → ℝ := fun k p =>
    if k = 0 then 0
    else (vecNorm (intToRealVec p) + vecNorm (intToRealVec (k - p))) *
      cVecNorm (u p) * cVecNorm (v (k - p))
  have hg_s : ∀ k : Wavevector, Summable (g k) := by
    intro k; dsimp [g]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
          (cVecNorm_nonneg _)) (cVecNorm_nonneg _))
        (fun p => ?_)
        ((hu1.mul_right (torusXZeroNorm v)).add (hu0.mul_right (torusXOneNorm v)))
      by_cases hp : p = 0
      · rw [hp, hu0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
      · simp only [hp, ↓reduceIte]
        have hle0 := cVecNorm_le_torusXZeroNorm hmz_v hv0 (k - p)
        have hle1 : vecNorm (intToRealVec (k - p)) * cVecNorm (v (k - p)) ≤ torusXOneNorm v := by
          by_cases hkp : k - p = 0
          · rw [hkp, hv0_z, (cVecNorm_eq_zero_iff 0).mpr rfl, mul_zero]
            exact torusXOneNorm_nonneg v
          · have hle := hv1.le_tsum (k - p) (fun q _ => by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)])
            simpa [torusXOneNorm, hkp] using hle
        have hexp : (vecNorm (intToRealVec p) + vecNorm (intToRealVec (k - p))) *
            cVecNorm (u p) * cVecNorm (v (k - p)) =
            (vecNorm (intToRealVec p) * cVecNorm (u p)) * cVecNorm (v (k - p)) +
            cVecNorm (u p) * (vecNorm (intToRealVec (k - p)) * cVecNorm (v (k - p))) := by ring
        rw [hexp]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hle0 (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)))
          (mul_le_mul_of_nonneg_left hle1 (cVecNorm_nonneg _))
  have hstep1 : (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (torusConvectiveBilinear u v k)) ≤
      ∑ k ∈ F, ∑' p : Wavevector, g k p := by
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp [g]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      refine (torusConvectiveBilinear_mode_norm_le hmz_u hmz_v hdiv_u hu0 hv0 k).trans ?_
      have hprod_s : Summable fun p : Wavevector => cVecNorm (u p) * cVecNorm (v (k - p)) := by
        refine Summable.of_nonneg_of_le
          (fun p => mul_nonneg (cVecNorm_nonneg _) (cVecNorm_nonneg _)) (fun p => ?_)
          (hu0.mul_right (torusXZeroNorm v))
        by_cases hp : p = 0
        · rw [hp, hu0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
        · simp only [hp, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (cVecNorm_le_torusXZeroNorm hmz_v hv0 (k - p))
            (cVecNorm_nonneg _)
      rw [← tsum_mul_left]
      have hg_k : Summable fun p : Wavevector =>
          (vecNorm (intToRealVec p) + vecNorm (intToRealVec (k - p))) *
            cVecNorm (u p) * cVecNorm (v (k - p)) := by
        simpa [g, hk] using hg_s k
      refine (hprod_s.mul_left (vecNorm (intToRealVec k))).tsum_le_tsum (fun p => ?_) hg_k
      have htri : vecNorm (intToRealVec k) ≤
          vecNorm (intToRealVec p) + vecNorm (intToRealVec (k - p)) := by
        have hk_eq : intToRealVec k = intToRealVec p + intToRealVec (k - p) := by
          rw [← intToRealVec_add]; congr 1; abel
        rw [hk_eq]; exact vecNorm_add_le _ _
      calc vecNorm (intToRealVec k) * (cVecNorm (u p) * cVecNorm (v (k - p)))
          = vecNorm (intToRealVec k) * cVecNorm (u p) * cVecNorm (v (k - p)) := by ring
        _ ≤ (vecNorm (intToRealVec p) + vecNorm (intToRealVec (k - p))) *
              cVecNorm (u p) * cVecNorm (v (k - p)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htri (cVecNorm_nonneg _)) (cVecNorm_nonneg _)
  rw [← Summable.tsum_finsetSum (fun k _ => hg_s k)] at hstep1
  refine hstep1.trans ?_
  have houter_s : Summable fun p : Wavevector =>
      (if p = 0 then (0 : ℝ) else vecNorm (intToRealVec p) * cVecNorm (u p)) * torusXZeroNorm v +
      (if p = 0 then (0 : ℝ) else cVecNorm (u p)) * torusXOneNorm v :=
    (hu1.mul_right (torusXZeroNorm v)).add (hu0.mul_right (torusXOneNorm v))
  have houter_eq : (∑' p : Wavevector,
      ((if p = 0 then (0 : ℝ) else vecNorm (intToRealVec p) * cVecNorm (u p)) * torusXZeroNorm v +
        (if p = 0 then (0 : ℝ) else cVecNorm (u p)) * torusXOneNorm v)) =
      torusXOneNorm u * torusXZeroNorm v + torusXZeroNorm u * torusXOneNorm v := by
    rw [(hu1.mul_right (torusXZeroNorm v)).tsum_add (hu0.mul_right (torusXOneNorm v)),
      tsum_mul_right, tsum_mul_right]
    rfl
  rw [← houter_eq]
  refine (summable_sum (s := F) fun k _ => hg_s k).tsum_le_tsum (fun p => ?_) houter_s
  by_cases hp : p = 0
  · subst hp
    have : ∀ k ∈ F, g k 0 = 0 := fun k _ => by
      dsimp [g]; rw [hu0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
    simp [Finset.sum_eq_zero this]
  · simp only [hp, ↓reduceIte]
    have hpt_le : (∑ k ∈ F, g k p) ≤
        (vecNorm (intToRealVec p) * cVecNorm (u p)) *
          (∑ k ∈ F, if k - p = 0 then (0 : ℝ) else cVecNorm (v (k - p))) +
        cVecNorm (u p) *
          (∑ k ∈ F, if k - p = 0 then (0 : ℝ)
            else vecNorm (intToRealVec (k - p)) * cVecNorm (v (k - p))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [g]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
            (by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]))
          (mul_nonneg (cVecNorm_nonneg _)
            (by split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]))
      · simp only [hk, ↓reduceIte]
        by_cases hkp : k - p = 0
        · rw [hkp, hv0_z, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
        · simp only [hkp, ↓reduceIte]; ring_nf; exact le_rfl
    refine hpt_le.trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)))
      (mul_le_mul_of_nonneg_left ?_ (cVecNorm_nonneg _)))
    · have himg : (∑ k ∈ F, if k - p = 0 then (0 : ℝ) else cVecNorm (v (k - p))) =
          ∑ q ∈ F.image (fun k => k - p), if q = 0 then (0 : ℝ) else cVecNorm (v q) := by
        rw [Finset.sum_image]; intro k1 _ k2 _ h; exact sub_left_inj.mp h
      rw [himg]
      exact hv0.sum_le_tsum _ fun q _ => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]
    · have himg : (∑ k ∈ F, if k - p = 0 then (0 : ℝ)
          else vecNorm (intToRealVec (k - p)) * cVecNorm (v (k - p))) =
          ∑ q ∈ F.image (fun k => k - p), if q = 0 then (0 : ℝ)
            else vecNorm (intToRealVec q) * cVecNorm (v q) := by
        rw [Finset.sum_image]; intro k1 _ k2 _ h; exact sub_left_inj.mp h
      rw [himg]
      exact hv1.sum_le_tsum _ fun q _ => by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]

/-- Finite-set `𝒳⁻¹` Lipschitz estimate for `𝒩_{𝕋³}` on `𝒳⁰(𝕋³)`. -/
private theorem torusConvectiveNonlinearity_finset_sub_xMinusOne_le {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u) (hdiv_v : IsTorusDivergenceFree v)
    (hu0 : TorusSummableXZero u) (hv0 : TorusSummableXZero v) (F : Finset Wavevector) :
    (∑ k ∈ F, if k = 0 then (0 : ℝ)
      else cVecNorm ((torusConvectiveNonlinearity u - torusConvectiveNonlinearity v) k) /
        vecNorm (intToRealVec k)) ≤
      (torusXZeroNorm u + torusXZeroNorm v) * torusXZeroNorm (u - v) := by
  have hmz_sub : IsMeanZero (u - v) := by unfold IsMeanZero at *; simp [hmz_u, hmz_v]
  have hdiv_sub : IsTorusDivergenceFree (u - v) := by
    intro p
    have : realComplexDot (intToRealVec p) ((u - v) p) =
        realComplexDot (intToRealVec p) (u p) - realComplexDot (intToRealVec p) (v p) := by
      unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
    rw [this, hdiv_u p, hdiv_v p, sub_zero]
  have hsub0 : TorusSummableXZero (u - v) := torusSummableXZero_sub hu0 hv0
  rw [torusConvectiveNonlinearity_sub_eq hmz_u hmz_v hdiv_u hdiv_v hu0 hv0]
  have htri : (∑ k ∈ F, if k = 0 then (0 : ℝ)
      else cVecNorm ((torusConvectiveBilinear (u - v) u + torusConvectiveBilinear v (u - v)) k) /
        vecNorm (intToRealVec k)) ≤
      (∑ k ∈ F, if k = 0 then (0 : ℝ)
        else cVecNorm (torusConvectiveBilinear (u - v) u k) / vecNorm (intToRealVec k)) +
      (∑ k ∈ F, if k = 0 then (0 : ℝ)
        else cVecNorm (torusConvectiveBilinear v (u - v) k) / vecNorm (intToRealVec k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, Pi.add_apply, ← add_div]
      exact div_le_div_of_nonneg_right (cVecNorm_triangle _ _) (vecNorm_nonneg _)
  have h1 := torusConvectiveBilinear_finset_xMinusOne_le hmz_sub hmz_u hdiv_sub hsub0 hu0 F
  have h2 := torusConvectiveBilinear_finset_xMinusOne_le hmz_v hmz_sub hdiv_v hv0 hsub0 F
  linarith

/-- Finite-set `𝒳⁰` Lipschitz estimate for `𝒩_{𝕋³}` on `𝒳¹(𝕋³)`. -/
private theorem torusConvectiveNonlinearity_finset_sub_xZero_le {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u) (hdiv_v : IsTorusDivergenceFree v)
    (hu1 : TorusSummableXOne u) (hv1 : TorusSummableXOne v) (F : Finset Wavevector) :
    (∑ k ∈ F, if k = 0 then (0 : ℝ)
      else cVecNorm ((torusConvectiveNonlinearity u - torusConvectiveNonlinearity v) k)) ≤
      (torusXZeroNorm u + torusXZeroNorm v) * torusXOneNorm (u - v) +
        (torusXOneNorm u + torusXOneNorm v) * torusXZeroNorm (u - v) := by
  have hu0 : TorusSummableXZero u := torusSummable_zero_of_one hu1
  have hv0 : TorusSummableXZero v := torusSummable_zero_of_one hv1
  have hmz_sub : IsMeanZero (u - v) := by unfold IsMeanZero at *; simp [hmz_u, hmz_v]
  have hdiv_sub : IsTorusDivergenceFree (u - v) := by
    intro p
    have : realComplexDot (intToRealVec p) ((u - v) p) =
        realComplexDot (intToRealVec p) (u p) - realComplexDot (intToRealVec p) (v p) := by
      unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
    rw [this, hdiv_u p, hdiv_v p, sub_zero]
  have hsub1 : TorusSummableXOne (u - v) := torusSummableXOne_sub hu1 hv1
  rw [torusConvectiveNonlinearity_sub_eq hmz_u hmz_v hdiv_u hdiv_v hu0 hv0]
  have htri : (∑ k ∈ F, if k = 0 then (0 : ℝ)
      else cVecNorm ((torusConvectiveBilinear (u - v) u + torusConvectiveBilinear v (u - v)) k)) ≤
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (torusConvectiveBilinear (u - v) u k)) +
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (torusConvectiveBilinear v (u - v) k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, Pi.add_apply]; exact cVecNorm_triangle _ _
  have h1 := torusConvectiveBilinear_finset_xZero_le hmz_sub hmz_u hdiv_sub hsub1 hu1 F
  have h2 := torusConvectiveBilinear_finset_xZero_le hmz_v hmz_sub hdiv_v hv1 hsub1 F
  linarith

/-- Modewise Lipschitz continuity of `𝒩_{𝕋³}` on `𝒳⁰(𝕋³)`:
`‖𝒩(u)_k - 𝒩(v)_k‖₂ ≤ |k| (‖u‖_{𝒳⁰} + ‖v‖_{𝒳⁰}) ‖u - v‖_{𝒳⁰}`. -/
private theorem torusConvectiveNonlinearity_mode_sub_le {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u) (hdiv_v : IsTorusDivergenceFree v)
    (hu0 : TorusSummableXZero u) (hv0 : TorusSummableXZero v) (k : Wavevector) :
    cVecNorm ((torusConvectiveNonlinearity u - torusConvectiveNonlinearity v) k) ≤
      vecNorm (intToRealVec k) *
        ((torusXZeroNorm u + torusXZeroNorm v) * torusXZeroNorm (u - v)) := by
  by_cases hk : k = 0
  · subst hk
    simp [torusConvectiveNonlinearity, torusConvectiveBilinear, intToRealVec_zero,
      (cVecNorm_eq_zero_iff 0).mpr rfl, (vecNorm_eq_zero_iff 0).mpr rfl]
  · have hfin := torusConvectiveNonlinearity_finset_sub_xMinusOne_le
      hmz_u hmz_v hdiv_u hdiv_v hu0 hv0 ({k} : Finset Wavevector)
    simp only [Finset.sum_singleton, hk, ↓reduceIte] at hfin
    have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
    have hkn_pos : 0 < vecNorm (intToRealVec k) := (vecNorm_pos_iff _).mpr hkR
    rwa [div_le_iff₀ hkn_pos, mul_comm] at hfin


/-! ## Interval-Integral Vector Norm, Continuity Transfer, and `ε`-Shift Heat-Kernel Bounds -/

private theorem continuousOn_cVecNorm {S : Set ℝ} {f : ℝ → Vec3C}
    (hf : ∀ j : Fin 3, ContinuousOn (fun s => f s j) S) :
    ContinuousOn (fun s => cVecNorm (f s)) S := by
  have hsq : ContinuousOn (fun s => cVecNormSq (f s)) S := by
    have hfun : (fun s => cVecNormSq (f s)) =
        fun s => Complex.normSq (f s 0) + Complex.normSq (f s 1) + Complex.normSq (f s 2) := by
      ext s; unfold cVecNormSq; simp [Fin.sum_univ_three, add_assoc]
    rw [hfun]
    exact ((Complex.continuous_normSq.comp_continuousOn (hf 0)).add
      (Complex.continuous_normSq.comp_continuousOn (hf 1))).add
      (Complex.continuous_normSq.comp_continuousOn (hf 2))
  exact Real.continuous_sqrt.comp_continuousOn hsq

private theorem cVecNorm_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → Vec3C}
    (hf : ∀ j : Fin 3, ContinuousOn (fun s => f s j) (Icc a b)) :
    cVecNorm (fun j => ∫ s in a..b, f s j) ≤ ∫ s in a..b, cVecNorm (f s) := by
  set V : Vec3C := fun j => ∫ s in a..b, f s j
  by_cases hV0 : cVecNorm V = 0
  · rw [hV0]
    exact intervalIntegral.integral_nonneg hab fun s _ => cVecNorm_nonneg (f s)
  · have hV_pos : 0 < cVecNorm V := lt_of_le_of_ne (cVecNorm_nonneg V) (Ne.symm hV0)
    have hre_cont : ∀ j : Fin 3, ContinuousOn (fun s => (f s j).re) (Icc a b) := fun j =>
      Complex.continuous_re.comp_continuousOn (hf j)
    have him_cont : ∀ j : Fin 3, ContinuousOn (fun s => (f s j).im) (Icc a b) := fun j =>
      Complex.continuous_im.comp_continuousOn (hf j)
    have hre_eq : ∀ j : Fin 3, (V j).re = ∫ s in a..b, (f s j).re := fun j =>
      (Complex.reCLM.intervalIntegral_comp_comm ((hf j).intervalIntegrable_of_Icc hab)).symm
    have him_eq : ∀ j : Fin 3, (V j).im = ∫ s in a..b, (f s j).im := fun j =>
      (Complex.imCLM.intervalIntegral_comp_comm ((hf j).intervalIntegrable_of_Icc hab)).symm
    have hterm_int : ∀ j : Fin 3,
        IntervalIntegrable (fun s => (f s j).re * (V j).re + (f s j).im * (V j).im) volume a b :=
      fun j => (((hre_cont j).mul continuousOn_const).add
        ((him_cont j).mul continuousOn_const)).intervalIntegrable_of_Icc hab
    have hterm : ∀ j : Fin 3, Complex.normSq (V j) =
        ∫ s in a..b, ((f s j).re * (V j).re + (f s j).im * (V j).im) := by
      intro j
      have hns : Complex.normSq (V j) =
          (∫ s in a..b, (f s j).re) * (V j).re + (∫ s in a..b, (f s j).im) * (V j).im := by
        rw [Complex.normSq_apply]
        exact congrArg₂ (· + ·) (congrArg (· * (V j).re) (hre_eq j))
          (congrArg (· * (V j).im) (him_eq j))
      have h1_int : IntervalIntegrable (fun s => (f s j).re * (V j).re) volume a b :=
        ((hre_cont j).mul continuousOn_const).intervalIntegrable_of_Icc hab
      have h2_int : IntervalIntegrable (fun s => (f s j).im * (V j).im) volume a b :=
        ((him_cont j).mul continuousOn_const).intervalIntegrable_of_Icc hab
      rw [hns, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_add h1_int h2_int]
    have hV_sq : cVecNorm V ^ 2 =
        ∫ s in a..b, ∑ j : Fin 3, ((f s j).re * (V j).re + (f s j).im * (V j).im) := by
      rw [cVecNorm_sq]; unfold cVecNormSq
      simp only [Fin.sum_univ_three]
      rw [hterm 0, hterm 1, hterm 2,
        ← intervalIntegral.integral_add (hterm_int 0) (hterm_int 1),
        ← intervalIntegral.integral_add ((hterm_int 0).add (hterm_int 1)) (hterm_int 2)]
    have hpt : ∀ s ∈ Icc a b,
        ∑ j : Fin 3, ((f s j).re * (V j).re + (f s j).im * (V j).im) ≤
        cVecNorm (f s) * cVecNorm V := by
      intro s _
      have heq : ∑ j : Fin 3, ((f s j).re * (V j).re + (f s j).im * (V j).im) =
          (cHermDot (f s) V).re := by
        unfold cHermDot
        simp [Fin.sum_univ_three, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [heq]; exact (Complex.re_le_norm _).trans (cHermDot_norm_le (f s) V)
    have hlhs_int : IntervalIntegrable
        (fun s => ∑ j : Fin 3, ((f s j).re * (V j).re + (f s j).im * (V j).im)) volume a b := by
      have : (fun s => ∑ j : Fin 3, ((f s j).re * (V j).re + (f s j).im * (V j).im)) =
          fun s => ((f s 0).re * (V 0).re + (f s 0).im * (V 0).im) +
            ((f s 1).re * (V 1).re + (f s 1).im * (V 1).im) +
            ((f s 2).re * (V 2).re + (f s 2).im * (V 2).im) := by
        ext s; simp [Fin.sum_univ_three, add_assoc]
      rw [this]; exact ((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)
    have hrhs_int : IntervalIntegrable (fun s => cVecNorm (f s) * cVecNorm V) volume a b :=
      ((continuousOn_cVecNorm hf).mul continuousOn_const).intervalIntegrable_of_Icc hab
    have hle_sq : cVecNorm V ^ 2 ≤ (∫ s in a..b, cVecNorm (f s)) * cVecNorm V := by
      rw [hV_sq, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hab hlhs_int hrhs_int hpt
    rw [sq] at hle_sq
    exact le_of_mul_le_mul_right hle_sq hV_pos

private theorem isContinuousInXZeroOn_of_xOne {S : Set ℝ} {u : ℝ → TorusVelocity}
    (hu1 : ∀ t ∈ S, TorusSummableXOne (u t))
    (hcont1 : IsContinuousInXOneOn S u) :
    IsContinuousInXZeroOn S u := by
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hcont1 t ht ε hε
  refine ⟨δ, hδ, fun t' ht' hdist => ?_⟩
  exact (torusXZeroNorm_le_torusXOneNorm
    (torusSummableXOne_sub (hu1 t' ht') (hu1 t ht))).trans_lt (h t' ht' hdist)

private theorem isContinuousInXZeroOn_mono {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂)
    {u : ℝ → TorusVelocity} (hc : IsContinuousInXZeroOn S₂ u) :
    IsContinuousInXZeroOn S₁ u := by
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hc t (hsub ht) ε hε
  exact ⟨δ, hδ, fun t' ht' hd => h t' (hsub ht') hd⟩

private theorem isContinuousInXOneOn_mono {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂)
    {u : ℝ → TorusVelocity} (hc : IsContinuousInXOneOn S₂ u) :
    IsContinuousInXOneOn S₁ u := by
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hc t (hsub ht) ε hε
  exact ⟨δ, hδ, fun t' ht' hd => h t' (hsub ht') hd⟩

private theorem continuousOn_torusXZeroNorm {S : Set ℝ} {u : ℝ → TorusVelocity}
    (hu0 : ∀ t ∈ S, TorusSummableXZero (u t))
    (hc : IsContinuousInXZeroOn S u) :
    ContinuousOn (fun t => torusXZeroNorm (u t)) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hc t ht ε hε
  refine ⟨δ, hδ, fun t' ht' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (torusXZeroNorm_abs_sub_le (hu0 t' ht') (hu0 t ht)).trans_lt (h t' ht' hdist)

private theorem continuousOn_torusXOneNorm {S : Set ℝ} {u : ℝ → TorusVelocity}
    (hu1 : ∀ t ∈ S, TorusSummableXOne (u t))
    (hc : IsContinuousInXOneOn S u) :
    ContinuousOn (fun t => torusXOneNorm (u t)) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hc t ht ε hε
  refine ⟨δ, hδ, fun t' ht' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (torusXOneNorm_abs_sub_le (hu1 t' ht') (hu1 t ht)).trans_lt (h t' ht' hdist)

private theorem continuousOn_torusXMinusOneNorm {S : Set ℝ} {u : ℝ → TorusVelocity}
    (hu0 : ∀ t ∈ S, TorusSummableXZero (u t))
    (hc : IsContinuousInXZeroOn S u) :
    ContinuousOn (fun t => torusXMinusOneNorm (u t)) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hc t ht ε hε
  refine ⟨δ, hδ, fun t' ht' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : torusXMinusOneNorm (u t') ≤
      torusXMinusOneNorm (u t' - u t) + torusXMinusOneNorm (u t) := by
    have hsub := torusSummable_minusOne_of_zero (torusSummableXZero_sub (hu0 t' ht') (hu0 t ht))
    have ht_m1 := torusSummable_minusOne_of_zero (hu0 t ht)
    have ht'_m1 := torusSummable_minusOne_of_zero (hu0 t' ht')
    unfold torusXMinusOneNorm
    rw [← hsub.tsum_add ht_m1]
    refine ht'_m1.tsum_le_tsum (fun k => ?_) (hsub.add ht_m1)
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, ← add_div]
      have : u t' k = (u t' - u t) k + u t k := by simp
      conv_lhs => rw [this]
      exact div_le_div_of_nonneg_right (cVecNorm_triangle _ _) (vecNorm_nonneg _)
  have h2 : torusXMinusOneNorm (u t) ≤
      torusXMinusOneNorm (u t' - u t) + torusXMinusOneNorm (u t') := by
    have hsub := torusSummable_minusOne_of_zero (torusSummableXZero_sub (hu0 t' ht') (hu0 t ht))
    have ht_m1 := torusSummable_minusOne_of_zero (hu0 t ht)
    have ht'_m1 := torusSummable_minusOne_of_zero (hu0 t' ht')
    unfold torusXMinusOneNorm
    rw [← hsub.tsum_add ht'_m1]
    refine ht_m1.tsum_le_tsum (fun k => ?_) (hsub.add ht'_m1)
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, ← add_div]
      have : u t k = -(u t' - u t) k + u t' k := by simp
      conv_lhs => rw [this]
      have htri := cVecNorm_triangle (-(u t' - u t) k) (u t' k)
      rw [cVecNorm_neg] at htri
      exact div_le_div_of_nonneg_right htri (vecNorm_nonneg _)
  have habs : |torusXMinusOneNorm (u t') - torusXMinusOneNorm (u t)| ≤
      torusXMinusOneNorm (u t' - u t) := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (habs.trans (torusXMinusOneNorm_le_torusXZeroNorm
    (torusSummableXZero_sub (hu0 t' ht') (hu0 t ht)))).trans_lt (h t' ht' hdist)

private theorem continuousOn_mode_of_xZero {S : Set ℝ} {u : ℝ → TorusVelocity}
    (hmz : ∀ t ∈ S, IsMeanZero (u t))
    (hu0 : ∀ t ∈ S, TorusSummableXZero (u t))
    (hc : IsContinuousInXZeroOn S u) (k : Wavevector) (j : Fin 3) :
    ContinuousOn (fun t => u t k j) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, h⟩ := hc t ht ε hε
  refine ⟨δ, hδ, fun t' ht' hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  rw [dist_eq_norm]
  have hmz_sub : IsMeanZero (u t' - u t) := by
    change u t' 0 - u t 0 = 0; rw [hmz t' ht', hmz t ht, sub_self]
  have hle : ‖u t' k j - u t k j‖ ≤ torusXZeroNorm (u t' - u t) :=
    (coord_norm_le_cVecNorm ((u t' - u t) k) j).trans
      (cVecNorm_le_torusXZeroNorm hmz_sub (torusSummableXZero_sub (hu0 t' ht') (hu0 t ht)) k)
  exact hle.trans_lt (h t' ht' hdist)

private theorem exists_xZero_sup_on_Icc {a b : ℝ} (hab : a ≤ b) {u : ℝ → TorusVelocity}
    (hu0 : ∀ t ∈ Icc a b, TorusSummableXZero (u t))
    (hc : IsContinuousInXZeroOn (Icc a b) u) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc a b, torusXZeroNorm (u t) ≤ M := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨t_max, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_torusXZeroNorm hu0 hc)
  refine ⟨torusXZeroNorm (u t_max) + 1, ?_, fun t ht => ?_⟩
  · linarith [torusXZeroNorm_nonneg (u t_max)]
  · linarith [isMaxOn_iff.mp hmax t ht]

private theorem continuousOn_nonlinearity_mode_of_xZero {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → TorusVelocity}
    (hmz : ∀ t ∈ Icc a b, IsMeanZero (u t))
    (hdiv : ∀ t ∈ Icc a b, IsTorusDivergenceFree (u t))
    (hu0 : ∀ t ∈ Icc a b, TorusSummableXZero (u t))
    (hc : IsContinuousInXZeroOn (Icc a b) u)
    (k : Wavevector) (j : Fin 3) :
    ContinuousOn (fun s => torusConvectiveNonlinearity (u s) k j) (Icc a b) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_xZero_sup_on_Icc hab hu0 hc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  set L : ℝ := 1 + vecNorm (intToRealVec k) * (2 * M)
  have hL_pos : 0 < L := by
    dsimp [L]
    have hnn : 0 ≤ vecNorm (intToRealVec k) * (2 * M) :=
      mul_nonneg (vecNorm_nonneg _) (by positivity)
    linarith
  obtain ⟨δ, hδ, h⟩ := hc t ht (ε / L) (div_pos hε hL_pos)
  refine ⟨δ, hδ, fun t' ht' hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  rw [dist_eq_norm]
  have hcoord : ‖torusConvectiveNonlinearity (u t') k j -
      torusConvectiveNonlinearity (u t) k j‖ ≤
      cVecNorm ((torusConvectiveNonlinearity (u t') - torusConvectiveNonlinearity (u t)) k) :=
    coord_norm_le_cVecNorm
      ((torusConvectiveNonlinearity (u t') - torusConvectiveNonlinearity (u t)) k) j
  have hmode := torusConvectiveNonlinearity_mode_sub_le
    (hmz t' ht') (hmz t ht) (hdiv t' ht') (hdiv t ht) (hu0 t' ht') (hu0 t ht) k
  have hsum_le : torusXZeroNorm (u t') + torusXZeroNorm (u t) ≤ 2 * M := by
    linarith [hM t' ht', hM t ht]
  have hstep : cVecNorm ((torusConvectiveNonlinearity (u t') -
      torusConvectiveNonlinearity (u t)) k) ≤
      L * torusXZeroNorm (u t' - u t) := by
    refine hmode.trans ?_
    calc vecNorm (intToRealVec k) *
          ((torusXZeroNorm (u t') + torusXZeroNorm (u t)) * torusXZeroNorm (u t' - u t))
        ≤ vecNorm (intToRealVec k) * ((2 * M) * torusXZeroNorm (u t' - u t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum_le (torusXZeroNorm_nonneg _)) (vecNorm_nonneg _)
      _ ≤ L * torusXZeroNorm (u t' - u t) := by
          dsimp [L]
          have hnn := torusXZeroNorm_nonneg (u t' - u t)
          linarith
  calc ‖torusConvectiveNonlinearity (u t') k j - torusConvectiveNonlinearity (u t) k j‖
      ≤ L * torusXZeroNorm (u t' - u t) := hcoord.trans hstep
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (h t' ht' hdist) hL_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hL_pos)

/-- Pointwise heat-smoothing bound `r e^{-μ r² τ} ≤ 1 / (2 √(μ τ))` for `μ, τ > 0` and `r ≥ 0`. -/
private theorem mode_heat_le_inv_two_sqrt {μ τ r : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (_hr : 0 ≤ r) :
    r * Real.exp (-μ * r ^ 2 * τ) ≤ 1 / (2 * Real.sqrt (μ * τ)) := by
  have hμτ_pos : 0 < μ * τ := mul_pos hμ hτ
  have hs_pos : 0 < Real.sqrt (μ * τ) := Real.sqrt_pos.mpr hμτ_pos
  have hexp_pos : 0 < Real.exp (μ * r ^ 2 * τ) := Real.exp_pos _
  have hsq : 2 * Real.sqrt (μ * τ) * r ≤ 1 + μ * r ^ 2 * τ := by
    have h0 : 0 ≤ (1 - Real.sqrt (μ * τ) * r) ^ 2 := sq_nonneg _
    have hexp_sq : (1 - Real.sqrt (μ * τ) * r) ^ 2 =
        1 - 2 * Real.sqrt (μ * τ) * r + (Real.sqrt (μ * τ)) ^ 2 * r ^ 2 := by ring
    rw [hexp_sq, Real.sq_sqrt (le_of_lt hμτ_pos)] at h0
    linarith
  have hexp_ge : 1 + μ * r ^ 2 * τ ≤ Real.exp (μ * r ^ 2 * τ) := by
    linarith [Real.add_one_le_exp (μ * r ^ 2 * τ)]
  have hprod : 2 * Real.sqrt (μ * τ) * r ≤ Real.exp (μ * r ^ 2 * τ) := hsq.trans hexp_ge
  have hneg : Real.exp (-μ * r ^ 2 * τ) = (Real.exp (μ * r ^ 2 * τ))⁻¹ := by
    have : -μ * r ^ 2 * τ = -(μ * r ^ 2 * τ) := by ring
    rw [this, Real.exp_neg]
  rw [hneg, div_eq_mul_inv]
  have hdiv : r * (Real.exp (μ * r ^ 2 * τ))⁻¹ ≤ (2 * Real.sqrt (μ * τ))⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hexp_pos (by positivity)]
    linarith
  simpa using hdiv

/-- **Uniform `ε`-Shift Heat-Kernel Majorant Lemma**:
For any finite wavevector set `F ⊂ ℤ³`, `μ > 0`, and `t₁ ≤ t₂`, there exists a nonnegative
continuous majorant `φ : ℝ → ℝ` on `[t₁, t₂]` (depending on `F`) that bounds
`|k| e^{-μ |k|² (t₂ - s)} ≤ φ(s)` uniformly for all `k ∈ F` and `s ∈ [t₁, t₂]` while satisfying
the `F`-independent integral bound `∫_{t₁}^{t₂} φ(s) ds ≤ 2 √((t₂ - t₁) / μ)`. -/
private theorem exists_uniform_finset_heat_majorant {μ t₁ t₂ : ℝ} (hμ : 0 < μ) (ht : t₁ ≤ t₂)
    (F : Finset Wavevector) :
    ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Icc t₁ t₂) ∧
      (∀ s ∈ Icc t₁ t₂, 0 ≤ φ s) ∧
      (∀ k ∈ F, ∀ s ∈ Icc t₁ t₂,
        vecNorm (intToRealVec k) *
          Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) ≤ φ s) ∧
      ∫ s in t₁..t₂, φ s ≤ 2 * Real.sqrt ((t₂ - t₁) / μ) := by
  set K : ℝ := 1 + ∑ k ∈ F, vecNorm (intToRealVec k)
  have hK_ge1 : 1 ≤ K := by
    dsimp [K]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ F) => vecNorm_nonneg (intToRealVec k))]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε : ℝ := Real.log 2 / (μ * K ^ 2)
  have hε_pos : 0 < ε := div_pos hlog2_pos (by positivity)
  set φ : ℝ → ℝ := fun s => 1 / Real.sqrt (μ * (t₂ - s + ε))
  have harg_pos : ∀ s ∈ Icc t₁ t₂, 0 < t₂ - s + ε := fun s hs => by linarith [hs.2]
  have hφ_cont : ContinuousOn φ (Icc t₁ t₂) := by
    dsimp [φ]
    have hlin : ContinuousOn (fun s : ℝ => μ * (t₂ - s + ε)) (Icc t₁ t₂) :=
      continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
    exact continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hlin) fun s hs =>
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hμ (harg_pos s hs)))
  have hφ_nn : ∀ s ∈ Icc t₁ t₂, 0 ≤ φ s := fun s hs => by
    dsimp [φ]; positivity
  have hφ_dom : ∀ k ∈ F, ∀ s ∈ Icc t₁ t₂,
      vecNorm (intToRealVec k) *
        Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) ≤ φ s := by
    intro k hk s hs
    have hk_le_K : vecNorm (intToRealVec k) ≤ K := by
      have h1 : vecNorm (intToRealVec k) ≤ ∑ q ∈ F, vecNorm (intToRealVec q) :=
        Finset.single_le_sum (fun q _ => vecNorm_nonneg (intToRealVec q)) hk
      dsimp [K]; linarith
    have hk_sq_le : vecNormSq (intToRealVec k) ≤ K ^ 2 := by
      rw [← vecNorm_sq]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) hk_le_K 2
    have hexp_ε : Real.exp (μ * vecNormSq (intToRealVec k) * ε) ≤ 2 := by
      have hle_log : μ * vecNormSq (intToRealVec k) * ε ≤ Real.log 2 := by
        calc μ * vecNormSq (intToRealVec k) * ε
            ≤ μ * K ^ 2 * ε :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk_sq_le (le_of_lt hμ)) (le_of_lt hε_pos)
          _ = Real.log 2 := by
              dsimp [ε]; field_simp [ne_of_gt hμ, ne_of_gt hK_pos]
      calc Real.exp (μ * vecNormSq (intToRealVec k) * ε)
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hle_log
        _ = 2 := Real.exp_log (by norm_num)
    have hsplit : Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) =
        Real.exp (μ * vecNormSq (intToRealVec k) * ε) *
          Real.exp (-μ * vecNorm (intToRealVec k) ^ 2 * (t₂ - s + ε)) := by
      rw [← Real.exp_add, vecNorm_sq]
      congr 1; ring
    rw [hsplit]
    calc vecNorm (intToRealVec k) *
          (Real.exp (μ * vecNormSq (intToRealVec k) * ε) *
            Real.exp (-μ * vecNorm (intToRealVec k) ^ 2 * (t₂ - s + ε)))
        = Real.exp (μ * vecNormSq (intToRealVec k) * ε) *
            (vecNorm (intToRealVec k) *
              Real.exp (-μ * vecNorm (intToRealVec k) ^ 2 * (t₂ - s + ε))) := by ring
      _ ≤ 2 * (1 / (2 * Real.sqrt (μ * (t₂ - s + ε)))) :=
          mul_le_mul hexp_ε
            (mode_heat_le_inv_two_sqrt hμ (harg_pos s hs) (vecNorm_nonneg _))
            (mul_nonneg (vecNorm_nonneg _) (le_of_lt (Real.exp_pos _)))
            (by norm_num)
      _ = φ s := by
          dsimp [φ]
          have hne : Real.sqrt (μ * (t₂ - s + ε)) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (mul_pos hμ (harg_pos s hs)))
          field_simp [hne]
  -- Evaluate ∫_{t₁}^{t₂} φ(s) ds via 1D FTC
  set G : ℝ → ℝ := fun s => -(2 / Real.sqrt μ) * Real.sqrt (t₂ - s + ε)
  have hG_deriv : ∀ s ∈ Set.uIcc t₁ t₂, HasDerivAt G (φ s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hpos : 0 < t₂ - s + ε := harg_pos s hs
    have hd_lin : HasDerivAt (fun x : ℝ => t₂ - x + ε) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub t₂).add_const ε
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (t₂ - x + ε))
        ((1 / (2 * Real.sqrt (t₂ - s + ε))) * (-1)) s :=
      (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp s hd_lin
    have hd_G := hd_sqrt.const_mul (-(2 / Real.sqrt μ))
    convert hd_G using 1
    dsimp [φ]
    rw [Real.sqrt_mul (le_of_lt hμ)]
    have hsμ_ne : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hμ)
    have hsτ_ne : Real.sqrt (t₂ - s + ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hsμ_ne, hsτ_ne]
  have hint_val : ∫ s in t₁..t₂, φ s =
      (2 / Real.sqrt μ) * (Real.sqrt (t₂ - t₁ + ε) - Real.sqrt ε) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hφ_cont.intervalIntegrable_of_Icc ht)]
    dsimp [G]
    have h0 : t₂ - t₂ + ε = ε := by ring
    rw [h0]; ring
  have hsqrt_sub : Real.sqrt (t₂ - t₁ + ε) - Real.sqrt ε ≤ Real.sqrt (t₂ - t₁) := by
    have hdt_nn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht
    have hsq_le : t₂ - t₁ + ε ≤ (Real.sqrt (t₂ - t₁) + Real.sqrt ε) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hdt_nn, Real.sq_sqrt (le_of_lt hε_pos)]
      have hprod_nn : 0 ≤ 2 * Real.sqrt (t₂ - t₁) * Real.sqrt ε := by positivity
      linarith
    have hle := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity)] at hle
    linarith
  have hint_le : ∫ s in t₁..t₂, φ s ≤ 2 * Real.sqrt ((t₂ - t₁) / μ) := by
    rw [hint_val, Real.sqrt_div (sub_nonneg.mpr ht) μ]
    calc (2 / Real.sqrt μ) * (Real.sqrt (t₂ - t₁ + ε) - Real.sqrt ε)
        ≤ (2 / Real.sqrt μ) * Real.sqrt (t₂ - t₁) :=
          mul_le_mul_of_nonneg_left hsqrt_sub (by positivity)
      _ = 2 * (Real.sqrt (t₂ - t₁) / Real.sqrt μ) := by ring
  exact ⟨φ, hφ_cont, hφ_nn, hφ_dom, hint_le⟩

/-! ## Semigroup Duhamel Shift Identity and Uniqueness in `C([0, T]; 𝒳⁰(𝕋³))` -/

/-- Semigroup shift identity for any mode trajectory defined by the Duhamel variation-of-constants
formula on `[0, t₂]`. -/
private theorem duhamel_shift_identity {t₁ t₂ c : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    {w₀_kj : ℂ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 t₂))
    {w₁ w₂ : ℂ}
    (hw₁ : w₁ = ((Real.exp (c * t₁) : ℝ) : ℂ) * w₀_kj +
      ∫ s in (0 : ℝ)..t₁, ((Real.exp (c * (t₁ - s)) : ℝ) : ℂ) * f s)
    (hw₂ : w₂ = ((Real.exp (c * t₂) : ℝ) : ℂ) * w₀_kj +
      ∫ s in (0 : ℝ)..t₂, ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ) * f s) :
    w₂ = ((Real.exp (c * (t₂ - t₁)) : ℝ) : ℂ) * w₁ +
      ∫ s in t₁..t₂, ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ) * f s := by
  have hg_cont : ContinuousOn
      (fun s : ℝ => ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ) * f s) (Icc 0 t₂) := by
    have hexp_c : Continuous (fun s : ℝ => ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact hexp_c.continuousOn.mul hf
  have hint_01 : IntervalIntegrable
      (fun s : ℝ => ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ) * f s) volume 0 t₁ :=
    (hg_cont.mono (Icc_subset_Icc_right ht)).intervalIntegrable_of_Icc ht₁
  have hint_12 : IntervalIntegrable
      (fun s : ℝ => ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ) * f s) volume t₁ t₂ :=
    (hg_cont.mono (Icc_subset_Icc_left ht₁)).intervalIntegrable_of_Icc ht
  rw [hw₂, ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
  have hexp_0 : Real.exp (c * t₂) = Real.exp (c * (t₂ - t₁)) * Real.exp (c * t₁) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcongr_01 : (∫ s in (0 : ℝ)..t₁, ((Real.exp (c * (t₂ - s)) : ℝ) : ℂ) * f s) =
      ((Real.exp (c * (t₂ - t₁)) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t₁, ((Real.exp (c * (t₁ - s)) : ℝ) : ℂ) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp_s : Real.exp (c * (t₂ - s)) =
        Real.exp (c * (t₂ - t₁)) * Real.exp (c * (t₁ - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_s, Complex.ofReal_mul]; ring
  rw [hexp_0, Complex.ofReal_mul, hcongr_01, hw₁]
  ring

/-- **Uniqueness of Mild Navier–Stokes Solutions in `C([0, T]; 𝒳⁰(𝕋³))`**:
Any two mild solutions on `[0, T]` (`T ≥ 0`, `μ > 0`) sharing the same initial velocity `u₀`
coincide identically at every `t ∈ [0, T]`. -/
theorem torus_navierStokes_mild_unique_on {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    {u₀ : TorusVelocity} {u v : ℝ → TorusVelocity}
    (hu : IsTorusNavierStokesMildSolutionOn μ T u₀ u)
    (hv : IsTorusNavierStokesMildSolutionOn μ T u₀ v) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = v t := by
  obtain ⟨hu_init, hu_reg, hu_cont, hu_duh⟩ := hu
  obtain ⟨hv_init, hv_reg, hv_cont, hv_duh⟩ := hv
  have hu0 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXZero (u t) := fun t ht => (hu_reg t ht).2.2.2
  have hv0 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXZero (v t) := fun t ht => (hv_reg t ht).2.2.2
  have hu_mz : ∀ t ∈ Icc (0 : ℝ) T, IsMeanZero (u t) := fun t ht => (hu_reg t ht).1
  have hv_mz : ∀ t ∈ Icc (0 : ℝ) T, IsMeanZero (v t) := fun t ht => (hv_reg t ht).1
  have hu_div : ∀ t ∈ Icc (0 : ℝ) T, IsTorusDivergenceFree (u t) := fun t ht => (hu_reg t ht).2.1
  have hv_div : ∀ t ∈ Icc (0 : ℝ) T, IsTorusDivergenceFree (v t) := fun t ht => (hv_reg t ht).2.1
  obtain ⟨Mu, hMu_pos, hMu⟩ := exists_xZero_sup_on_Icc hT hu0 hu_cont
  obtain ⟨Mv, hMv_pos, hMv⟩ := exists_xZero_sup_on_Icc hT hv0 hv_cont
  set M : ℝ := Mu + Mv
  have hM_pos : 0 < M := add_pos hMu_pos hMv_pos
  have hM_sum : ∀ s ∈ Icc (0 : ℝ) T, torusXZeroNorm (u s) + torusXZeroNorm (v s) ≤ M :=
    fun s hs => add_le_add (hMu s hs) (hMv s hs)
  set d : ℝ → ℝ := fun t => torusXZeroNorm (u t - v t)
  have hd_sub_cont : IsContinuousInXZeroOn (Icc (0 : ℝ) T) (fun t => u t - v t) := by
    intro t ht ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := hu_cont t ht (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hv_cont t ht (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t' ht' hdist => ?_⟩
    have hsplit : (u t' - v t') - (u t - v t) = (u t' - u t) + -(v t' - v t) := by
      ext k j; simp; ring
    rw [hsplit]
    have hle := torusXZeroNorm_add_le
      (torusSummableXZero_sub (hu0 t' ht') (hu0 t ht))
      (torusSummableXZero_neg (torusSummableXZero_sub (hv0 t' ht') (hv0 t ht)))
    rw [torusXZeroNorm_neg] at hle
    have hlt1 := h₁ t' ht' (lt_of_lt_of_le hdist (min_le_left _ _))
    have hlt2 := h₂ t' ht' (lt_of_lt_of_le hdist (min_le_right _ _))
    linarith
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) T) :=
    continuousOn_torusXZeroNorm
      (fun t ht => torusSummableXZero_sub (hu0 t ht) (hv0 t ht)) hd_sub_cont
  set δ : ℝ := μ / (16 * M ^ 2)
  have hδ_pos : 0 < δ := div_pos hμ (by positivity)
  have hsqrt_δ : 2 * M * Real.sqrt (δ / μ) = 1 / 2 := by
    have hdiv_eq : δ / μ = (1 / (4 * M)) ^ 2 := by
      dsimp [δ]; field_simp [ne_of_gt hμ, ne_of_gt hM_pos]; ring
    rw [hdiv_eq, Real.sqrt_sq (by positivity)]
    field_simp [ne_of_gt hM_pos]; ring
  have eq_of_d_zero : ∀ t ∈ Icc (0 : ℝ) T, d t = 0 → u t = v t := by
    intro t ht hd0
    ext k j
    have hmz_sub : IsMeanZero (u t - v t) := by
      change u t 0 - v t 0 = 0; rw [hu_mz t ht, hv_mz t ht, sub_self]
    have hcoord : ‖(u t - v t) k j‖ ≤ d t :=
      (coord_norm_le_cVecNorm _ j).trans
        (cVecNorm_le_torusXZeroNorm hmz_sub (torusSummableXZero_sub (hu0 t ht) (hv0 t ht)) k)
    rw [hd0] at hcoord
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hcoord)
  -- Induction across steps min T (n * δ)
  have hstep_ind : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (min T ((n : ℝ) * δ)), d t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      dsimp [d]
      rw [hu_init, hv_init, sub_self]
      unfold torusXZeroNorm
      simp [(cVecNorm_eq_zero_iff 0).mpr rfl]
    | succ n ih =>
      set t₁ : ℝ := min T ((n : ℝ) * δ)
      set t₂ : ℝ := min T (((n + 1 : ℕ) : ℝ) * δ)
      have ht₁_nn : 0 ≤ t₁ := le_min hT (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hδ_pos))
      have ht₁_le_t₂ : t₁ ≤ t₂ := min_le_min_left T
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (le_of_lt hδ_pos))
      have ht₂_le_T : t₂ ≤ T := min_le_left _ _
      have ht₁_mem : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁_nn, ht₁_le_t₂.trans ht₂_le_T⟩
      have hut₁_eq : u t₁ = v t₁ :=
        eq_of_d_zero t₁ ht₁_mem (ih t₁ ⟨ht₁_nn, le_rfl⟩)
      have hdiff_le_δ : t₂ - t₁ ≤ δ := by
        rcases le_total T ((n : ℝ) * δ) with hTn | hnT
        · have h1 : t₁ = T := min_eq_left hTn
          have h2 : t₂ = T :=
            min_eq_left (hTn.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_succ n) (le_of_lt hδ_pos)))
          rw [h1, h2, sub_self]; exact le_of_lt hδ_pos
        · have h1 : t₁ = (n : ℝ) * δ := min_eq_right hnT
          have h2 : t₂ ≤ ((n + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have hcast : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
          linarith
      -- Maximum of d on [t₁, t₂]
      have hsub_12 : Icc t₁ t₂ ⊆ Icc (0 : ℝ) T := fun s hs =>
        ⟨ht₁_nn.trans hs.1, hs.2.trans ht₂_le_T⟩
      obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht₁_le_t₂⟩ (hd_cont.mono hsub_12)
      set D_max : ℝ := d t_star
      have hD_nn : 0 ≤ D_max := torusXZeroNorm_nonneg _
      have ht_star_T : t_star ∈ Icc (0 : ℝ) T := hsub_12 ht_star_mem
      have ht₁_le_star : t₁ ≤ t_star := ht_star_mem.1
      have hstar_sub_le_δ : t_star - t₁ ≤ δ := by linarith [ht_star_mem.2]
      -- Bound ∑_{k ∈ F} ‖(u t_star - v t_star) k‖₂ ≤ (1 / 2) * D_max for every finite F
      have hfin_le : ∀ F : Finset Wavevector,
          (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm ((u t_star - v t_star) k)) ≤
            (1 / 2 : ℝ) * D_max := by
        intro F
        obtain ⟨φ, hφ_cont, hφ_nn, hφ_dom, hφ_int_le⟩ :=
          exists_uniform_finset_heat_majorant hμ ht₁_le_star F
        have hsub_0star : Icc (0 : ℝ) t_star ⊆ Icc (0 : ℝ) T :=
          Icc_subset_Icc_right ht_star_T.2
        have hsub_1star : Icc t₁ t_star ⊆ Icc (0 : ℝ) t_star :=
          Icc_subset_Icc_left ht₁_nn
        -- Modewise integral representation of (u t_star - v t_star) k
        have hmode_bound : ∀ k ∈ F,
            (if k = 0 then (0 : ℝ) else cVecNorm ((u t_star - v t_star) k)) ≤
              ∫ s in t₁..t_star,
                φ s * (if k = 0 then (0 : ℝ)
                  else cVecNorm ((torusConvectiveNonlinearity (u s) -
                    torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)) := by
          intro k hkF
          by_cases hk : k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
            have hfu_c : ∀ j : Fin 3,
                ContinuousOn (fun s => torusConvectiveNonlinearity (u s) k j) (Icc 0 t_star) :=
              fun j => (continuousOn_nonlinearity_mode_of_xZero hT hu_mz hu_div hu0 hu_cont k j).mono
                hsub_0star
            have hfv_c : ∀ j : Fin 3,
                ContinuousOn (fun s => torusConvectiveNonlinearity (v s) k j) (Icc 0 t_star) :=
              fun j => (continuousOn_nonlinearity_mode_of_xZero hT hv_mz hv_div hv0 hv_cont k j).mono
                hsub_0star
            have hdiff_eq : (u t_star - v t_star) k = fun j =>
                ∫ s in t₁..t_star,
                  ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                    (torusConvectiveNonlinearity (u s) k j -
                      torusConvectiveNonlinearity (v s) k j) := by
              ext j
              have hsh_u := duhamel_shift_identity (c := nlam) ht₁_nn ht₁_le_star (hfu_c j)
                (hu_duh t₁ ht₁_mem k j) (hu_duh t_star ht_star_T k j)
              have hsh_v := duhamel_shift_identity (c := nlam) ht₁_nn ht₁_le_star (hfv_c j)
                (hv_duh t₁ ht₁_mem k j) (hv_duh t_star ht_star_T k j)
              simp only [Pi.sub_apply]
              rw [hsh_u, hsh_v, hut₁_eq]
              have hint_u : IntervalIntegrable
                  (fun s => ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                    torusConvectiveNonlinearity (u s) k j) volume t₁ t_star := by
                have hexp_c : Continuous (fun s : ℝ =>
                    ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ)) :=
                  Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                    (continuous_const.mul (continuous_const.sub continuous_id)))
                exact (hexp_c.continuousOn.mul ((hfu_c j).mono hsub_1star)).intervalIntegrable_of_Icc
                  ht₁_le_star
              have hint_v : IntervalIntegrable
                  (fun s => ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                    torusConvectiveNonlinearity (v s) k j) volume t₁ t_star := by
                have hexp_c : Continuous (fun s : ℝ =>
                    ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ)) :=
                  Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                    (continuous_const.mul (continuous_const.sub continuous_id)))
                exact (hexp_c.continuousOn.mul ((hfv_c j).mono hsub_1star)).intervalIntegrable_of_Icc
                  ht₁_le_star
              have hsub_int := (intervalIntegral.integral_sub hint_u hint_v).symm
              have hcongr : (∫ s in t₁..t_star,
                  (((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                    torusConvectiveNonlinearity (u s) k j -
                  ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                    torusConvectiveNonlinearity (v s) k j)) =
                  ∫ s in t₁..t_star,
                    ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                      (torusConvectiveNonlinearity (u s) k j -
                        torusConvectiveNonlinearity (v s) k j) :=
                intervalIntegral.integral_congr fun s _ => by ring
              rw [← hcongr, ← hsub_int]; ring
            have hvec_cont : ∀ j : Fin 3, ContinuousOn
                (fun s => ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                  (torusConvectiveNonlinearity (u s) k j -
                    torusConvectiveNonlinearity (v s) k j)) (Icc t₁ t_star) := by
              intro j
              have hexp_c : Continuous (fun s : ℝ =>
                  ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                  (continuous_const.mul (continuous_const.sub continuous_id)))
              exact hexp_c.continuousOn.mul
                (((hfu_c j).sub (hfv_c j)).mono hsub_1star)
            rw [hdiff_eq]
            refine (cVecNorm_intervalIntegral_le ht₁_le_star hvec_cont).trans ?_
            have hdiff_nl_cont : ContinuousOn
                (fun s => cVecNorm ((torusConvectiveNonlinearity (u s) -
                  torusConvectiveNonlinearity (v s)) k)) (Icc t₁ t_star) :=
              continuousOn_cVecNorm fun j => ((hfu_c j).sub (hfv_c j)).mono hsub_1star
            have hlhs_int : IntervalIntegrable (fun s => cVecNorm (fun j =>
                ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                  (torusConvectiveNonlinearity (u s) k j -
                    torusConvectiveNonlinearity (v s) k j))) volume t₁ t_star :=
              (continuousOn_cVecNorm hvec_cont).intervalIntegrable_of_Icc ht₁_le_star
            have hrhs_int : IntervalIntegrable (fun s =>
                φ s * (cVecNorm ((torusConvectiveNonlinearity (u s) -
                  torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)))
                volume t₁ t_star :=
              (hφ_cont.mul (hdiff_nl_cont.div_const _)).intervalIntegrable_of_Icc ht₁_le_star
            refine intervalIntegral.integral_mono_on ht₁_le_star hlhs_int hrhs_int fun s hs => ?_
            have hsmul : cVecNorm (fun j =>
                ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                  (torusConvectiveNonlinearity (u s) k j -
                    torusConvectiveNonlinearity (v s) k j)) =
                Real.exp (nlam * (t_star - s)) *
                  cVecNorm ((torusConvectiveNonlinearity (u s) -
                    torusConvectiveNonlinearity (v s)) k) := by
              have : (fun j => ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                  (torusConvectiveNonlinearity (u s) k j -
                    torusConvectiveNonlinearity (v s) k j)) =
                  fun j => ((Real.exp (nlam * (t_star - s)) : ℝ) : ℂ) *
                    (torusConvectiveNonlinearity (u s) -
                      torusConvectiveNonlinearity (v s)) k j := rfl
              rw [this, cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
            rw [hsmul]
            have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
            have hkn_ne : vecNorm (intToRealVec k) ≠ 0 :=
              ne_of_gt ((vecNorm_pos_iff _).mpr hkR)
            have hrew : Real.exp (nlam * (t_star - s)) *
                cVecNorm ((torusConvectiveNonlinearity (u s) -
                  torusConvectiveNonlinearity (v s)) k) =
                (vecNorm (intToRealVec k) * Real.exp (nlam * (t_star - s))) *
                  (cVecNorm ((torusConvectiveNonlinearity (u s) -
                    torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)) := by
              field_simp [hkn_ne]
            rw [hrew]
            exact mul_le_mul_of_nonneg_right (hφ_dom k hkF s hs)
              (div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _))
        -- Sum over k ∈ F and pull integral outside
        have hterm_cont : ∀ k : Wavevector, ContinuousOn
            (fun s => φ s * (if k = 0 then (0 : ℝ)
              else cVecNorm ((torusConvectiveNonlinearity (u s) -
                torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)))
            (Icc t₁ t_star) := by
          intro k
          by_cases hk : k = 0
          · simp only [hk, ↓reduceIte, mul_zero]; exact continuousOn_const
          · simp only [hk, ↓reduceIte]
            have hfu_c : ∀ j : Fin 3,
                ContinuousOn (fun s => torusConvectiveNonlinearity (u s) k j) (Icc t₁ t_star) :=
              fun j => (continuousOn_nonlinearity_mode_of_xZero hT hu_mz hu_div hu0 hu_cont k j).mono
                (hsub_1star.trans hsub_0star)
            have hfv_c : ∀ j : Fin 3,
                ContinuousOn (fun s => torusConvectiveNonlinearity (v s) k j) (Icc t₁ t_star) :=
              fun j => (continuousOn_nonlinearity_mode_of_xZero hT hv_mz hv_div hv0 hv_cont k j).mono
                (hsub_1star.trans hsub_0star)
            exact hφ_cont.mul
              ((continuousOn_cVecNorm fun j => (hfu_c j).sub (hfv_c j)).div_const _)
        have hsum_le1 : (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm ((u t_star - v t_star) k)) ≤
            ∫ s in t₁..t_star,
              φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
                else cVecNorm ((torusConvectiveNonlinearity (u s) -
                  torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)) := by
          refine (Finset.sum_le_sum hmode_bound).trans ?_
          rw [← intervalIntegral.integral_finsetSum fun k _ =>
            (hterm_cont k).intervalIntegrable_of_Icc ht₁_le_star]
          exact le_of_eq (intervalIntegral.integral_congr fun s _ => (Finset.mul_sum _ _ _).symm)
        have hlhs_f_int : IntervalIntegrable
            (fun s => φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
              else cVecNorm ((torusConvectiveNonlinearity (u s) -
                torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)))
            volume t₁ t_star := by
          have hcongr_fn : (fun s => φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
              else cVecNorm ((torusConvectiveNonlinearity (u s) -
                torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k))) =
              ∑ k ∈ F, fun s => φ s * (if k = 0 then (0 : ℝ)
                else cVecNorm ((torusConvectiveNonlinearity (u s) -
                  torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k)) := by
            ext s; simp [Finset.mul_sum]
          rw [hcongr_fn]
          exact IntervalIntegrable.sum F fun k _ =>
            (hterm_cont k).intervalIntegrable_of_Icc ht₁_le_star
        have hsum_le2 : (∫ s in t₁..t_star,
              φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
                else cVecNorm ((torusConvectiveNonlinearity (u s) -
                  torusConvectiveNonlinearity (v s)) k) / vecNorm (intToRealVec k))) ≤
            ∫ s in t₁..t_star, φ s * (M * D_max) := by
          refine intervalIntegral.integral_mono_on ht₁_le_star hlhs_f_int
            ((hφ_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht₁_le_star) fun s hs => ?_
          have hs_T : s ∈ Icc (0 : ℝ) T := hsub_0star (hsub_1star hs)
          have hs_12 : s ∈ Icc t₁ t₂ := ⟨hs.1, hs.2.trans ht_star_mem.2⟩
          have hnl := torusConvectiveNonlinearity_finset_sub_xMinusOne_le
            (hu_mz s hs_T) (hv_mz s hs_T) (hu_div s hs_T) (hv_div s hs_T)
            (hu0 s hs_T) (hv0 s hs_T) F
          have hprod : (torusXZeroNorm (u s) + torusXZeroNorm (v s)) *
              torusXZeroNorm (u s - v s) ≤ M * D_max :=
            mul_le_mul (hM_sum s hs_T) (ht_star_max hs_12)
              (torusXZeroNorm_nonneg _) (le_of_lt hM_pos)
          exact mul_le_mul_of_nonneg_left (hnl.trans hprod) (hφ_nn s hs)
        rw [intervalIntegral.integral_mul_const] at hsum_le2
        have hsqrt_le : Real.sqrt ((t_star - t₁) / μ) ≤ Real.sqrt (δ / μ) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hstar_sub_le_δ (le_of_lt hμ))
        calc (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm ((u t_star - v t_star) k))
            ≤ (∫ s in t₁..t_star, φ s) * (M * D_max) := hsum_le1.trans hsum_le2
          _ ≤ (2 * Real.sqrt ((t_star - t₁) / μ)) * (M * D_max) :=
              mul_le_mul_of_nonneg_right hφ_int_le (mul_nonneg (le_of_lt hM_pos) hD_nn)
          _ ≤ (2 * Real.sqrt (δ / μ)) * (M * D_max) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
                (mul_nonneg (le_of_lt hM_pos) hD_nn)
          _ = (2 * M * Real.sqrt (δ / μ)) * D_max := by ring
          _ = (1 / 2 : ℝ) * D_max := by rw [hsqrt_δ]
      have hD_le_half : D_max ≤ (1 / 2 : ℝ) * D_max :=
        Real.tsum_le_of_sum_le
          (fun k => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]) hfin_le
      have hD_zero : D_max = 0 := by linarith
      intro t ht
      rcases le_or_gt t t₁ with htt₁ | ht₁t
      · exact ih t ⟨ht.1, htt₁⟩
      · have ht_12 : t ∈ Icc t₁ t₂ := ⟨le_of_lt ht₁t, ht.2⟩
        exact le_antisymm ((ht_star_max ht_12).trans (le_of_eq hD_zero)) (torusXZeroNorm_nonneg _)
  -- Cover [0, T] by choosing n = ⌊T / δ⌋₊ + 1
  intro t ht
  set n : ℕ := Nat.floor (T / δ) + 1
  have hT_le_nδ : T ≤ (n : ℝ) * δ := by
    have hlt : T / δ < (n : ℝ) := by
      dsimp [n]; push_cast; exact Nat.lt_floor_add_one (T / δ)
    exact le_of_lt ((div_lt_iff₀ hδ_pos).mp hlt)
  have ht_mem : t ∈ Icc (0 : ℝ) (min T ((n : ℝ) * δ)) := by
    rwa [min_eq_left hT_le_nδ]
  exact eq_of_d_zero t ht (hstep_ind n t ht_mem)

/-- Global-in-time uniqueness of mild Navier–Stokes solutions in `C([0, ∞); 𝒳⁰(𝕋³))`. -/
theorem torus_navierStokes_mild_unique {μ : ℝ} (hμ : 0 < μ)
    {u₀ : TorusVelocity} {u v : ℝ → TorusVelocity}
    (hu : IsTorusNavierStokesMildSolution μ u₀ u)
    (hv : IsTorusNavierStokesMildSolution μ u₀ v) :
    ∀ t : ℝ, 0 ≤ t → u t = v t := by
  intro t ht
  have hu_on : IsTorusNavierStokesMildSolutionOn μ t u₀ u :=
    ⟨hu.1, fun s hs => hu.2.1 s hs.1,
     isContinuousInXZeroOn_mono (fun s hs => hs.1) hu.2.2.1,
     fun s hs => hu.2.2.2 s hs.1⟩
  have hv_on : IsTorusNavierStokesMildSolutionOn μ t u₀ v :=
    ⟨hv.1, fun s hs => hv.2.1 s hs.1,
     isContinuousInXZeroOn_mono (fun s hs => hs.1) hv.2.2.1,
     fun s hs => hv.2.2.2 s hs.1⟩
  exact torus_navierStokes_mild_unique_on hμ ht hu_on hv_on t ⟨ht, le_rfl⟩


/-! ## 1D-FTC Mode Dissipation, `𝒳⁻¹` Lyapunov Law, and `𝒳⁰` Grönwall Bounds -/

private theorem clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    max a (min b s) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem clamp_eq_of_mem_Icc {a b s : ℝ} (hs : s ∈ Icc a b) :
    max a (min b s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- **1D-FTC Mode Duhamel Dissipation Inequality**:
For any mode `u_mode` satisfying the shifted Duhamel relation on `[t₁, t₂]` (`t₁ ≤ t₂`, `lam ≥ 0`),
`‖u_mode(t₂)‖₂ + lam ∫_{t₁}^{t₂} ‖u_mode(τ)‖₂ dτ ≤ ‖u_mode(t₁)‖₂ + ∫_{t₁}^{t₂} ‖f_mode(s)‖₂ ds`. -/
private theorem mode_duhamel_dissipation_le {t₁ t₂ lam : ℝ} (ht : t₁ ≤ t₂) (hlam : 0 ≤ lam)
    {u_mode f_mode : ℝ → Vec3C}
    (hu_cont : ContinuousOn (fun τ => cVecNorm (u_mode τ)) (Icc t₁ t₂))
    (hf_cont : ∀ j : Fin 3, ContinuousOn (fun s => f_mode s j) (Icc t₁ t₂))
    (hduh : ∀ τ ∈ Icc t₁ t₂, ∀ j : Fin 3,
      u_mode τ j = ((Real.exp (-lam * (τ - t₁)) : ℝ) : ℂ) * u_mode t₁ j +
        ∫ s in t₁..τ, ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ) * f_mode s j) :
    cVecNorm (u_mode t₂) + lam * ∫ τ in t₁..t₂, cVecNorm (u_mode τ) ≤
      cVecNorm (u_mode t₁) + ∫ s in t₁..t₂, cVecNorm (f_mode s) := by
  have hfn_cont : ContinuousOn (fun s => cVecNorm (f_mode s)) (Icc t₁ t₂) :=
    continuousOn_cVecNorm hf_cont
  have hclamp_c : Continuous (fun s : ℝ => max t₁ (min t₂ s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  set g : ℝ → ℝ := (fun s => cVecNorm (f_mode s)) ∘ (fun s => max t₁ (min t₂ s))
  have hg_cont : Continuous g :=
    hfn_cont.comp_continuous hclamp_c (clamp_mem_Icc ht)
  set H : ℝ → ℝ := fun s => Real.exp (lam * s) * g s
  have hH_cont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
  set IH : ℝ → ℝ := fun τ => ∫ s in t₁..τ, H s
  have hIH_deriv : ∀ τ : ℝ, HasDerivAt IH (H τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable t₁ τ)
      (hH_cont.stronglyMeasurableAtFilter volume (nhds τ)) hH_cont.continuousAt
  have hIH_cont : Continuous IH := continuous_iff_continuousAt.mpr fun τ =>
    (hIH_deriv τ).continuousAt
  set c₀ : ℝ := cVecNorm (u_mode t₁)
  set Φ : ℝ → ℝ := fun τ => Real.exp (-lam * (τ - t₁)) * c₀ + Real.exp (-lam * τ) * IH τ
  have hΦ_cont : Continuous Φ :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hIH_cont)
  have hΦ_t₁ : Φ t₁ = c₀ := by
    dsimp [Φ, IH]; simp
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (-lam * Φ τ + g τ) τ := by
    intro τ
    have hd_e1 : HasDerivAt (fun x : ℝ => Real.exp (-lam * (x - t₁)))
        (Real.exp (-lam * (τ - t₁)) * (-lam)) τ := by
      have hlin : HasDerivAt (fun x : ℝ => -lam * (x - t₁)) (-lam) τ := by
        simpa using ((hasDerivAt_id τ).sub_const t₁).const_mul (-lam)
      exact (Real.hasDerivAt_exp _).comp τ hlin
    have hd_term1 : HasDerivAt (fun x : ℝ => Real.exp (-lam * (x - t₁)) * c₀)
        ((Real.exp (-lam * (τ - t₁)) * (-lam)) * c₀) τ := hd_e1.mul_const c₀
    have hd_e2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x))
        (Real.exp (-lam * τ) * (-lam)) τ := by
      have hlin : HasDerivAt (fun x : ℝ => -lam * x) (-lam) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-lam)
      exact (Real.hasDerivAt_exp _).comp τ hlin
    have hd_term2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x) * IH x)
        ((Real.exp (-lam * τ) * (-lam)) * IH τ + Real.exp (-lam * τ) * H τ) τ :=
      hd_e2.mul (hIH_deriv τ)
    have hd_sum : HasDerivAt Φ
        ((Real.exp (-lam * (τ - t₁)) * (-lam)) * c₀ +
          ((Real.exp (-lam * τ) * (-lam)) * IH τ + Real.exp (-lam * τ) * H τ)) τ :=
      hd_term1.add hd_term2
    have hval : (Real.exp (-lam * (τ - t₁)) * (-lam)) * c₀ +
          ((Real.exp (-lam * τ) * (-lam)) * IH τ + Real.exp (-lam * τ) * H τ) =
        -lam * Φ τ + g τ := by
      dsimp [Φ, H]
      have hexp_cancel : Real.exp (-lam * τ) * Real.exp (lam * τ) = 1 := by
        rw [← Real.exp_add]; simp
      calc (Real.exp (-lam * (τ - t₁)) * (-lam)) * c₀ +
            ((Real.exp (-lam * τ) * (-lam)) * IH τ +
              Real.exp (-lam * τ) * (Real.exp (lam * τ) * g τ))
          = (Real.exp (-lam * (τ - t₁)) * (-lam)) * c₀ +
              ((Real.exp (-lam * τ) * (-lam)) * IH τ +
                (Real.exp (-lam * τ) * Real.exp (lam * τ)) * g τ) := by ring
        _ = -lam * (Real.exp (-lam * (τ - t₁)) * c₀ + Real.exp (-lam * τ) * IH τ) + g τ := by
              rw [hexp_cancel]; ring
    rwa [hval] at hd_sum
  -- Pointwise domination ‖u_mode(τ)‖₂ ≤ Φ(τ) on [t₁, t₂]
  have hu_le_Φ : ∀ τ ∈ Icc t₁ t₂, cVecNorm (u_mode τ) ≤ Φ τ := by
    intro τ hτ
    have hu_eq : u_mode τ =
        (fun j => ((Real.exp (-lam * (τ - t₁)) : ℝ) : ℂ) * u_mode t₁ j) +
        (fun j => ∫ s in t₁..τ, ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ) * f_mode s j) := by
      ext j; exact hduh τ hτ j
    rw [hu_eq]
    refine (cVecNorm_triangle _ _).trans ?_
    rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hsub_1τ : Icc t₁ τ ⊆ Icc t₁ t₂ := Icc_subset_Icc_right hτ.2
    have hvec_c : ∀ j : Fin 3, ContinuousOn
        (fun s => ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ) * f_mode s j) (Icc t₁ τ) := by
      intro j
      have hexp_c : Continuous (fun s : ℝ => ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      exact hexp_c.continuousOn.mul ((hf_cont j).mono hsub_1τ)
    have hint_le := cVecNorm_intervalIntegral_le hτ.1 hvec_c
    have hint_eq : (∫ s in t₁..τ, cVecNorm (fun j =>
        ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ) * f_mode s j)) =
        Real.exp (-lam * τ) * IH τ := by
      dsimp [IH]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hτ.1] at hs
      have hs_12 : s ∈ Icc t₁ t₂ := hsub_1τ hs
      rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      dsimp [H, g]
      rw [clamp_eq_of_mem_Icc hs_12]
      have hexp_s : Real.exp (-lam * (τ - s)) = Real.exp (-lam * τ) * Real.exp (lam * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_s, mul_assoc]
    rw [hint_eq] at hint_le
    dsimp [Φ, c₀]; linarith
  -- Apply 1D FTC to Φ on [t₁, t₂]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => hΦ_deriv τ)
    (((hΦ_cont.const_mul (-lam)).add hg_cont).intervalIntegrable t₁ t₂)
  rw [intervalIntegral.integral_add ((hΦ_cont.const_mul (-lam)).intervalIntegrable t₁ t₂)
    (hg_cont.intervalIntegrable t₁ t₂),
    intervalIntegral.integral_const_mul, hΦ_t₁] at hftc
  have hg_int_eq : (∫ s in t₁..t₂, g s) = ∫ s in t₁..t₂, cVecNorm (f_mode s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    dsimp [g]; rw [clamp_eq_of_mem_Icc hs]
  rw [hg_int_eq] at hftc
  have hint_u_le : ∫ τ in t₁..t₂, cVecNorm (u_mode τ) ≤ ∫ τ in t₁..t₂, Φ τ :=
    intervalIntegral.integral_mono_on ht (hu_cont.intervalIntegrable_of_Icc ht)
      (hΦ_cont.intervalIntegrable t₁ t₂) hu_le_Φ
  have hu_t₂_le : cVecNorm (u_mode t₂) ≤ Φ t₂ := hu_le_Φ t₂ ⟨ht, le_rfl⟩
  have hmul_le : lam * ∫ τ in t₁..t₂, cVecNorm (u_mode τ) ≤ lam * ∫ τ in t₁..t₂, Φ τ :=
    mul_le_mul_of_nonneg_left hint_u_le hlam
  dsimp [c₀] at hftc
  linarith

/-- Uniform partial-sum approximation of `‖u(τ)‖_{𝒳¹(𝕋³)}` on compact `[t₁, t₂]` for any
`𝒳¹`-continuous velocity trajectory `u`. -/
private theorem uniform_xOne_partial_sum_approx {t₁ t₂ : ℝ} (_ht : t₁ ≤ t₂)
    {u : ℝ → TorusVelocity}
    (hu1 : ∀ τ ∈ Icc t₁ t₂, TorusSummableXOne (u τ))
    (hc1 : IsContinuousInXOneOn (Icc t₁ t₂) u)
    (F₀ : Finset Wavevector) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset Wavevector, F₀ ⊆ F ∧
      ∀ τ ∈ Icc t₁ t₂,
        torusXOneNorm (u τ) ≤
          (∑ k ∈ F, if k = 0 then (0 : ℝ)
            else vecNorm (intToRealVec k) * cVecNorm (u τ k)) + ε := by
  set x1 : TorusVelocity → Wavevector → ℝ := fun v k =>
    if k = 0 then 0 else vecNorm (intToRealVec k) * cVecNorm (v k)
  -- Tail Lipschitz comparison between any v, w ∈ 𝒳¹
  have htail_lip : ∀ {v w : TorusVelocity}, TorusSummableXOne v → TorusSummableXOne w →
      ∀ F : Finset Wavevector,
        torusXOneNorm v - (∑ k ∈ F, x1 v k) ≤
          (torusXOneNorm w - (∑ k ∈ F, x1 w k)) + torusXOneNorm (v - w) := by
    intro v w hv hw F
    have hx1_nn : ∀ (z : TorusVelocity) (k : Wavevector), 0 ≤ x1 z k := fun z k => by
      dsimp [x1]; split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
    have hsplit : ∀ {z : TorusVelocity}, TorusSummableXOne z →
        torusXOneNorm z - (∑ k ∈ F, x1 z k) =
          ∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 z k := by
      intro z hz
      have h1 : Summable (fun k : Wavevector => if k ∈ F then x1 z k else 0) :=
        summable_of_ne_finset_zero (s := F) fun k hk => by simp only [hk, ↓reduceIte]
      have h2 : Summable (fun k : Wavevector => if k ∈ F then (0 : ℝ) else x1 z k) :=
        Summable.of_nonneg_of_le
          (fun k => by
            by_cases hk : k ∈ F
            · simp only [hk, ↓reduceIte]; exact le_rfl
            · simp only [hk, ↓reduceIte]; exact hx1_nn z k)
          (fun k => by
            by_cases hk : k ∈ F
            · simp only [hk, ↓reduceIte]; exact hx1_nn z k
            · simp only [hk, ↓reduceIte]; exact le_rfl)
          hz
      have hadd : (∑' k : Wavevector, if k ∈ F then x1 z k else 0) +
          (∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 z k) = torusXOneNorm z := by
        rw [← h1.tsum_add h2]
        change (∑' k : Wavevector,
          ((if k ∈ F then x1 z k else 0) + (if k ∈ F then (0 : ℝ) else x1 z k))) =
          ∑' k : Wavevector, x1 z k
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte, add_zero]
        · simp only [hk, ↓reduceIte, zero_add]
      have hfin : (∑' k : Wavevector, if k ∈ F then x1 z k else 0) = ∑ k ∈ F, x1 z k := by
        rw [tsum_eq_sum (s := F) fun k hk => by simp only [hk, ↓reduceIte]]
        exact Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte]
      linarith
    rw [hsplit hv, hsplit hw]
    have hvw : TorusSummableXOne (v - w) := torusSummableXOne_sub hv hw
    have hw_tail : Summable (fun k : Wavevector => if k ∈ F then (0 : ℝ) else x1 w k) :=
      Summable.of_nonneg_of_le
        (fun k => by
          by_cases hk : k ∈ F
          · simp only [hk, ↓reduceIte]; exact le_rfl
          · simp only [hk, ↓reduceIte]; exact hx1_nn w k)
        (fun k => by
          by_cases hk : k ∈ F
          · simp only [hk, ↓reduceIte]; exact hx1_nn w k
          · simp only [hk, ↓reduceIte]; exact le_rfl)
        hw
    have hv_tail : Summable (fun k : Wavevector => if k ∈ F then (0 : ℝ) else x1 v k) :=
      Summable.of_nonneg_of_le
        (fun k => by
          by_cases hk : k ∈ F
          · simp only [hk, ↓reduceIte]; exact le_rfl
          · simp only [hk, ↓reduceIte]; exact hx1_nn v k)
        (fun k => by
          by_cases hk : k ∈ F
          · simp only [hk, ↓reduceIte]; exact hx1_nn v k
          · simp only [hk, ↓reduceIte]; exact le_rfl)
        hv
    unfold torusXOneNorm
    change (∑' k, if k ∈ F then (0 : ℝ) else x1 v k) ≤
      (∑' k, if k ∈ F then (0 : ℝ) else x1 w k) + ∑' k, x1 (v - w) k
    rw [← hw_tail.tsum_add hvw]
    refine hv_tail.tsum_le_tsum (fun k => ?_) (hw_tail.add hvw)
    by_cases hkF : k ∈ F
    · simp only [hkF, ↓reduceIte, zero_add]
      dsimp [x1]; split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
    · simp only [hkF, ↓reduceIte]; dsimp [x1]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hv_eq : v k = w k + (v - w) k := by simp
        conv_lhs => rw [hv_eq]
        calc vecNorm (intToRealVec k) * cVecNorm (w k + (v - w) k)
            ≤ vecNorm (intToRealVec k) * (cVecNorm (w k) + cVecNorm ((v - w) k)) :=
              mul_le_mul_of_nonneg_left (cVecNorm_triangle _ _) (vecNorm_nonneg _)
          _ = vecNorm (intToRealVec k) * cVecNorm (w k) +
              vecNorm (intToRealVec k) * cVecNorm ((v - w) k) := by ring
  -- Finite open subcover of compact Icc t₁ t₂
  have hball : ∀ x : Icc t₁ t₂, ∃ δ : ℝ, 0 < δ ∧
      ∀ τ ∈ Icc t₁ t₂, |τ - (x : ℝ)| < δ → torusXOneNorm (u τ - u x) < ε / 2 :=
    fun x => hc1 x.1 x.2 (ε / 2) (half_pos hε)
  choose δ hδ_pos hδ_spec using hball
  have hcov : Icc t₁ t₂ ⊆ ⋃ x : Icc t₁ t₂, Metric.ball (x : ℝ) (δ x) := by
    intro τ hτ
    refine Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, ?_⟩
    simp [Metric.mem_ball, hδ_pos ⟨τ, hτ⟩]
  obtain ⟨S, hS_cov⟩ :=
    isCompact_Icc.elim_finite_subcover (fun x : Icc t₁ t₂ => Metric.ball (x : ℝ) (δ x))
      (fun x => Metric.isOpen_ball) hcov
  have hfin_pt : ∀ x : Icc t₁ t₂, ∃ Fx : Finset Wavevector,
      ∀ F : Finset Wavevector, Fx ⊆ F →
        torusXOneNorm (u x) - (∑ k ∈ F, x1 (u x) k) < ε / 2 := by
    intro x
    obtain ⟨Fx, hFx⟩ := Filter.eventually_atTop.mp
      ((hu1 x.1 x.2).hasSum.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    refine ⟨Fx, fun F hsub => ?_⟩
    have hd := hFx F hsub
    rw [Real.dist_eq] at hd
    have hlt := (abs_lt.mp hd).1
    unfold torusXOneNorm; dsimp [x1]
    linarith
  choose Fx hFx_spec using hfin_pt
  set F : Finset Wavevector := F₀ ∪ S.biUnion Fx
  refine ⟨F, Finset.subset_union_left, fun τ hτ => ?_⟩
  have hmem := hS_cov hτ
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨x, hxS, hx_ball⟩ := hmem
  rw [Metric.mem_ball, Real.dist_eq] at hx_ball
  have hFx_sub : Fx x ⊆ F :=
    (Finset.subset_biUnion_of_mem Fx hxS).trans Finset.subset_union_right
  have h1 := htail_lip (hu1 τ hτ) (hu1 x.1 x.2) F
  have h2 := hFx_spec x F hFx_sub
  have h3 := hδ_spec x τ hτ hx_ball
  dsimp [x1] at h1 h2
  linarith

/-- Raw critical Lei–Lin `𝒳⁻¹` energy-dissipation inequality on `[t₁, t₂]` for any
`𝒳¹`-continuous mild solution on `[0, T]`. -/
private theorem mild_xMinusOne_dissipation_raw_on {μ T t₁ t₂ : ℝ} (hμ : 0 < μ)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    {u₀ : TorusVelocity} {u : ℝ → TorusVelocity}
    (hu : IsTorusNavierStokesMildSolutionOn μ T u₀ u)
    (hu1 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXOne (u t))
    (hc1 : IsContinuousInXOneOn (Icc (0 : ℝ) T) u) :
    torusXMinusOneNorm (u t₂) + μ * ∫ τ in t₁..t₂, torusXOneNorm (u τ) ≤
      torusXMinusOneNorm (u t₁) +
        (11 / 32 : ℝ) * ∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s) := by
  obtain ⟨_, hu_reg, hu_cont0, hu_duh⟩ := hu
  have hT : 0 ≤ T := ht₁.trans (ht.trans ht₂)
  have hu0 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXZero (u t) := fun t ht' => (hu_reg t ht').2.2.2
  have hu_mz : ∀ t ∈ Icc (0 : ℝ) T, IsMeanZero (u t) := fun t ht' => (hu_reg t ht').1
  have hu_div : ∀ t ∈ Icc (0 : ℝ) T, IsTorusDivergenceFree (u t) := fun t ht' => (hu_reg t ht').2.1
  have hu_real : ∀ t ∈ Icc (0 : ℝ) T, IsTorusRealitySymmetric (u t) :=
    fun t ht' => (hu_reg t ht').2.2.1
  have hsub_12 : Icc t₁ t₂ ⊆ Icc (0 : ℝ) T := fun s hs => ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
  -- For every finite F ⊂ ℤ³, sum mode_duhamel_dissipation_le / |k| over k ∈ F
  have hfin_dissip : ∀ F : Finset Wavevector,
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) +
        μ * (∫ τ in t₁..t₂, ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else vecNorm (intToRealVec k) * cVecNorm (u τ k)) ≤
      torusXMinusOneNorm (u t₁) +
        (11 / 32 : ℝ) * ∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s) := by
    intro F
    have hmode_k : ∀ k ∈ F,
        (if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) +
          μ * (∫ τ in t₁..t₂, if k = 0 then (0 : ℝ)
            else vecNorm (intToRealVec k) * cVecNorm (u τ k)) ≤
        (if k = 0 then (0 : ℝ) else cVecNorm (u t₁ k) / vecNorm (intToRealVec k)) +
          ∫ s in t₁..t₂, if k = 0 then (0 : ℝ)
            else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k) := by
      intro k _
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        set lam : ℝ := μ * vecNormSq (intToRealVec k)
        have hlam_nn : 0 ≤ lam := mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)
        have hu_k_c : ContinuousOn (fun τ => cVecNorm (u τ k)) (Icc t₁ t₂) :=
          continuousOn_cVecNorm fun j =>
            (continuousOn_mode_of_xZero hu_mz hu0 hu_cont0 k j).mono hsub_12
        have hf_k_c : ∀ j : Fin 3,
            ContinuousOn (fun s => torusConvectiveNonlinearity (u s) k j) (Icc 0 T) :=
          fun j => continuousOn_nonlinearity_mode_of_xZero hT hu_mz hu_div hu0 hu_cont0 k j
        have hduh_k : ∀ τ ∈ Icc t₁ t₂, ∀ j : Fin 3,
            u τ k j = ((Real.exp (-lam * (τ - t₁)) : ℝ) : ℂ) * u t₁ k j +
              ∫ s in t₁..τ, ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ) *
                torusConvectiveNonlinearity (u s) k j := by
          intro τ hτ j
          have hnlam : -μ * vecNormSq (intToRealVec k) = -lam := by dsimp [lam]; ring
          have hsh := duhamel_shift_identity (c := -μ * vecNormSq (intToRealVec k)) ht₁ hτ.1
            ((hf_k_c j).mono (Icc_subset_Icc_right (hsub_12 hτ).2))
            (hu_duh t₁ ⟨ht₁, ht.trans ht₂⟩ k j) (hu_duh τ (hsub_12 hτ) k j)
          simpa only [hnlam] using hsh
        have hmd := mode_duhamel_dissipation_le ht hlam_nn hu_k_c
          (fun j => (hf_k_c j).mono hsub_12) hduh_k
        have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
        have hkn_pos : 0 < vecNorm (intToRealVec k) := (vecNorm_pos_iff _).mpr hkR
        have hkn_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt hkn_pos
        have hdiv_md := div_le_div_of_nonneg_right hmd (le_of_lt hkn_pos)
        rw [add_div, add_div] at hdiv_md
        have hlhs_simp : (lam * ∫ τ in t₁..t₂, cVecNorm (u τ k)) / vecNorm (intToRealVec k) =
            μ * ∫ τ in t₁..t₂, vecNorm (intToRealVec k) * cVecNorm (u τ k) := by
          have hfac : ∀ I : ℝ, (lam * I) / vecNorm (intToRealVec k) =
              μ * (vecNorm (intToRealVec k) * I) := fun I => by
            dsimp [lam]; rw [← vecNorm_sq]; field_simp [hkn_ne]
          rw [hfac, intervalIntegral.integral_const_mul]
        have hrhs_simp : (∫ s in t₁..t₂, cVecNorm (torusConvectiveNonlinearity (u s) k)) /
            vecNorm (intToRealVec k) =
            ∫ s in t₁..t₂, cVecNorm (torusConvectiveNonlinearity (u s) k) /
              vecNorm (intToRealVec k) := by
          rw [← intervalIntegral.integral_div]
        linarith
    have hsum_k := Finset.sum_le_sum hmode_k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_k
    have hu_x1_int : ∀ k ∈ F, IntervalIntegrable
        (fun τ => if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (u τ k))
        volume t₁ t₂ := by
      intro k _
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact intervalIntegrable_const
      · simp only [hk, ↓reduceIte]
        exact (continuousOn_const.mul (continuousOn_cVecNorm fun j =>
          (continuousOn_mode_of_xZero hu_mz hu0 hu_cont0 k j).mono hsub_12)).intervalIntegrable_of_Icc ht
    have hnl_xm1_int : ∀ k ∈ F, IntervalIntegrable
        (fun s => if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k))
        volume t₁ t₂ := by
      intro k _
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact intervalIntegrable_const
      · simp only [hk, ↓reduceIte]
        exact ((continuousOn_cVecNorm fun j =>
          (continuousOn_nonlinearity_mode_of_xZero hT hu_mz hu_div hu0 hu_cont0 k j).mono hsub_12).div_const
            _).intervalIntegrable_of_Icc ht
    rw [← intervalIntegral.integral_finsetSum hu_x1_int,
      ← intervalIntegral.integral_finsetSum hnl_xm1_int] at hsum_k
    have ht₁_le : (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u t₁ k) / vecNorm (intToRealVec k)) ≤
        torusXMinusOneNorm (u t₁) :=
      (torusSummable_minusOne_of_zero (hu0 t₁ ⟨ht₁, ht.trans ht₂⟩)).sum_le_tsum F fun k _ => by
        split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]
    have hnl_sum_int : IntervalIntegrable
        (fun s => ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k))
        volume t₁ t₂ := by
      have hfn : (fun s => ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k)) =
          ∑ k ∈ F, fun s => if k = 0 then (0 : ℝ)
            else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k) := by
        ext s; simp
      rw [hfn]; exact IntervalIntegrable.sum F hnl_xm1_int
    have hprod_cont : ContinuousOn
        (fun s => (11 / 32 : ℝ) * (torusXMinusOneNorm (u s) * torusXOneNorm (u s)))
        (Icc t₁ t₂) :=
      continuousOn_const.mul
        (((continuousOn_torusXMinusOneNorm hu0 hu_cont0).mono hsub_12).mul
          ((continuousOn_torusXOneNorm hu1 hc1).mono hsub_12))
    have hnl_le : (∫ s in t₁..t₂, ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k)) ≤
        (11 / 32 : ℝ) * ∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht hnl_sum_int
        (hprod_cont.intervalIntegrable_of_Icc ht) fun s hs => ?_
      have hsT : s ∈ Icc (0 : ℝ) T := hsub_12 hs
      obtain ⟨hnl_s, hbound_s⟩ := torus_tsum_navierStokes_leiLin_bilinear_bound_11_32
        (hu_mz s hsT) (hu_div s hsT) (hu_real s hsT) (hu1 s hsT)
      have hsum_le_tsum : (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (u s) k) / vecNorm (intToRealVec k)) ≤
          torusXMinusOneNorm (torusConvectiveNonlinearity (u s)) :=
        hnl_s.sum_le_tsum F fun k _ => by
          split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]
      have hsq_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          (∑' p : Wavevector, if p = 0 then (0 : ℝ)
            else solenoidalDualTensor (intToRealVec p) (u s p) i j * cVecNorm (u s p)) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    linarith
  -- Pass F → ℤ³ inside the LHS integral via uniform_xOne_partial_sum_approx, then over F₀
  have hF₀_bound : ∀ F₀ : Finset Wavevector,
      (∑ k ∈ F₀, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) ≤
        (torusXMinusOneNorm (u t₁) +
          (11 / 32 : ℝ) * (∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s))) -
          μ * (∫ τ in t₁..t₂, torusXOneNorm (u τ)) := by
    intro F₀
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := η / (μ * (t₂ - t₁ + 1))
    have hε_pos : 0 < ε := div_pos hη (mul_pos hμ (by linarith))
    obtain ⟨F, hF₀_sub, hF_approx⟩ := uniform_xOne_partial_sum_approx ht
      (fun τ hτ => hu1 τ (hsub_12 hτ)) (isContinuousInXOneOn_mono hsub_12 hc1) F₀ hε_pos
    have hsub_t₂ : (∑ k ∈ F₀, if k = 0 then (0 : ℝ)
        else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) ≤
        ∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hF₀_sub fun k _ _ => by
        split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]
    have hx1_full_int : IntervalIntegrable (fun τ => torusXOneNorm (u τ)) volume t₁ t₂ :=
      ((continuousOn_torusXOneNorm hu1 hc1).mono hsub_12).intervalIntegrable_of_Icc ht
    have hx1_fin_int : IntervalIntegrable
        (fun τ => ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else vecNorm (intToRealVec k) * cVecNorm (u τ k)) volume t₁ t₂ := by
      have hfn : (fun τ => ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else vecNorm (intToRealVec k) * cVecNorm (u τ k)) =
          ∑ k ∈ F, fun τ => if k = 0 then (0 : ℝ)
            else vecNorm (intToRealVec k) * cVecNorm (u τ k) := by
        ext τ; simp
      rw [hfn]
      refine IntervalIntegrable.sum F fun k _ => ?_
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact intervalIntegrable_const
      · simp only [hk, ↓reduceIte]
        exact (continuousOn_const.mul (continuousOn_cVecNorm fun j =>
          (continuousOn_mode_of_xZero hu_mz hu0 hu_cont0 k j).mono hsub_12)).intervalIntegrable_of_Icc ht
    have hint_approx : ∫ τ in t₁..t₂, torusXOneNorm (u τ) ≤
        (∫ τ in t₁..t₂, ∑ k ∈ F, if k = 0 then (0 : ℝ)
          else vecNorm (intToRealVec k) * cVecNorm (u τ k)) + ε * (t₂ - t₁) := by
      have hmono := intervalIntegral.integral_mono_on ht hx1_full_int
        (hx1_fin_int.add intervalIntegrable_const) hF_approx
      rw [intervalIntegral.integral_add hx1_fin_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have hμ_err : μ * (ε * (t₂ - t₁)) ≤ η := by
      calc μ * (ε * (t₂ - t₁))
          = η * ((t₂ - t₁) / (t₂ - t₁ + 1)) := by
            dsimp [ε]; field_simp [ne_of_gt hμ, show t₂ - t₁ + 1 ≠ 0 by linarith]
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) (le_of_lt hη)
        _ = η := mul_one η
    have hmul_approx := mul_le_mul_of_nonneg_left hint_approx (le_of_lt hμ)
    rw [mul_add] at hmul_approx
    have hF_d := hfin_dissip F
    have hcomb1 :
        (∑ k ∈ F₀, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) +
          μ * (∫ τ in t₁..t₂, torusXOneNorm (u τ)) ≤
        (torusXMinusOneNorm (u t₁) +
          (11 / 32 : ℝ) * (∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s))) + η :=
      calc _ ≤ (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) +
                 (μ * (∫ τ in t₁..t₂, ∑ k ∈ F, if k = 0 then (0 : ℝ)
                   else vecNorm (intToRealVec k) * cVecNorm (u τ k)) +
                   μ * (ε * (t₂ - t₁))) := add_le_add hsub_t₂ hmul_approx
        _ = ((∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k)) +
              μ * (∫ τ in t₁..t₂, ∑ k ∈ F, if k = 0 then (0 : ℝ)
                else vecNorm (intToRealVec k) * cVecNorm (u τ k))) +
              μ * (ε * (t₂ - t₁)) := (add_assoc _ _ _).symm
        _ ≤ (torusXMinusOneNorm (u t₁) +
              (11 / 32 : ℝ) * (∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s))) + η :=
            add_le_add hF_d hμ_err
    calc (∑ k ∈ F₀, if k = 0 then (0 : ℝ) else cVecNorm (u t₂ k) / vecNorm (intToRealVec k))
        ≤ ((torusXMinusOneNorm (u t₁) +
            (11 / 32 : ℝ) * (∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s))) + η) -
          μ * (∫ τ in t₁..t₂, torusXOneNorm (u τ)) := le_sub_iff_add_le.mpr hcomb1
      _ = ((torusXMinusOneNorm (u t₁) +
            (11 / 32 : ℝ) * (∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s))) -
            μ * (∫ τ in t₁..t₂, torusXOneNorm (u τ))) + η := by ring
  have htsum : torusXMinusOneNorm (u t₂) ≤
      (torusXMinusOneNorm (u t₁) +
        (11 / 32 : ℝ) * (∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s))) -
        μ * (∫ τ in t₁..t₂, torusXOneNorm (u τ)) :=
    Real.tsum_le_of_sum_le
      (fun k => by split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)])
      hF₀_bound
  exact le_sub_iff_add_le.mp htsum

/-- **`𝒳⁻¹` Lyapunov Monotonicity and Global Viscous `L¹_t 𝒳¹` Dissipation Bound on `[0, T]`**:
Whenever `‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ`, every `𝒳¹`-continuous mild solution on `[0, T]`
satisfies `‖u(t₂)‖_{𝒳⁻¹} + (μ - (11 / 32) ‖u₀‖_{𝒳⁻¹}) ∫_{t₁}^{t₂} ‖u(s)‖_{𝒳¹} ds ≤ ‖u(t₁)‖_{𝒳⁻¹}`
for all `0 ≤ t₁ ≤ t₂ ≤ T`, and in particular `‖u(t)‖_{𝒳⁻¹} ≤ ‖u₀‖_{𝒳⁻¹}`. -/
private theorem mild_xMinusOne_lyapunov_and_dissipation_on {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    {u₀ : TorusVelocity} {u : ℝ → TorusVelocity}
    (hsmall : torusXMinusOneNorm u₀ < solenoidalDualityRadius μ)
    (hu : IsTorusNavierStokesMildSolutionOn μ T u₀ u)
    (hu1 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXOne (u t))
    (hc1 : IsContinuousInXOneOn (Icc (0 : ℝ) T) u) :
    (∀ t ∈ Icc (0 : ℝ) T, torusXMinusOneNorm (u t) ≤ torusXMinusOneNorm u₀) ∧
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      torusXMinusOneNorm (u t₂) +
        (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) * ∫ s in t₁..t₂, torusXOneNorm (u s) ≤
      torusXMinusOneNorm (u t₁)) ∧
    ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) ≤
      torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) := by
  unfold solenoidalDualityRadius at hsmall
  have hgap_pos : 0 < μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀ := by linarith
  have hu0 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXZero (u t) :=
    fun t ht => (hu.2.1 t ht).2.2.2
  have hxm1_cont : ContinuousOn (fun t => torusXMinusOneNorm (u t)) (Icc (0 : ℝ) T) :=
    continuousOn_torusXMinusOneNorm hu0 hu.2.2.1
  -- Step 1: Bootstrap ∀ t ∈ [0, T], ‖u(t)‖_{𝒳⁻¹} ≤ ‖u₀‖_{𝒳⁻¹} via first-crossing sInf
  have hle_u₀ : ∀ t ∈ Icc (0 : ℝ) T, torusXMinusOneNorm (u t) ≤ torusXMinusOneNorm u₀ := by
    intro t ht
    by_contra hgt
    rw [not_le] at hgt
    set R₁ : ℝ := min ((torusXMinusOneNorm u₀ + torusXMinusOneNorm (u t)) / 2)
      ((torusXMinusOneNorm u₀ + (32 / 11 : ℝ) * μ) / 2)
    have hu₀_lt_R₁ : torusXMinusOneNorm u₀ < R₁ :=
      lt_min (by linarith) (by linarith)
    have hR₁_lt_rad : R₁ < (32 / 11 : ℝ) * μ :=
      (min_le_right _ _).trans_lt (by linarith)
    have hR₁_lt_ut : R₁ < torusXMinusOneNorm (u t) :=
      (min_le_left _ _).trans_lt (by linarith)
    have hgap_R₁ : 0 < μ - (11 / 32 : ℝ) * R₁ := by linarith
    set f_cl : ℝ → ℝ := (fun s => torusXMinusOneNorm (u s)) ∘ (fun s => max (0 : ℝ) (min T s))
    have hf_cl_cont : Continuous f_cl :=
      hxm1_cont.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) (clamp_mem_Icc hT)
    set S : Set ℝ := Icc (0 : ℝ) t ∩ {s : ℝ | R₁ ≤ f_cl s}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hf_cl_cont)
    have hS_ne : S.Nonempty := by
      refine ⟨t, ⟨ht.1, le_rfl⟩, ?_⟩
      dsimp [f_cl]; rw [clamp_eq_of_mem_Icc ht]; exact le_of_lt hR₁_lt_ut
    have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set t_star : ℝ := sInf S
    have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_star_T : t_star ∈ Icc (0 : ℝ) T := ⟨ht_star_mem.1.1, ht_star_mem.1.2.trans ht.2⟩
    have hR₁_le_star : R₁ ≤ torusXMinusOneNorm (u t_star) := by
      have h := ht_star_mem.2; dsimp [f_cl] at h; rwa [clamp_eq_of_mem_Icc ht_star_T] at h
    have ht_star_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_star_mem.1.1 with h0 | hpos
      · exfalso
        rw [← h0, hu.1] at hR₁_le_star
        linarith
      · exact hpos
    have hstar_le_R₁ : torusXMinusOneNorm (u t_star) ≤ R₁ := by
      by_contra hgt_star
      rw [not_le] at hgt_star
      have hf_star : R₁ < f_cl t_star := by
        dsimp [f_cl]; rwa [clamp_eq_of_mem_Icc ht_star_T]
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp hf_cl_cont.continuousAt (f_cl t_star - R₁) (by linarith)
      set s' : ℝ := max 0 (t_star - δ / 2)
      have hs'_lt : s' < t_star := max_lt ht_star_pos (by linarith)
      have hs'_dist : dist s' t_star < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
        have : t_star - δ / 2 ≤ s' := le_max_right _ _
        linarith
      have hdist_f := hδ hs'_dist
      rw [Real.dist_eq] at hdist_f
      have hR₁_le_s' : R₁ ≤ f_cl s' := by linarith [(abs_lt.mp hdist_f).1]
      have hs'_mem_S : s' ∈ S := ⟨⟨le_max_left _ _, (le_of_lt hs'_lt).trans ht_star_mem.1.2⟩, hR₁_le_s'⟩
      exact not_le_of_gt hs'_lt (csInf_le hS_bdd hs'_mem_S)
    have hbefore : ∀ s ∈ Icc (0 : ℝ) t_star, torusXMinusOneNorm (u s) ≤ R₁ := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact hstar_le_R₁
      · by_contra hgt_s
        rw [not_le] at hgt_s
        have hs_T : s ∈ Icc (0 : ℝ) T := ⟨hs.1, (le_of_lt hslt).trans ht_star_T.2⟩
        have hs_S : s ∈ S := by
          refine ⟨⟨hs.1, (le_of_lt hslt).trans ht_star_mem.1.2⟩, ?_⟩
          dsimp [f_cl]; rw [clamp_eq_of_mem_Icc hs_T]; exact le_of_lt hgt_s
        exact not_le_of_gt hslt (csInf_le hS_bdd hs_S)
    -- Apply raw dissipation on [0, t_star]
    have hraw := mild_xMinusOne_dissipation_raw_on hμ le_rfl (le_of_lt ht_star_pos) ht_star_T.2
      hu hu1 hc1
    rw [hu.1] at hraw
    have hsub_0star : Icc (0 : ℝ) t_star ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht_star_T.2
    have hprod_int : IntervalIntegrable
        (fun s => torusXMinusOneNorm (u s) * torusXOneNorm (u s)) volume 0 t_star :=
      (((hxm1_cont.mono hsub_0star).mul
        ((continuousOn_torusXOneNorm hu1 hc1).mono hsub_0star))).intervalIntegrable_of_Icc
        (le_of_lt ht_star_pos)
    have hx1_int : IntervalIntegrable (fun s => torusXOneNorm (u s)) volume 0 t_star :=
      ((continuousOn_torusXOneNorm hu1 hc1).mono hsub_0star).intervalIntegrable_of_Icc
        (le_of_lt ht_star_pos)
    have hrhs_le : ∫ s in (0 : ℝ)..t_star, torusXMinusOneNorm (u s) * torusXOneNorm (u s) ≤
        R₁ * ∫ s in (0 : ℝ)..t_star, torusXOneNorm (u s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (le_of_lt ht_star_pos) hprod_int
        (hx1_int.const_mul R₁) fun s hs =>
          mul_le_mul_of_nonneg_right (hbefore s hs) (torusXOneNorm_nonneg _)
    have hx1_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t_star, torusXOneNorm (u s) :=
      intervalIntegral.integral_nonneg (le_of_lt ht_star_pos) fun s _ => torusXOneNorm_nonneg _
    have hgap_int_nn : 0 ≤ (μ - (11 / 32 : ℝ) * R₁) *
        ∫ s in (0 : ℝ)..t_star, torusXOneNorm (u s) :=
      mul_nonneg (le_of_lt hgap_R₁) hx1_int_nn
    have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_le (by norm_num : (0 : ℝ) ≤ 11 / 32)
    linarith
  -- Step 2: Deduce strict Lyapunov law on [t₁, t₂] and global L¹_t 𝒳¹ dissipation bound
  have hlyap : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      torusXMinusOneNorm (u t₂) +
        (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) * ∫ s in t₁..t₂, torusXOneNorm (u s) ≤
      torusXMinusOneNorm (u t₁) := by
    intro t₁ t₂ ht₁ ht ht₂
    have hraw := mild_xMinusOne_dissipation_raw_on hμ ht₁ ht ht₂ hu hu1 hc1
    have hsub_12 : Icc t₁ t₂ ⊆ Icc (0 : ℝ) T := fun s hs => ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
    have hprod_int : IntervalIntegrable
        (fun s => torusXMinusOneNorm (u s) * torusXOneNorm (u s)) volume t₁ t₂ :=
      (((hxm1_cont.mono hsub_12).mul
        ((continuousOn_torusXOneNorm hu1 hc1).mono hsub_12))).intervalIntegrable_of_Icc ht
    have hx1_int : IntervalIntegrable (fun s => torusXOneNorm (u s)) volume t₁ t₂ :=
      ((continuousOn_torusXOneNorm hu1 hc1).mono hsub_12).intervalIntegrable_of_Icc ht
    have hrhs_le : ∫ s in t₁..t₂, torusXMinusOneNorm (u s) * torusXOneNorm (u s) ≤
        torusXMinusOneNorm u₀ * ∫ s in t₁..t₂, torusXOneNorm (u s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht hprod_int
        (hx1_int.const_mul _) fun s hs =>
          mul_le_mul_of_nonneg_right (hle_u₀ s (hsub_12 hs)) (torusXOneNorm_nonneg _)
    have hmul_rhs := mul_le_mul_of_nonneg_left hrhs_le (by norm_num : (0 : ℝ) ≤ 11 / 32)
    linarith
  have hdissip_total : ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) ≤
      torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) := by
    have h0T := hlyap 0 T le_rfl hT le_rfl
    rw [hu.1] at h0T
    have hnn_T : 0 ≤ torusXMinusOneNorm (u T) := torusXMinusOneNorm_nonneg _
    rw [le_div_iff₀ hgap_pos, mul_comm]
    linarith
  exact ⟨hle_u₀, hlyap, hdissip_total⟩

/-- 1D-FTC integral Grönwall inequality for continuous nonnegative functions on `[0, T]`. -/
private theorem gronwall_continuousOn_Icc {T C₀ : ℝ} (hT : 0 ≤ T)
    {α β : ℝ → ℝ}
    (hα_c : ContinuousOn α (Icc (0 : ℝ) T))
    (hβ_c : ContinuousOn β (Icc (0 : ℝ) T))
    (hα_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ α t)
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, β t ≤ C₀ + ∫ s in (0 : ℝ)..t, α s * β s) :
    ∀ t ∈ Icc (0 : ℝ) T, β t ≤ C₀ * Real.exp (∫ s in (0 : ℝ)..t, α s) := by
  have hclamp_c : Continuous (fun s : ℝ => max (0 : ℝ) (min T s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  set αc : ℝ → ℝ := α ∘ (fun s => max (0 : ℝ) (min T s))
  set βc : ℝ → ℝ := β ∘ (fun s => max (0 : ℝ) (min T s))
  have hαc_cont : Continuous αc := hα_c.comp_continuous hclamp_c (clamp_mem_Icc hT)
  have hβc_cont : Continuous βc := hβ_c.comp_continuous hclamp_c (clamp_mem_Icc hT)
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, αc s
  set J : ℝ → ℝ := fun t => C₀ + ∫ s in (0 : ℝ)..t, αc s * βc s
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (αc t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hαc_cont.intervalIntegrable 0 t)
      (hαc_cont.stronglyMeasurableAtFilter volume (nhds t)) hαc_cont.continuousAt
  have hJ_deriv : ∀ t : ℝ, HasDerivAt J (αc t * βc t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right
      ((hαc_cont.mul hβc_cont).intervalIntegrable 0 t)
      ((hαc_cont.mul hβc_cont).stronglyMeasurableAtFilter volume (nhds t))
      (hαc_cont.mul hβc_cont).continuousAt).const_add C₀
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA_deriv t).continuousAt
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun t => (hJ_deriv t).continuousAt
  set Ψ : ℝ → ℝ := fun t => J t * Real.exp (-A t)
  set Ψ' : ℝ → ℝ := fun t => αc t * (βc t - J t) * Real.exp (-A t)
  have hΨ'_cont : Continuous Ψ' :=
    (hαc_cont.mul (hβc_cont.sub hJ_cont)).mul (Real.continuous_exp.comp hA_cont.neg)
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (Ψ' t) t := by
    intro t
    have hd_exp : HasDerivAt (fun x => Real.exp (-A x)) (Real.exp (-A t) * (-αc t)) t :=
      (Real.hasDerivAt_exp _).comp t (hA_deriv t).neg
    have hd := (hJ_deriv t).mul hd_exp
    convert hd using 1
    dsimp [Ψ']; ring
  have hΨ_0 : Ψ 0 = C₀ := by
    dsimp [Ψ, J, A]; simp
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hΨ_deriv s) (hΨ'_cont.intervalIntegrable 0 t)
  rw [hΨ_0] at hftc
  have hΨ'_nonpos : ∀ s ∈ Icc (0 : ℝ) t, Ψ' s ≤ 0 := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hα_s : 0 ≤ αc s := by
      dsimp [αc]; rw [clamp_eq_of_mem_Icc hsT]; exact hα_nn s hsT
    have hβ_le_J : βc s ≤ J s := by
      dsimp [βc, J]
      rw [clamp_eq_of_mem_Icc hsT]
      refine (hineq s hsT).trans (le_of_eq ?_)
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le hs.1] at hτ
      have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans hsT.2⟩
      dsimp [αc, βc]; rw [clamp_eq_of_mem_Icc hτT]
    dsimp [Ψ']
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hα_s (by linarith))
      (le_of_lt (Real.exp_pos _))
  have hint_nonpos : ∫ s in (0 : ℝ)..t, Ψ' s ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on ht.1 (hΨ'_cont.intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume)) hΨ'_nonpos
    simpa using hle
  have hΨ_le : J t * Real.exp (-A t) ≤ C₀ := by
    dsimp [Ψ] at hftc; linarith
  have hJ_le : J t ≤ C₀ * Real.exp (A t) := by
    have hmul := mul_le_mul_of_nonneg_right hΨ_le (le_of_lt (Real.exp_pos (A t)))
    have hcancel : J t * Real.exp (-A t) * Real.exp (A t) = J t := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rwa [hcancel] at hmul
  have hβ_le_Jt : β t ≤ J t := by
    refine (hineq t ht).trans (le_of_eq ?_)
    dsimp [J]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [αc, βc]; rw [clamp_eq_of_mem_Icc hsT]
  have hA_eq : A t = ∫ s in (0 : ℝ)..t, α s := by
    dsimp [A]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [αc]; rw [clamp_eq_of_mem_Icc hsT]
  rw [← hA_eq]
  exact hβ_le_Jt.trans hJ_le

/-- **Uniform Global `𝒳⁰(𝕋³)` Bound on `[0, T]`**:
Whenever `‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ`, every `𝒳¹`-continuous mild solution on `[0, T]`
satisfies `‖u(t)‖_{𝒳⁰} ≤ ‖u₀‖_{𝒳⁰} exp(2 ‖u₀‖_{𝒳⁻¹} / (μ - (11 / 32) ‖u₀‖_{𝒳⁻¹}))` for all
`t ∈ [0, T]`. -/
private theorem mild_xZero_gronwall_on {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    {u₀ : TorusVelocity} {u : ℝ → TorusVelocity}
    (hsmall : torusXMinusOneNorm u₀ < solenoidalDualityRadius μ)
    (hu : IsTorusNavierStokesMildSolutionOn μ T u₀ u)
    (hu1 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXOne (u t))
    (hc1 : IsContinuousInXOneOn (Icc (0 : ℝ) T) u) :
    ∀ t ∈ Icc (0 : ℝ) T,
      torusXZeroNorm (u t) ≤
        torusXZeroNorm u₀ *
          Real.exp (2 * (torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀))) := by
  obtain ⟨_, hlyap, hdissip⟩ :=
    mild_xMinusOne_lyapunov_and_dissipation_on hμ hT hsmall hu hu1 hc1
  obtain ⟨hu_init, hu_reg, hu_cont0, hu_duh⟩ := hu
  have hu0 : ∀ t ∈ Icc (0 : ℝ) T, TorusSummableXZero (u t) := fun t ht => (hu_reg t ht).2.2.2
  have hu_mz : ∀ t ∈ Icc (0 : ℝ) T, IsMeanZero (u t) := fun t ht => (hu_reg t ht).1
  have hu_div : ∀ t ∈ Icc (0 : ℝ) T, IsTorusDivergenceFree (u t) := fun t ht => (hu_reg t ht).2.1
  have hx0_cont : ContinuousOn (fun t => torusXZeroNorm (u t)) (Icc (0 : ℝ) T) :=
    continuousOn_torusXZeroNorm hu0 hu_cont0
  have hx1_cont : ContinuousOn (fun t => torusXOneNorm (u t)) (Icc (0 : ℝ) T) :=
    continuousOn_torusXOneNorm hu1 hc1
  -- Integral inequality ‖u(t)‖_{𝒳⁰} ≤ ‖u₀‖_{𝒳⁰} + ∫_0^t (2 ‖u(s)‖_{𝒳¹}) ‖u(s)‖_{𝒳⁰} ds
  have hint_ineq : ∀ t ∈ Icc (0 : ℝ) T,
      torusXZeroNorm (u t) ≤
        torusXZeroNorm u₀ + ∫ s in (0 : ℝ)..t, (2 * torusXOneNorm (u s)) * torusXZeroNorm (u s) := by
    intro t ht
    have hsub_0t : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hfin : ∀ F : Finset Wavevector,
        (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u t k)) ≤
          torusXZeroNorm u₀ +
            ∫ s in (0 : ℝ)..t, (2 * torusXOneNorm (u s)) * torusXZeroNorm (u s) := by
      intro F
      have hmode : ∀ k ∈ F,
          (if k = 0 then (0 : ℝ) else cVecNorm (u t k)) ≤
            (if k = 0 then (0 : ℝ) else cVecNorm (u₀ k)) +
              ∫ s in (0 : ℝ)..t,
                if k = 0 then (0 : ℝ) else cVecNorm (torusConvectiveNonlinearity (u s) k) := by
        intro k _
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          set lam : ℝ := μ * vecNormSq (intToRealVec k)
          have hlam_nn : 0 ≤ lam := mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)
          have hu_k_c : ContinuousOn (fun τ => cVecNorm (u τ k)) (Icc (0 : ℝ) t) :=
            continuousOn_cVecNorm fun j =>
              (continuousOn_mode_of_xZero hu_mz hu0 hu_cont0 k j).mono hsub_0t
          have hf_k_c : ∀ j : Fin 3,
              ContinuousOn (fun s => torusConvectiveNonlinearity (u s) k j) (Icc (0 : ℝ) t) :=
            fun j => (continuousOn_nonlinearity_mode_of_xZero hT hu_mz hu_div hu0 hu_cont0 k j).mono
              hsub_0t
          have hduh_0 : ∀ τ ∈ Icc (0 : ℝ) t, ∀ j : Fin 3,
              u τ k j = ((Real.exp (-lam * (τ - 0)) : ℝ) : ℂ) * u 0 k j +
                ∫ s in (0 : ℝ)..τ, ((Real.exp (-lam * (τ - s)) : ℝ) : ℂ) *
                  torusConvectiveNonlinearity (u s) k j := by
            intro τ hτ j
            have hnlam : -μ * vecNormSq (intToRealVec k) = -lam := by dsimp [lam]; ring
            have hd := hu_duh τ (hsub_0t hτ) k j
            rw [sub_zero, hu_init]
            simpa only [hnlam] using hd
          have hmd := mode_duhamel_dissipation_le ht.1 hlam_nn hu_k_c hf_k_c hduh_0
          rw [hu_init] at hmd
          have hdiss_nn : 0 ≤ lam * ∫ τ in (0 : ℝ)..t, cVecNorm (u τ k) :=
            mul_nonneg hlam_nn (intervalIntegral.integral_nonneg ht.1 fun _ _ => cVecNorm_nonneg _)
          linarith
      have hsum_k := Finset.sum_le_sum hmode
      rw [Finset.sum_add_distrib] at hsum_k
      have hnl_int : ∀ k ∈ F, IntervalIntegrable
          (fun s => if k = 0 then (0 : ℝ) else cVecNorm (torusConvectiveNonlinearity (u s) k))
          volume 0 t := by
        intro k _
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]; exact intervalIntegrable_const
        · simp only [hk, ↓reduceIte]
          exact (continuousOn_cVecNorm fun j =>
            (continuousOn_nonlinearity_mode_of_xZero hT hu_mz hu_div hu0 hu_cont0 k j).mono
              hsub_0t).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_finsetSum hnl_int] at hsum_k
      have hu₀_s : TorusSummableXZero u₀ := by rw [← hu_init]; exact hu0 0 ⟨le_rfl, hT⟩
      have hu₀_le : (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (u₀ k)) ≤ torusXZeroNorm u₀ :=
        hu₀_s.sum_le_tsum F fun k _ => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]
      have hnl_sum_int : IntervalIntegrable
          (fun s => ∑ k ∈ F, if k = 0 then (0 : ℝ)
            else cVecNorm (torusConvectiveNonlinearity (u s) k)) volume 0 t := by
        have hfn : (fun s => ∑ k ∈ F, if k = 0 then (0 : ℝ)
            else cVecNorm (torusConvectiveNonlinearity (u s) k)) =
            ∑ k ∈ F, fun s => if k = 0 then (0 : ℝ)
              else cVecNorm (torusConvectiveNonlinearity (u s) k) := by
          ext s; simp
        rw [hfn]; exact IntervalIntegrable.sum F hnl_int
      have hrhs_int : IntervalIntegrable
          (fun s => (2 * torusXOneNorm (u s)) * torusXZeroNorm (u s)) volume 0 t :=
        (((continuousOn_const.mul (hx1_cont.mono hsub_0t)).mul
          (hx0_cont.mono hsub_0t))).intervalIntegrable_of_Icc ht.1
      have hnl_le : (∫ s in (0 : ℝ)..t, ∑ k ∈ F, if k = 0 then (0 : ℝ)
            else cVecNorm (torusConvectiveNonlinearity (u s) k)) ≤
          ∫ s in (0 : ℝ)..t, (2 * torusXOneNorm (u s)) * torusXZeroNorm (u s) := by
        refine intervalIntegral.integral_mono_on ht.1 hnl_sum_int hrhs_int fun s hs => ?_
        have hsT : s ∈ Icc (0 : ℝ) T := hsub_0t hs
        have hbil := torusConvectiveBilinear_finset_xZero_le
          (hu_mz s hsT) (hu_mz s hsT) (hu_div s hsT) (hu1 s hsT) (hu1 s hsT) F
        unfold torusConvectiveNonlinearity
        linarith
      linarith
    exact Real.tsum_le_of_sum_le
      (fun k => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]) hfin
  -- Apply 1D-FTC Grönwall
  have hgron := gronwall_continuousOn_Icc hT (continuousOn_const.mul hx1_cont) hx0_cont
    (fun s _ => mul_nonneg (by norm_num) (torusXOneNorm_nonneg _)) hint_ineq
  intro t ht
  refine (hgron t ht).trans ?_
  have hint_le : ∫ s in (0 : ℝ)..t, 2 * torusXOneNorm (u s) ≤
      2 * (torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub_tT : ∫ s in (0 : ℝ)..t, torusXOneNorm (u s) ≤
        ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) := by
      have h0t : IntervalIntegrable (fun s => torusXOneNorm (u s)) volume 0 t :=
        (hx1_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have htT : IntervalIntegrable (fun s => torusXOneNorm (u s)) volume t T :=
        (hx1_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      rw [← intervalIntegral.integral_add_adjacent_intervals h0t htT]
      linarith [intervalIntegral.integral_nonneg (μ := volume) ht.2
        fun s _ => torusXOneNorm_nonneg (u s)]
    exact mul_le_mul_of_nonneg_left (hsub_tT.trans hdissip) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (torusXZeroNorm_nonneg u₀)


/-! ## Local Mild Existence in `C([0, δ_*]; 𝒳¹(𝕋³))` with Uniform `𝒳⁰`-Controlled Time Step -/

private theorem exp_neg_sub_abs_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hord : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
    intro x y hx hxy
    have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hfac : Real.exp (-x) - Real.exp (-y) =
        Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      have harg : -x + -(y - x) = -y := by ring
      rw [mul_sub, mul_one, ← Real.exp_add, harg]
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - Real.exp (-(y - x)) ≤ y - x := by
      linarith [Real.add_one_le_exp (-(y - x))]
    have h2_nn : 0 ≤ 1 - Real.exp (-(y - x)) := by
      have : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [hfac]
    calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
        ≤ 1 * (y - x) := mul_le_mul h1 h2 h2_nn zero_le_one
      _ = y - x := one_mul _
  rcases le_total a b with hab | hba
  · exact hord ha hab
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]
    exact hord hb hba

private theorem linearHeatSemigroup_xOne_diff_lt {μ : ℝ} (hμ : 0 < μ)
    {z : TorusVelocity} (hz : TorusSummableXOne z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → |τ₁ - τ₂| < δ →
        torusXOneNorm (fun k j =>
          (((Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) : ℝ) : ℂ) -
            ((Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂) : ℝ) : ℂ)) * z k j) < ε := by
  set x1 : TorusVelocity → Wavevector → ℝ := fun v k =>
    if k = 0 then 0 else vecNorm (intToRealVec k) * cVecNorm (v k)
  have hx1_nn : ∀ (v : TorusVelocity) (k : Wavevector), 0 ≤ x1 v k := fun v k => by
    dsimp [x1]; split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
  obtain ⟨F, hF_spec⟩ := Filter.eventually_atTop.mp
    (hz.hasSum.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  have htail_lt : (∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 z k) < ε / 4 := by
    have hd := hF_spec F Finset.Subset.rfl
    rw [Real.dist_eq] at hd
    have hlt := (abs_lt.mp hd).1
    have h1 : Summable (fun k : Wavevector => if k ∈ F then x1 z k else 0) :=
      summable_of_ne_finset_zero (s := F) fun k hk => by simp only [hk, ↓reduceIte]
    have h2 : Summable (fun k : Wavevector => if k ∈ F then (0 : ℝ) else x1 z k) :=
      Summable.of_nonneg_of_le
        (fun k => by
          by_cases hk : k ∈ F
          · simp only [hk, ↓reduceIte]; exact le_rfl
          · simp only [hk, ↓reduceIte]; exact hx1_nn z k)
        (fun k => by
          by_cases hk : k ∈ F
          · simp only [hk, ↓reduceIte]; exact hx1_nn z k
          · simp only [hk, ↓reduceIte]; exact le_rfl)
        hz
    have hadd : (∑' k : Wavevector, if k ∈ F then x1 z k else 0) +
        (∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 z k) = torusXOneNorm z := by
      rw [← h1.tsum_add h2]
      change (∑' k : Wavevector,
        ((if k ∈ F then x1 z k else 0) + (if k ∈ F then (0 : ℝ) else x1 z k))) =
        ∑' k : Wavevector, x1 z k
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte, add_zero]
      · simp only [hk, ↓reduceIte, zero_add]
    have hfin : (∑' k : Wavevector, if k ∈ F then x1 z k else 0) = ∑ k ∈ F, x1 z k := by
      rw [tsum_eq_sum (s := F) fun k hk => by simp only [hk, ↓reduceIte]]
      exact Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte]
    unfold torusXOneNorm at hadd
    dsimp [x1] at hadd hfin
    linarith
  set CF : ℝ := ∑ k ∈ F,
    if k = 0 then (0 : ℝ)
    else vecNorm (intToRealVec k) * (μ * vecNormSq (intToRealVec k)) * cVecNorm (z k)
  have hCF_nn : 0 ≤ CF := Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (vecNorm_nonneg _)
        (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _))) (cVecNorm_nonneg _)
  set δ : ℝ := (ε / 2) / (1 + CF)
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by linarith)
  refine ⟨δ, hδ_pos, fun τ₁ τ₂ hτ₁ hτ₂ hdist => ?_⟩
  set dz : TorusVelocity := fun k j =>
    (((Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) : ℝ) : ℂ) -
      ((Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂) : ℝ) : ℂ)) * z k j
  have hdz_norm : ∀ k : Wavevector,
      cVecNorm (dz k) =
        |Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
          Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| * cVecNorm (z k) := by
    intro k
    dsimp [dz]
    rw [← Complex.ofReal_sub, cVecNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_le2 : ∀ k : Wavevector,
      |Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
        Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| ≤ 2 := by
    intro k
    have h1 : 0 < Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) := Real.exp_pos _
    have h2 : 0 < Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂) := Real.exp_pos _
    have h3 : Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ μ * vecNormSq (intToRealVec k) * τ₁ :=
          mul_nonneg (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)) hτ₁
        linarith)
    have h4 : Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ μ * vecNormSq (intToRealVec k) * τ₂ :=
          mul_nonneg (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)) hτ₂
        linarith)
    rw [abs_le]; constructor <;> linarith
  have hdz_s : TorusSummableXOne dz := by
    refine Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)])
      (fun k => ?_) (hz.mul_left 2)
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, hdz_norm k]
      calc vecNorm (intToRealVec k) *
            (|Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
              Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| * cVecNorm (z k))
          = |Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
              Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| *
            (vecNorm (intToRealVec k) * cVecNorm (z k)) := by ring
        _ ≤ 2 * (vecNorm (intToRealVec k) * cVecNorm (z k)) :=
            mul_le_mul_of_nonneg_right (hexp_le2 k)
              (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
  -- Split torusXOneNorm dz into head over F and tail outside F
  have h1_dz : Summable (fun k : Wavevector => if k ∈ F then x1 dz k else 0) :=
    summable_of_ne_finset_zero (s := F) fun k hk => by simp only [hk, ↓reduceIte]
  have h2_dz : Summable (fun k : Wavevector => if k ∈ F then (0 : ℝ) else x1 dz k) :=
    Summable.of_nonneg_of_le
      (fun k => by
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]; exact le_rfl
        · simp only [hk, ↓reduceIte]; exact hx1_nn dz k)
      (fun k => by
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]; exact hx1_nn dz k
        · simp only [hk, ↓reduceIte]; exact le_rfl)
      hdz_s
  have hsplit_dz : torusXOneNorm dz =
      (∑ k ∈ F, x1 dz k) + ∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 dz k := by
    have hadd : (∑' k : Wavevector, if k ∈ F then x1 dz k else 0) +
        (∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 dz k) = torusXOneNorm dz := by
      rw [← h1_dz.tsum_add h2_dz]
      change (∑' k : Wavevector,
        ((if k ∈ F then x1 dz k else 0) + (if k ∈ F then (0 : ℝ) else x1 dz k))) =
        ∑' k : Wavevector, x1 dz k
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte, add_zero]
      · simp only [hk, ↓reduceIte, zero_add]
    have hfin : (∑' k : Wavevector, if k ∈ F then x1 dz k else 0) = ∑ k ∈ F, x1 dz k := by
      rw [tsum_eq_sum (s := F) fun k hk => by simp only [hk, ↓reduceIte]]
      exact Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte]
    linarith
  have htail_z_s : Summable (fun k : Wavevector => if k ∈ F then (0 : ℝ) else x1 z k) :=
    Summable.of_nonneg_of_le
      (fun k => by
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]; exact le_rfl
        · simp only [hk, ↓reduceIte]; exact hx1_nn z k)
      (fun k => by
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]; exact hx1_nn z k
        · simp only [hk, ↓reduceIte]; exact le_rfl)
      hz
  have htail_dz_le : (∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 dz k) ≤
      2 * ∑' k : Wavevector, if k ∈ F then (0 : ℝ) else x1 z k := by
    rw [← tsum_mul_left]
    refine h2_dz.tsum_le_tsum (fun k => ?_) (htail_z_s.mul_left 2)
    by_cases hkF : k ∈ F
    · simp [hkF]
    · simp only [hkF, ↓reduceIte]; dsimp [x1]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte, hdz_norm k]
        calc vecNorm (intToRealVec k) *
              (|Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
                Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| * cVecNorm (z k))
            = |Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
                Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| *
              (vecNorm (intToRealVec k) * cVecNorm (z k)) := by ring
          _ ≤ 2 * (vecNorm (intToRealVec k) * cVecNorm (z k)) :=
              mul_le_mul_of_nonneg_right (hexp_le2 k)
                (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
  have hhead_dz_le : (∑ k ∈ F, x1 dz k) ≤ |τ₁ - τ₂| * CF := by
    dsimp [CF]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp [x1]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, hdz_norm k]
      set lam : ℝ := μ * vecNormSq (intToRealVec k)
      have hlam_nn : 0 ≤ lam := mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)
      have hexp_lip : |Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
          Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| ≤ lam * |τ₁ - τ₂| := by
        have h1 : -μ * vecNormSq (intToRealVec k) * τ₁ = -(lam * τ₁) := by dsimp [lam]; ring
        have h2 : -μ * vecNormSq (intToRealVec k) * τ₂ = -(lam * τ₂) := by dsimp [lam]; ring
        rw [h1, h2]
        refine (exp_neg_sub_abs_le (mul_nonneg hlam_nn hτ₁) (mul_nonneg hlam_nn hτ₂)).trans ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg hlam_nn]
      calc vecNorm (intToRealVec k) *
            (|Real.exp (-μ * vecNormSq (intToRealVec k) * τ₁) -
              Real.exp (-μ * vecNormSq (intToRealVec k) * τ₂)| * cVecNorm (z k))
          ≤ vecNorm (intToRealVec k) * ((lam * |τ₁ - τ₂|) * cVecNorm (z k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_lip (cVecNorm_nonneg _)) (vecNorm_nonneg _)
        _ = |τ₁ - τ₂| * (vecNorm (intToRealVec k) * lam * cVecNorm (z k)) := by ring
  have hhead_lt : |τ₁ - τ₂| * CF < ε / 2 := by
    calc |τ₁ - τ₂| * CF
        ≤ |τ₁ - τ₂| * (1 + CF) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < δ * (1 + CF) := mul_lt_mul_of_pos_right hdist (by linarith)
      _ = ε / 2 := by dsimp [δ]; exact div_mul_cancel₀ _ (by linarith)
  rw [hsplit_dz]
  linarith

/-- General `𝒳⁰` Duhamel convolution bound from a uniform finite-set `𝒳⁻¹` bound on the source. -/
private theorem duhamel_integral_xZero_of_finset_xm1 {μ t₁ t₂ C : ℝ}
    (hμ : 0 < μ) (ht : t₁ ≤ t₂) (hC : 0 ≤ C)
    {f : ℝ → TorusVelocity}
    (hf_c : ∀ k : Wavevector, ∀ j : Fin 3, ContinuousOn (fun s => f s k j) (Icc t₁ t₂))
    (hf_xm1 : ∀ F : Finset Wavevector, ∀ s ∈ Icc t₁ t₂,
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k) / vecNorm (intToRealVec k)) ≤ C) :
    TorusSummableXZero (fun k j =>
      ∫ s in t₁..t₂,
        ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) : ℝ) : ℂ) * f s k j) ∧
    torusXZeroNorm (fun k j =>
      ∫ s in t₁..t₂,
        ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) : ℝ) : ℂ) * f s k j) ≤
      2 * C * Real.sqrt ((t₂ - t₁) / μ) := by
  set I_f : TorusVelocity := fun k j =>
    ∫ s in t₁..t₂,
      ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) : ℝ) : ℂ) * f s k j
  have hfin : ∀ F : Finset Wavevector,
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (I_f k)) ≤
        2 * C * Real.sqrt ((t₂ - t₁) / μ) := by
    intro F
    obtain ⟨φ, hφ_cont, hφ_nn, hφ_dom, hφ_int_le⟩ :=
      exists_uniform_finset_heat_majorant hμ ht F
    have hmode : ∀ k ∈ F,
        (if k = 0 then (0 : ℝ) else cVecNorm (I_f k)) ≤
          ∫ s in t₁..t₂,
            φ s * (if k = 0 then (0 : ℝ) else cVecNorm (f s k) / vecNorm (intToRealVec k)) := by
      intro k hkF
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
        have hvec_c : ∀ j : Fin 3, ContinuousOn
            (fun s => ((Real.exp (nlam * (t₂ - s)) : ℝ) : ℂ) * f s k j) (Icc t₁ t₂) := by
          intro j
          have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t₂ - s)) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          exact hexp_c.continuousOn.mul (hf_c k j)
        refine (cVecNorm_intervalIntegral_le ht hvec_c).trans ?_
        have hlhs_i : IntervalIntegrable
            (fun s => cVecNorm (fun j => ((Real.exp (nlam * (t₂ - s)) : ℝ) : ℂ) * f s k j))
            volume t₁ t₂ := (continuousOn_cVecNorm hvec_c).intervalIntegrable_of_Icc ht
        have hrhs_i : IntervalIntegrable
            (fun s => φ s * (cVecNorm (f s k) / vecNorm (intToRealVec k))) volume t₁ t₂ :=
          (hφ_cont.mul ((continuousOn_cVecNorm (hf_c k)).div_const _)).intervalIntegrable_of_Icc ht
        refine intervalIntegral.integral_mono_on ht hlhs_i hrhs_i fun s hs => ?_
        rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
        have hkn_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt ((vecNorm_pos_iff _).mpr hkR)
        have hrew : Real.exp (nlam * (t₂ - s)) * cVecNorm (f s k) =
            (vecNorm (intToRealVec k) * Real.exp (nlam * (t₂ - s))) *
              (cVecNorm (f s k) / vecNorm (intToRealVec k)) := by
          field_simp [hkn_ne]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (hφ_dom k hkF s hs)
          (div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _))
    have hterm_c : ∀ k : Wavevector, ContinuousOn
        (fun s => φ s * (if k = 0 then (0 : ℝ) else cVecNorm (f s k) / vecNorm (intToRealVec k)))
        (Icc t₁ t₂) := by
      intro k
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, mul_zero]; exact continuousOn_const
      · simp only [hk, ↓reduceIte]
        exact hφ_cont.mul ((continuousOn_cVecNorm (hf_c k)).div_const _)
    have hsum1 : (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (I_f k)) ≤
        ∫ s in t₁..t₂,
          φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k) / vecNorm (intToRealVec k)) := by
      refine (Finset.sum_le_sum hmode).trans ?_
      rw [← intervalIntegral.integral_finsetSum fun k _ =>
        (hterm_c k).intervalIntegrable_of_Icc ht]
      exact le_of_eq (intervalIntegral.integral_congr fun s _ => (Finset.mul_sum _ _ _).symm)
    have hlhs_f_i : IntervalIntegrable
        (fun s => φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (f s k) / vecNorm (intToRealVec k))) volume t₁ t₂ := by
      have hfn : (fun s => φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (f s k) / vecNorm (intToRealVec k))) =
          ∑ k ∈ F, fun s => φ s * (if k = 0 then (0 : ℝ)
            else cVecNorm (f s k) / vecNorm (intToRealVec k)) := by
        ext s; simp [Finset.mul_sum]
      rw [hfn]; exact IntervalIntegrable.sum F fun k _ => (hterm_c k).intervalIntegrable_of_Icc ht
    have hsum2 : (∫ s in t₁..t₂,
          φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ)
            else cVecNorm (f s k) / vecNorm (intToRealVec k))) ≤
        ∫ s in t₁..t₂, φ s * C :=
      intervalIntegral.integral_mono_on ht hlhs_f_i
        ((hφ_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht)
        fun s hs => mul_le_mul_of_nonneg_left (hf_xm1 F s hs) (hφ_nn s hs)
    rw [intervalIntegral.integral_mul_const] at hsum2
    calc (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (I_f k))
        ≤ (∫ s in t₁..t₂, φ s) * C := hsum1.trans hsum2
      _ ≤ (2 * Real.sqrt ((t₂ - t₁) / μ)) * C := mul_le_mul_of_nonneg_right hφ_int_le hC
      _ = 2 * C * Real.sqrt ((t₂ - t₁) / μ) := by ring
  have hnn : ∀ k : Wavevector, 0 ≤ (if k = 0 then (0 : ℝ) else cVecNorm (I_f k)) :=
    fun k => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

/-- General `𝒳¹` Duhamel convolution bound from a uniform finite-set `𝒳⁰` bound on the source. -/
private theorem duhamel_integral_xOne_of_finset_x0 {μ t₁ t₂ C₁ : ℝ}
    (hμ : 0 < μ) (ht : t₁ ≤ t₂) (hC₁ : 0 ≤ C₁)
    {f : ℝ → TorusVelocity}
    (hf_c : ∀ k : Wavevector, ∀ j : Fin 3, ContinuousOn (fun s => f s k j) (Icc t₁ t₂))
    (hf_x0 : ∀ F : Finset Wavevector, ∀ s ∈ Icc t₁ t₂,
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k)) ≤ C₁) :
    TorusSummableXOne (fun k j =>
      ∫ s in t₁..t₂,
        ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) : ℝ) : ℂ) * f s k j) ∧
    torusXOneNorm (fun k j =>
      ∫ s in t₁..t₂,
        ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) : ℝ) : ℂ) * f s k j) ≤
      2 * C₁ * Real.sqrt ((t₂ - t₁) / μ) := by
  set I_f : TorusVelocity := fun k j =>
    ∫ s in t₁..t₂,
      ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t₂ - s)) : ℝ) : ℂ) * f s k j
  have hfin : ∀ F : Finset Wavevector,
      (∑ k ∈ F, if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (I_f k)) ≤
        2 * C₁ * Real.sqrt ((t₂ - t₁) / μ) := by
    intro F
    obtain ⟨φ, hφ_cont, hφ_nn, hφ_dom, hφ_int_le⟩ :=
      exists_uniform_finset_heat_majorant hμ ht F
    have hmode : ∀ k ∈ F,
        (if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (I_f k)) ≤
          ∫ s in t₁..t₂,
            φ s * (if k = 0 then (0 : ℝ) else cVecNorm (f s k)) := by
      intro k hkF
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
        have hvec_c : ∀ j : Fin 3, ContinuousOn
            (fun s => ((Real.exp (nlam * (t₂ - s)) : ℝ) : ℂ) * f s k j) (Icc t₁ t₂) := by
          intro j
          have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t₂ - s)) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          exact hexp_c.continuousOn.mul (hf_c k j)
        have hle_int := mul_le_mul_of_nonneg_left
          (cVecNorm_intervalIntegral_le ht hvec_c) (vecNorm_nonneg (intToRealVec k))
        rw [← intervalIntegral.integral_const_mul] at hle_int
        refine hle_int.trans ?_
        have hlhs_i : IntervalIntegrable
            (fun s => vecNorm (intToRealVec k) *
              cVecNorm (fun j => ((Real.exp (nlam * (t₂ - s)) : ℝ) : ℂ) * f s k j))
            volume t₁ t₂ :=
          (continuousOn_const.mul (continuousOn_cVecNorm hvec_c)).intervalIntegrable_of_Icc ht
        have hrhs_i : IntervalIntegrable
            (fun s => φ s * cVecNorm (f s k)) volume t₁ t₂ :=
          (hφ_cont.mul (continuousOn_cVecNorm (hf_c k))).intervalIntegrable_of_Icc ht
        refine intervalIntegral.integral_mono_on ht hlhs_i hrhs_i fun s hs => ?_
        rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hφ_dom k hkF s hs) (cVecNorm_nonneg _)
    have hterm_c : ∀ k : Wavevector, ContinuousOn
        (fun s => φ s * (if k = 0 then (0 : ℝ) else cVecNorm (f s k))) (Icc t₁ t₂) := by
      intro k
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, mul_zero]; exact continuousOn_const
      · simp only [hk, ↓reduceIte]
        exact hφ_cont.mul (continuousOn_cVecNorm (hf_c k))
    have hsum1 : (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else vecNorm (intToRealVec k) * cVecNorm (I_f k)) ≤
        ∫ s in t₁..t₂,
          φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k)) := by
      refine (Finset.sum_le_sum hmode).trans ?_
      rw [← intervalIntegral.integral_finsetSum fun k _ =>
        (hterm_c k).intervalIntegrable_of_Icc ht]
      exact le_of_eq (intervalIntegral.integral_congr fun s _ => (Finset.mul_sum _ _ _).symm)
    have hlhs_f_i : IntervalIntegrable
        (fun s => φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k)))
        volume t₁ t₂ := by
      have hfn : (fun s => φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k))) =
          ∑ k ∈ F, fun s => φ s * (if k = 0 then (0 : ℝ) else cVecNorm (f s k)) := by
        ext s; simp [Finset.mul_sum]
      rw [hfn]; exact IntervalIntegrable.sum F fun k _ => (hterm_c k).intervalIntegrable_of_Icc ht
    have hsum2 : (∫ s in t₁..t₂,
          φ s * (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f s k))) ≤
        ∫ s in t₁..t₂, φ s * C₁ :=
      intervalIntegral.integral_mono_on ht hlhs_f_i
        ((hφ_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht)
        fun s hs => mul_le_mul_of_nonneg_left (hf_x0 F s hs) (hφ_nn s hs)
    rw [intervalIntegral.integral_mul_const] at hsum2
    calc (∑ k ∈ F, if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (I_f k))
        ≤ (∫ s in t₁..t₂, φ s) * C₁ := hsum1.trans hsum2
      _ ≤ (2 * Real.sqrt ((t₂ - t₁) / μ)) * C₁ := mul_le_mul_of_nonneg_right hφ_int_le hC₁
      _ = 2 * C₁ * Real.sqrt ((t₂ - t₁) / μ) := by ring
  have hnn : ∀ k : Wavevector,
      0 ≤ (if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (I_f k)) :=
    fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

private theorem cVecNorm_nat_tsum_le {g : ℕ → Vec3C}
    (hg : ∀ j : Fin 3, Summable fun n => g n j)
    (hnorm : Summable fun n => cVecNorm (g n)) :
    cVecNorm (fun j => ∑' n : ℕ, g n j) ≤ ∑' n : ℕ, cVecNorm (g n) := by
  set V : Vec3C := fun j => ∑' n : ℕ, g n j
  by_cases hV0 : cVecNorm V = 0
  · rw [hV0]; exact tsum_nonneg fun n => cVecNorm_nonneg (g n)
  · have hV_pos : 0 < cVecNorm V := lt_of_le_of_ne (cVecNorm_nonneg V) (Ne.symm hV0)
    have hre_s : ∀ j : Fin 3, Summable fun n => (g n j).re := fun j =>
      Complex.reCLM.summable (hg j)
    have him_s : ∀ j : Fin 3, Summable fun n => (g n j).im := fun j =>
      Complex.imCLM.summable (hg j)
    have hre_sum : ∀ j : Fin 3, (V j).re = ∑' n : ℕ, (g n j).re := fun j =>
      Complex.reCLM.map_tsum (hg j)
    have him_sum : ∀ j : Fin 3, (V j).im = ∑' n : ℕ, (g n j).im := fun j =>
      Complex.imCLM.map_tsum (hg j)
    have hV_sq : cVecNorm V ^ 2 =
        ∑' n : ℕ, ∑ j : Fin 3, ((g n j).re * (V j).re + (g n j).im * (V j).im) := by
      rw [cVecNorm_sq]; unfold cVecNormSq
      have hterm : ∀ j : Fin 3, Complex.normSq (V j) =
          ∑' n : ℕ, ((g n j).re * (V j).re + (g n j).im * (V j).im) := by
        intro j
        have hns : Complex.normSq (V j) =
            (∑' n : ℕ, (g n j).re) * (V j).re + (∑' n : ℕ, (g n j).im) * (V j).im := by
          rw [Complex.normSq_apply]
          exact congrArg₂ (· + ·) (congrArg (· * (V j).re) (hre_sum j))
            (congrArg (· * (V j).im) (him_sum j))
        rw [hns, ← tsum_mul_right, ← tsum_mul_right,
          ← ((hre_s j).mul_right (V j).re).tsum_add ((him_s j).mul_right (V j).im)]
      simp_rw [hterm]
      exact (Summable.tsum_finsetSum fun j _ =>
        ((hre_s j).mul_right (V j).re).add ((him_s j).mul_right (V j).im)).symm
    have hpt : ∀ n : ℕ,
        ∑ j : Fin 3, ((g n j).re * (V j).re + (g n j).im * (V j).im) ≤
        cVecNorm (g n) * cVecNorm V := by
      intro n
      have heq : ∑ j : Fin 3, ((g n j).re * (V j).re + (g n j).im * (V j).im) =
          (cHermDot (g n) V).re := by
        unfold cHermDot
        simp [Fin.sum_univ_three, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [heq]; exact (Complex.re_le_norm _).trans (cHermDot_norm_le (g n) V)
    have hsum_lhs : Summable fun n : ℕ =>
        ∑ j : Fin 3, ((g n j).re * (V j).re + (g n j).im * (V j).im) :=
      summable_sum fun j _ =>
        ((hre_s j).mul_right (V j).re).add ((him_s j).mul_right (V j).im)
    have hle_sq : cVecNorm V ^ 2 ≤ (∑' n : ℕ, cVecNorm (g n)) * cVecNorm V := by
      rw [hV_sq, ← tsum_mul_right]
      exact hsum_lhs.tsum_le_tsum hpt (hnorm.mul_right (cVecNorm V))
    rw [sq] at hle_sq
    exact le_of_mul_le_mul_right hle_sq hV_pos

private theorem nat_succ_le_two_pow (N : ℕ) : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    rw [pow_succ]
    linarith

private theorem zero_of_le_const_mul_half_pow {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (h : ∀ N : ℕ, x ≤ C * (1 / 2 : ℝ) ^ N) : x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hx
  rw [zero_add]
  set N : ℕ := Nat.ceil (C / ε) + 1
  have hN_gt : C / ε < ((N + 1 : ℕ) : ℝ) := by
    dsimp [N]; push_cast
    linarith [Nat.le_ceil (C / ε)]
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ N ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hN_pos (nat_succ_le_two_pow N)
  calc x ≤ C * (1 / 2 : ℝ) ^ N := h N
    _ ≤ C * (1 / ((N + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC
    _ = C / ((N + 1 : ℕ) : ℝ) := mul_one_div _ _
    _ ≤ ε := by
        rw [div_le_iff₀ hN_pos]
        have hlt := (div_lt_iff₀ hε).mp hN_gt
        linarith

/-- **Local Weighted `𝒳⁰ + 𝒳¹` Banach Contraction Theorem**:
For any divergence-free, mean-zero, reality-symmetric `w₀ ∈ 𝒳¹(𝕋³)` satisfying `‖w₀‖_{𝒳⁰} ≤ M₀`,
there exists an `𝒳¹`-continuous mild Navier–Stokes solution on `[0, δ_*]` with uniform step
`δ_* = μ / (4096 (M₀ + 1)²)` depending **only** on `(μ, M₀)` and independent of `‖w₀‖_{𝒳¹}`. -/
private theorem local_mild_existence_xOne_uniform_step {μ M₀ : ℝ} (hμ : 0 < μ) (hM₀ : 0 ≤ M₀)
    {w₀ : TorusVelocity}
    (hmz₀ : IsMeanZero w₀) (hdiv₀ : IsTorusDivergenceFree w₀)
    (hreal₀ : IsTorusRealitySymmetric w₀) (hw₀_1 : TorusSummableXOne w₀)
    (hw₀_M₀ : torusXZeroNorm w₀ ≤ M₀) :
    ∃ u : ℝ → TorusVelocity,
      IsTorusNavierStokesMildSolutionOn μ (μ / (4096 * (M₀ + 1) ^ 2)) w₀ u ∧
      (∀ t ∈ Icc (0 : ℝ) (μ / (4096 * (M₀ + 1) ^ 2)), TorusSummableXOne (u t)) ∧
      IsContinuousInXOneOn (Icc (0 : ℝ) (μ / (4096 * (M₀ + 1) ^ 2))) u := by
  have hw₀_0 : TorusSummableXZero w₀ := torusSummable_zero_of_one hw₀_1
  set A : ℝ := M₀ + 1
  set B : ℝ := torusXOneNorm w₀ + 1
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith [torusXOneNorm_nonneg w₀]
  set δs : ℝ := μ / (4096 * A ^ 2)
  have hδs_pos : 0 < δs := div_pos hμ (by positivity)
  have hδs_nn : 0 ≤ δs := le_of_lt hδs_pos
  have hsqrt_δs : 2 * Real.sqrt (δs / μ) = 1 / (32 * A) := by
    have hdiv : δs / μ = (1 / (64 * A)) ^ 2 := by
      dsimp [δs]; field_simp [ne_of_gt hμ, ne_of_gt hA_pos]; ring
    rw [hdiv, Real.sqrt_sq (by positivity)]
    field_simp [ne_of_gt hA_pos]; ring
  -- Duhamel operator and admissible ball predicate on [0, δs]
  set Φ : (ℝ → TorusVelocity) → (ℝ → TorusVelocity) := fun v t k j =>
    ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * w₀ k j +
      ∫ s in (0 : ℝ)..t,
        ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
          torusConvectiveNonlinearity (v s) k j
  set Adm : (ℝ → TorusVelocity) → Prop := fun v =>
    v 0 = w₀ ∧
    (∀ t ∈ Icc (0 : ℝ) δs,
      IsMeanZero (v t) ∧ IsTorusDivergenceFree (v t) ∧
      IsTorusRealitySymmetric (v t) ∧ TorusSummableXOne (v t) ∧
      torusXZeroNorm (v t) ≤ 2 * A ∧ torusXOneNorm (v t) ≤ 2 * B) ∧
    IsContinuousInXOneOn (Icc (0 : ℝ) δs) v
  -- Step 1: Linear heat trajectory iter 0 ∈ Adm
  set uLin : ℝ → TorusVelocity := fun t k j =>
    ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * w₀ k j
  have huLin_adm : Adm uLin := by
    refine ⟨?_, ?_, ?_⟩
    · ext k j; dsimp [uLin]; simp
    · intro t ht
      have hexp_le1 : ∀ k : Wavevector,
          Real.exp (-μ * vecNormSq (intToRealVec k) * t) ≤ 1 := fun k =>
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ μ * vecNormSq (intToRealVec k) * t :=
            mul_nonneg (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)) ht.1
          linarith)
      have hmz_t : IsMeanZero (uLin t) := by
        unfold IsMeanZero; ext j; dsimp [uLin]
        have h0 : w₀ 0 j = 0 := congrFun hmz₀ j
        simp [h0]
      have hdiv_t : IsTorusDivergenceFree (uLin t) := by
        intro k
        have : realComplexDot (intToRealVec k) (uLin t k) =
            ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) *
              realComplexDot (intToRealVec k) (w₀ k) := by
          unfold realComplexDot; dsimp [uLin]; simp only [Fin.sum_univ_three]; ring
        rw [this, hdiv₀ k, mul_zero]
      have hreal_t : IsTorusRealitySymmetric (uLin t) := by
        intro k; ext j; dsimp [uLin]; unfold conjVec
        have hns : vecNormSq (intToRealVec (-k)) = vecNormSq (intToRealVec k) := by
          rw [intToRealVec_neg, ← vecNorm_sq, vecNorm_neg, vecNorm_sq]
        have hrk : w₀ (-k) j = starRingEnd ℂ (w₀ k j) := congrFun (hreal₀ k) j
        rw [hns, hrk, map_mul, Complex.conj_ofReal]
      have hx1_t : TorusSummableXOne (uLin t) := by
        refine Summable.of_nonneg_of_le
          (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)])
          (fun k => ?_) hw₀_1
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]; dsimp [uLin]
          rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          calc vecNorm (intToRealVec k) *
                (Real.exp (-μ * vecNormSq (intToRealVec k) * t) * cVecNorm (w₀ k))
              ≤ vecNorm (intToRealVec k) * (1 * cVecNorm (w₀ k)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hexp_le1 k) (cVecNorm_nonneg _)) (vecNorm_nonneg _)
            _ = vecNorm (intToRealVec k) * cVecNorm (w₀ k) := by ring
      have hx0_le : torusXZeroNorm (uLin t) ≤ 2 * A := by
        have hle : torusXZeroNorm (uLin t) ≤ torusXZeroNorm w₀ := by
          unfold torusXZeroNorm
          refine (torusSummable_zero_of_one hx1_t).tsum_le_tsum (fun k => ?_) hw₀_0
          by_cases hk : k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte]; dsimp [uLin]
            rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
            calc Real.exp (-μ * vecNormSq (intToRealVec k) * t) * cVecNorm (w₀ k)
                ≤ 1 * cVecNorm (w₀ k) := mul_le_mul_of_nonneg_right (hexp_le1 k) (cVecNorm_nonneg _)
              _ = cVecNorm (w₀ k) := one_mul _
        dsimp [A]; linarith
      have hx1_le : torusXOneNorm (uLin t) ≤ 2 * B := by
        have hle : torusXOneNorm (uLin t) ≤ torusXOneNorm w₀ := by
          unfold torusXOneNorm
          refine hx1_t.tsum_le_tsum (fun k => ?_) hw₀_1
          by_cases hk : k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte]; dsimp [uLin]
            rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
            calc vecNorm (intToRealVec k) *
                  (Real.exp (-μ * vecNormSq (intToRealVec k) * t) * cVecNorm (w₀ k))
                ≤ vecNorm (intToRealVec k) * (1 * cVecNorm (w₀ k)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hexp_le1 k) (cVecNorm_nonneg _)) (vecNorm_nonneg _)
              _ = vecNorm (intToRealVec k) * cVecNorm (w₀ k) := by ring
        dsimp [B]; linarith [torusXOneNorm_nonneg w₀]
      exact ⟨hmz_t, hdiv_t, hreal_t, hx1_t, hx0_le, hx1_le⟩
    · intro t ht ε hε
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := linearHeatSemigroup_xOne_diff_lt hμ hw₀_1 hε
      refine ⟨δ, hδ_pos, fun t' ht' hdist => ?_⟩
      have heq : uLin t' - uLin t = fun k j =>
          (((Real.exp (-μ * vecNormSq (intToRealVec k) * t') : ℝ) : ℂ) -
            ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ)) * w₀ k j := by
        ext k j; dsimp [uLin]; simp [sub_mul]
      rw [heq]
      exact hδ_spec t' t ht'.1 ht.1 hdist
  -- Step 2: Φ maps Adm into Adm
  have hΦ_self : ∀ {v : ℝ → TorusVelocity}, Adm v → Adm (Φ v) := by
    intro v ⟨hv_init, hv_reg, hv_cont1⟩
    have hv1 : ∀ s ∈ Icc (0 : ℝ) δs, TorusSummableXOne (v s) := fun s hs => (hv_reg s hs).2.2.2.1
    have hv0 : ∀ s ∈ Icc (0 : ℝ) δs, TorusSummableXZero (v s) :=
      fun s hs => torusSummable_zero_of_one (hv1 s hs)
    have hv_mz : ∀ s ∈ Icc (0 : ℝ) δs, IsMeanZero (v s) := fun s hs => (hv_reg s hs).1
    have hv_div : ∀ s ∈ Icc (0 : ℝ) δs, IsTorusDivergenceFree (v s) :=
      fun s hs => (hv_reg s hs).2.1
    have hv_real : ∀ s ∈ Icc (0 : ℝ) δs, IsTorusRealitySymmetric (v s) :=
      fun s hs => (hv_reg s hs).2.2.1
    have hv_cont0 : IsContinuousInXZeroOn (Icc (0 : ℝ) δs) v :=
      isContinuousInXZeroOn_of_xOne hv1 hv_cont1
    have hnl_c : ∀ k : Wavevector, ∀ j : Fin 3,
        ContinuousOn (fun s => torusConvectiveNonlinearity (v s) k j) (Icc (0 : ℝ) δs) :=
      fun k j => continuousOn_nonlinearity_mode_of_xZero hδs_nn hv_mz hv_div hv0 hv_cont0 k j
    have hnl_xm1_le : ∀ F : Finset Wavevector, ∀ s ∈ Icc (0 : ℝ) δs,
        (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (v s) k) / vecNorm (intToRealVec k)) ≤
          4 * A ^ 2 := by
      intro F s hs
      have h1 := torusConvectiveBilinear_finset_xMinusOne_le
        (hv_mz s hs) (hv_mz s hs) (hv_div s hs) (hv0 s hs) (hv0 s hs) F
      have hx0_s := (hv_reg s hs).2.2.2.2.1
      have hprod : torusXZeroNorm (v s) * torusXZeroNorm (v s) ≤ (2 * A) * (2 * A) :=
        mul_le_mul hx0_s hx0_s (torusXZeroNorm_nonneg _) (by positivity)
      unfold torusConvectiveNonlinearity; linarith
    have hnl_x0_le : ∀ F : Finset Wavevector, ∀ s ∈ Icc (0 : ℝ) δs,
        (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else cVecNorm (torusConvectiveNonlinearity (v s) k)) ≤ 8 * A * B := by
      intro F s hs
      have h1 := torusConvectiveBilinear_finset_xZero_le
        (hv_mz s hs) (hv_mz s hs) (hv_div s hs) (hv1 s hs) (hv1 s hs) F
      have hx0_s := (hv_reg s hs).2.2.2.2.1
      have hx1_s := (hv_reg s hs).2.2.2.2.2
      have hp1 : torusXOneNorm (v s) * torusXZeroNorm (v s) ≤ (2 * B) * (2 * A) :=
        mul_le_mul hx1_s hx0_s (torusXZeroNorm_nonneg _) (by positivity)
      have hp2 : torusXZeroNorm (v s) * torusXOneNorm (v s) ≤ (2 * A) * (2 * B) :=
        mul_le_mul hx0_s hx1_s (torusXOneNorm_nonneg _) (by positivity)
      unfold torusConvectiveNonlinearity; linarith
    have hΦ_0 : Φ v 0 = w₀ := by
      ext k j; dsimp [Φ]; simp
    have hΦ_reg : ∀ t ∈ Icc (0 : ℝ) δs,
        IsMeanZero (Φ v t) ∧ IsTorusDivergenceFree (Φ v t) ∧
        IsTorusRealitySymmetric (Φ v t) ∧ TorusSummableXOne (Φ v t) ∧
        torusXZeroNorm (Φ v t) ≤ 2 * A ∧ torusXOneNorm (Φ v t) ≤ 2 * B := by
      intro t ht
      have hsub_0t : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) δs := Icc_subset_Icc_right ht.2
      set I_t : TorusVelocity := fun k j =>
        ∫ s in (0 : ℝ)..t,
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (v s) k j
      have hΦ_split : Φ v t = uLin t + I_t := rfl
      have hmz_Φ : IsMeanZero (Φ v t) := by
        unfold IsMeanZero; ext j; dsimp [Φ]
        have hw0j : w₀ 0 j = 0 := congrFun hmz₀ j
        have hnl0 : ∀ s : ℝ, torusConvectiveNonlinearity (v s) 0 j = 0 :=
          fun s => congrFun (torusConvectiveBilinear_meanZero (v s) (v s)) j
        simp [hw0j, hnl0]
      have hdiv_Φ : IsTorusDivergenceFree (Φ v t) := by
        intro k
        have hlin_d : realComplexDot (intToRealVec k) (uLin t k) = 0 :=
          (huLin_adm.2.1 t ht).2.1 k
        have hI_d : realComplexDot (intToRealVec k) (I_t k) = 0 := by
          unfold realComplexDot; dsimp [I_t]
          simp only [Fin.sum_univ_three]
          set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
          have hint_j : ∀ j : Fin 3, IntervalIntegrable
              (fun s => (intToRealVec k j : ℂ) *
                (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                  torusConvectiveNonlinearity (v s) k j)) volume 0 t := by
            intro j
            have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp
                (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
            exact (continuousOn_const.mul
              (hexp_c.continuousOn.mul ((hnl_c k j).mono hsub_0t))).intervalIntegrable_of_Icc ht.1
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hint_j 0) (hint_j 1),
            ← intervalIntegral.integral_add ((hint_j 0).add (hint_j 1)) (hint_j 2)]
          have hzero_int : ∀ s : ℝ,
              ((intToRealVec k 0 : ℂ) *
                (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                  torusConvectiveNonlinearity (v s) k 0) +
              (intToRealVec k 1 : ℂ) *
                (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                  torusConvectiveNonlinearity (v s) k 1)) +
              (intToRealVec k 2 : ℂ) *
                (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                  torusConvectiveNonlinearity (v s) k 2) = 0 := by
            intro s
            have hdk := torusConvectiveBilinear_divFree (v s) (v s) k
            unfold torusConvectiveNonlinearity
            unfold realComplexDot at hdk
            simp only [Fin.sum_univ_three] at hdk
            calc _ = ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                  ((intToRealVec k 0 : ℂ) * torusConvectiveBilinear (v s) (v s) k 0 +
                    (intToRealVec k 1 : ℂ) * torusConvectiveBilinear (v s) (v s) k 1 +
                    (intToRealVec k 2 : ℂ) * torusConvectiveBilinear (v s) (v s) k 2) := by ring
              _ = 0 := by rw [hdk, mul_zero]
          rw [intervalIntegral.integral_congr fun s _ => hzero_int s,
            intervalIntegral.integral_zero]
        have hadd_d : realComplexDot (intToRealVec k) (Φ v t k) =
            realComplexDot (intToRealVec k) (uLin t k) +
              realComplexDot (intToRealVec k) (I_t k) := by
          rw [hΦ_split]; unfold realComplexDot; simp only [Pi.add_apply, Fin.sum_univ_three]; ring
        rw [hadd_d, hlin_d, hI_d, add_zero]
      have hreal_Φ : IsTorusRealitySymmetric (Φ v t) := by
        intro k; ext j
        have hlin_r : uLin t (-k) j = starRingEnd ℂ (uLin t k j) :=
          congrFun ((huLin_adm.2.1 t ht).2.2.1 k) j
        have hI_r : I_t (-k) j = starRingEnd ℂ (I_t k j) := by
          dsimp [I_t]
          have hns : vecNormSq (intToRealVec (-k)) = vecNormSq (intToRealVec k) := by
            rw [intToRealVec_neg, ← vecNorm_sq, vecNorm_neg, vecNorm_sq]
          rw [hns]
          set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
          have hg_i : IntervalIntegrable
              (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                torusConvectiveNonlinearity (v s) k j) volume 0 t := by
            have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp
                (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
            exact (hexp_c.continuousOn.mul ((hnl_c k j).mono hsub_0t)).intervalIntegrable_of_Icc ht.1
          have hconj_int : starRingEnd ℂ
              (∫ s in (0 : ℝ)..t, ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                torusConvectiveNonlinearity (v s) k j) =
              ∫ s in (0 : ℝ)..t, starRingEnd ℂ
                (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                  torusConvectiveNonlinearity (v s) k j) :=
            (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hg_i).symm
          rw [hconj_int]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le ht.1] at hs
          have hs_δ : s ∈ Icc (0 : ℝ) δs := hsub_0t hs
          have hr_nl := congrFun
            (torusConvectiveBilinear_realitySymmetric (hv_real s hs_δ) (hv_real s hs_δ) k) j
          unfold torusConvectiveNonlinearity
          unfold conjVec at hr_nl
          rw [hr_nl, map_mul, Complex.conj_ofReal]
        rw [hΦ_split]; unfold conjVec
        simp only [Pi.add_apply, map_add, hlin_r, hI_r]
      -- Bounds in 𝒳⁰ and 𝒳¹
      obtain ⟨hI_s0, hI_x0⟩ := duhamel_integral_xZero_of_finset_xm1 hμ ht.1 (by positivity)
        (fun k j => (hnl_c k j).mono hsub_0t)
        (fun F s hs => hnl_xm1_le F s (hsub_0t hs))
      obtain ⟨hI_s1, hI_x1⟩ := duhamel_integral_xOne_of_finset_x0 hμ ht.1 (by positivity)
        (fun k j => (hnl_c k j).mono hsub_0t)
        (fun F s hs => hnl_x0_le F s (hsub_0t hs))
      rw [sub_zero] at hI_x0 hI_x1
      change torusXZeroNorm I_t ≤ 2 * (4 * A ^ 2) * Real.sqrt (t / μ) at hI_x0
      change torusXOneNorm I_t ≤ 2 * (8 * A * B) * Real.sqrt (t / μ) at hI_x1
      have hΦ_s1 : TorusSummableXOne (Φ v t) := by
        rw [hΦ_split]; exact torusSummableXOne_add (huLin_adm.2.1 t ht).2.2.2.1 hI_s1
      have hsqrt_t_le : 2 * Real.sqrt (t / μ) ≤ 1 / (32 * A) := by
        rw [← hsqrt_δs]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht.2 (le_of_lt hμ))) (by norm_num)
      have hlin_x0_le : torusXZeroNorm (uLin t) ≤ M₀ := by
        refine (torusSummable_zero_of_one (huLin_adm.2.1 t ht).2.2.2.1).tsum_le_tsum
          (fun k => ?_) hw₀_0 |>.trans hw₀_M₀
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]; dsimp [uLin]
          rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          have h1 : Real.exp (-μ * vecNormSq (intToRealVec k) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ μ * vecNormSq (intToRealVec k) * t :=
                mul_nonneg (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)) ht.1
              linarith)
          calc Real.exp (-μ * vecNormSq (intToRealVec k) * t) * cVecNorm (w₀ k)
              ≤ 1 * cVecNorm (w₀ k) := mul_le_mul_of_nonneg_right h1 (cVecNorm_nonneg _)
            _ = cVecNorm (w₀ k) := one_mul _
      have hlin_x1_le : torusXOneNorm (uLin t) ≤ torusXOneNorm w₀ := by
        refine (huLin_adm.2.1 t ht).2.2.2.1.tsum_le_tsum (fun k => ?_) hw₀_1
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]; dsimp [uLin]
          rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
          have h1 : Real.exp (-μ * vecNormSq (intToRealVec k) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ μ * vecNormSq (intToRealVec k) * t :=
                mul_nonneg (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)) ht.1
              linarith)
          calc vecNorm (intToRealVec k) *
                (Real.exp (-μ * vecNormSq (intToRealVec k) * t) * cVecNorm (w₀ k))
              ≤ vecNorm (intToRealVec k) * (1 * cVecNorm (w₀ k)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h1 (cVecNorm_nonneg _)) (vecNorm_nonneg _)
            _ = vecNorm (intToRealVec k) * cVecNorm (w₀ k) := by ring
      have hΦ_x0_le : torusXZeroNorm (Φ v t) ≤ 2 * A := by
        rw [hΦ_split]
        have hadd := torusXZeroNorm_add_le
          (torusSummable_zero_of_one (huLin_adm.2.1 t ht).2.2.2.1) hI_s0
        have hI_le : torusXZeroNorm I_t ≤ A / 8 := by
          calc torusXZeroNorm I_t
              ≤ (4 * A ^ 2) * (2 * Real.sqrt (t / μ)) := by linarith [hI_x0]
            _ ≤ (4 * A ^ 2) * (1 / (32 * A)) :=
                mul_le_mul_of_nonneg_left hsqrt_t_le (by positivity)
            _ = A / 8 := by field_simp [ne_of_gt hA_pos]; ring
        dsimp [A] at hI_le ⊢; linarith
      have hΦ_x1_le : torusXOneNorm (Φ v t) ≤ 2 * B := by
        rw [hΦ_split]
        have hadd := torusXOneNorm_add_le (huLin_adm.2.1 t ht).2.2.2.1 hI_s1
        have hI_le : torusXOneNorm I_t ≤ B / 4 := by
          calc torusXOneNorm I_t
              ≤ (8 * A * B) * (2 * Real.sqrt (t / μ)) := by linarith [hI_x1]
            _ ≤ (8 * A * B) * (1 / (32 * A)) :=
                mul_le_mul_of_nonneg_left hsqrt_t_le (by positivity)
            _ = B / 4 := by field_simp [ne_of_gt hA_pos]; ring
        dsimp [B] at hI_le ⊢; linarith
      exact ⟨hmz_Φ, hdiv_Φ, hreal_Φ, hΦ_s1, hΦ_x0_le, hΦ_x1_le⟩
    -- Continuity of Φ v in 𝒳¹ on [0, δs] via shifted anchor t₁ = max 0 (t - Δ)
    have hΦ_cont1 : IsContinuousInXOneOn (Icc (0 : ℝ) δs) (Φ v) := by
      intro t ht ε hε
      set C₁ : ℝ := 8 * A * B
      have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
      set Δ : ℝ := (μ / 2) * ((ε / (8 * C₁)) ^ 2)
      have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
      set t₁ : ℝ := max 0 (t - Δ)
      have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
      have ht₁_le_t : t₁ ≤ t := max_le ht.1 (by linarith)
      have ht₁_mem : t₁ ∈ Icc (0 : ℝ) δs := ⟨ht₁_nn, ht₁_le_t.trans ht.2⟩
      have ht_sub_t₁ : t - t₁ ≤ Δ := by
        dsimp [t₁]
        rcases le_total 0 (t - Δ) with hge | hle
        · rw [max_eq_right hge]; linarith
        · rw [max_eq_left hle]; linarith
      obtain ⟨δ_lin, hδ_lin_pos, hδ_lin⟩ :=
        linearHeatSemigroup_xOne_diff_lt hμ (hΦ_reg t₁ ht₁_mem).2.2.2.1
          (by positivity : 0 < ε / 3)
      refine ⟨min Δ δ_lin, lt_min hΔ_pos hδ_lin_pos, fun t' ht' hdist => ?_⟩
      have hd_Δ : |t' - t| < Δ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hd_lin : |t' - t| < δ_lin := lt_of_lt_of_le hdist (min_le_right _ _)
      have ht₁_le_t' : t₁ ≤ t' := max_le ht'.1 (by linarith [(abs_lt.mp hd_Δ).1])
      have ht'_sub_t₁ : t' - t₁ ≤ 2 * Δ := by linarith [(abs_lt.mp hd_Δ).2]
      -- Decompose Φ v t' - Φ v t from anchor t₁ using duhamel_shift_identity
      set dLin : TorusVelocity := fun k j =>
        (((Real.exp (-μ * vecNormSq (intToRealVec k) * (t' - t₁)) : ℝ) : ℂ) -
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - t₁)) : ℝ) : ℂ)) * Φ v t₁ k j
      set J' : TorusVelocity := fun k j =>
        ∫ s in t₁..t',
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t' - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (v s) k j
      set Jt : TorusVelocity := fun k j =>
        ∫ s in t₁..t,
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (v s) k j
      have hdecomp : Φ v t' - Φ v t = (dLin + J') + (-Jt) := by
        ext k j
        have hsh_t := duhamel_shift_identity (c := -μ * vecNormSq (intToRealVec k))
          ht₁_nn ht₁_le_t ((hnl_c k j).mono (Icc_subset_Icc_right ht.2))
          (rfl : Φ v t₁ k j = _) (rfl : Φ v t k j = _)
        have hsh_t' := duhamel_shift_identity (c := -μ * vecNormSq (intToRealVec k))
          ht₁_nn ht₁_le_t' ((hnl_c k j).mono (Icc_subset_Icc_right ht'.2))
          (rfl : Φ v t₁ k j = _) (rfl : Φ v t' k j = _)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        rw [hsh_t', hsh_t]
        dsimp [dLin, J', Jt]; ring
      have hsub_1t' : Icc t₁ t' ⊆ Icc (0 : ℝ) δs := fun s hs => ⟨ht₁_nn.trans hs.1, hs.2.trans ht'.2⟩
      have hsub_1t : Icc t₁ t ⊆ Icc (0 : ℝ) δs := fun s hs => ⟨ht₁_nn.trans hs.1, hs.2.trans ht.2⟩
      obtain ⟨hJ'_s1, hJ'_x1⟩ := duhamel_integral_xOne_of_finset_x0 hμ ht₁_le_t' (le_of_lt hC₁_pos)
        (fun k j => (hnl_c k j).mono hsub_1t')
        (fun F s hs => hnl_x0_le F s (hsub_1t' hs))
      obtain ⟨hJt_s1, hJt_x1⟩ := duhamel_integral_xOne_of_finset_x0 hμ ht₁_le_t (le_of_lt hC₁_pos)
        (fun k j => (hnl_c k j).mono hsub_1t)
        (fun F s hs => hnl_x0_le F s (hsub_1t hs))
      have hdLin_s1 : TorusSummableXOne dLin := by
        have heq_d : dLin = ((Φ v t' - Φ v t) - J') + Jt := by
          rw [hdecomp]; ext k j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
        rw [heq_d]
        exact torusSummableXOne_add
          (torusSummableXOne_sub
            (torusSummableXOne_sub (hΦ_reg t' ht').2.2.2.1 (hΦ_reg t ht).2.2.2.1) hJ'_s1)
          hJt_s1
      have hdLin_lt : torusXOneNorm dLin < ε / 3 := by
        have hdiff_eq : |(t' - t₁) - (t - t₁)| = |t' - t| := by
          have : (t' - t₁) - (t - t₁) = t' - t := by ring
          rw [this]
        exact hδ_lin (t' - t₁) (t - t₁) (sub_nonneg.mpr ht₁_le_t') (sub_nonneg.mpr ht₁_le_t)
          (by rwa [hdiff_eq])
      have h2Δ_sqrt : 2 * C₁ * Real.sqrt ((2 * Δ) / μ) = ε / 4 := by
        have hdiv : (2 * Δ) / μ = (ε / (8 * C₁)) ^ 2 := by
          dsimp [Δ]; field_simp [ne_of_gt hμ]
        rw [hdiv, Real.sqrt_sq (by positivity)]
        field_simp [ne_of_gt hC₁_pos]; norm_num
      have hJ'_lt : torusXOneNorm J' < ε / 3 := by
        have hle : torusXOneNorm J' ≤ ε / 4 := by
          rw [← h2Δ_sqrt]
          refine hJ'_x1.trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht'_sub_t₁ (le_of_lt hμ)))
            (by positivity)
        linarith
      have hJt_lt : torusXOneNorm Jt < ε / 3 := by
        have hle : torusXOneNorm Jt ≤ ε / 4 := by
          rw [← h2Δ_sqrt]
          refine hJt_x1.trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (ht_sub_t₁.trans (by linarith : Δ ≤ 2 * Δ)) (le_of_lt hμ)))
            (by positivity)
        linarith
      rw [hdecomp]
      have htri1 := torusXOneNorm_add_le (torusSummableXOne_add hdLin_s1 hJ'_s1)
        (torusSummableXOne_neg hJt_s1)
      have htri2 := torusXOneNorm_add_le hdLin_s1 hJ'_s1
      rw [torusXOneNorm_neg] at htri1
      linarith
    exact ⟨hΦ_0, hΦ_reg, hΦ_cont1⟩
  -- Step 3: Weighted Banach contraction with factor 1 / 2 on Adm
  set distW : (ℝ → TorusVelocity) → (ℝ → TorusVelocity) → ℝ → ℝ := fun v₁ v₂ t =>
    torusXZeroNorm (v₁ t - v₂ t) / A + torusXOneNorm (v₁ t - v₂ t) / B
  have hΦ_contract : ∀ {v₁ v₂ : ℝ → TorusVelocity} {D : ℝ},
      Adm v₁ → Adm v₂ → 0 ≤ D →
      (∀ s ∈ Icc (0 : ℝ) δs, distW v₁ v₂ s ≤ D) →
      ∀ t ∈ Icc (0 : ℝ) δs, distW (Φ v₁) (Φ v₂) t ≤ (1 / 2 : ℝ) * D := by
    intro v₁ v₂ D hv₁ hv₂ hD hdist_le t ht
    have hsub_0t : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) δs := Icc_subset_Icc_right ht.2
    have hx0_diff : ∀ s ∈ Icc (0 : ℝ) δs, torusXZeroNorm (v₁ s - v₂ s) ≤ A * D := by
      intro s hs
      have h1 := hdist_le s hs
      dsimp [distW] at h1
      have hnn1 : 0 ≤ torusXOneNorm (v₁ s - v₂ s) / B :=
        div_nonneg (torusXOneNorm_nonneg _) (le_of_lt hB_pos)
      have hle : torusXZeroNorm (v₁ s - v₂ s) / A ≤ D := by linarith
      linarith [(div_le_iff₀ hA_pos).mp hle]
    have hx1_diff : ∀ s ∈ Icc (0 : ℝ) δs, torusXOneNorm (v₁ s - v₂ s) ≤ B * D := by
      intro s hs
      have h1 := hdist_le s hs
      dsimp [distW] at h1
      have hnn0 : 0 ≤ torusXZeroNorm (v₁ s - v₂ s) / A :=
        div_nonneg (torusXZeroNorm_nonneg _) (le_of_lt hA_pos)
      have hle : torusXOneNorm (v₁ s - v₂ s) / B ≤ D := by linarith
      linarith [(div_le_iff₀ hB_pos).mp hle]
    set f_diff : ℝ → TorusVelocity := fun s =>
      torusConvectiveNonlinearity (v₁ s) - torusConvectiveNonlinearity (v₂ s)
    have hf_diff_c : ∀ k : Wavevector, ∀ j : Fin 3,
        ContinuousOn (fun s => f_diff s k j) (Icc (0 : ℝ) t) := by
      intro k j
      have hc1 := continuousOn_nonlinearity_mode_of_xZero hδs_nn
        (fun s hs => (hv₁.2.1 s hs).1) (fun s hs => (hv₁.2.1 s hs).2.1)
        (fun s hs => torusSummable_zero_of_one (hv₁.2.1 s hs).2.2.2.1)
        (isContinuousInXZeroOn_of_xOne (fun s hs => (hv₁.2.1 s hs).2.2.2.1) hv₁.2.2) k j
      have hc2 := continuousOn_nonlinearity_mode_of_xZero hδs_nn
        (fun s hs => (hv₂.2.1 s hs).1) (fun s hs => (hv₂.2.1 s hs).2.1)
        (fun s hs => torusSummable_zero_of_one (hv₂.2.1 s hs).2.2.2.1)
        (isContinuousInXZeroOn_of_xOne (fun s hs => (hv₂.2.1 s hs).2.2.2.1) hv₂.2.2) k j
      exact (hc1.sub hc2).mono hsub_0t
    have hΦ_diff_eq : Φ v₁ t - Φ v₂ t = fun k j =>
        ∫ s in (0 : ℝ)..t,
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) * f_diff s k j := by
      ext k j
      dsimp [Φ, f_diff]
      set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
      have hc1 := (continuousOn_nonlinearity_mode_of_xZero hδs_nn
        (fun s hs => (hv₁.2.1 s hs).1) (fun s hs => (hv₁.2.1 s hs).2.1)
        (fun s hs => torusSummable_zero_of_one (hv₁.2.1 s hs).2.2.2.1)
        (isContinuousInXZeroOn_of_xOne (fun s hs => (hv₁.2.1 s hs).2.2.2.1) hv₁.2.2) k j).mono hsub_0t
      have hc2 := (continuousOn_nonlinearity_mode_of_xZero hδs_nn
        (fun s hs => (hv₂.2.1 s hs).1) (fun s hs => (hv₂.2.1 s hs).2.1)
        (fun s hs => torusSummable_zero_of_one (hv₂.2.1 s hs).2.2.2.1)
        (isContinuousInXZeroOn_of_xOne (fun s hs => (hv₂.2.1 s hs).2.2.2.1) hv₂.2.2) k j).mono hsub_0t
      have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      have hi1 : IntervalIntegrable
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (v₁ s) k j) volume 0 t :=
        (hexp_c.continuousOn.mul hc1).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (v₂ s) k j) volume 0 t :=
        (hexp_c.continuousOn.mul hc2).intervalIntegrable_of_Icc ht.1
      have hsub_i := (intervalIntegral.integral_sub hi1 hi2).symm
      have hcongr : (∫ s in (0 : ℝ)..t,
          (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) * torusConvectiveNonlinearity (v₁ s) k j -
            ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) * torusConvectiveNonlinearity (v₂ s) k j)) =
          ∫ s in (0 : ℝ)..t,
            ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
              (torusConvectiveNonlinearity (v₁ s) k j -
                torusConvectiveNonlinearity (v₂ s) k j) :=
        intervalIntegral.integral_congr fun s _ => by ring
      rw [← hcongr, ← hsub_i]; ring
    have hf_xm1_le : ∀ F : Finset Wavevector, ∀ s ∈ Icc (0 : ℝ) t,
        (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f_diff s k) / vecNorm (intToRealVec k)) ≤
          4 * A ^ 2 * D := by
      intro F s hs
      have hsδ : s ∈ Icc (0 : ℝ) δs := hsub_0t hs
      have hlip := torusConvectiveNonlinearity_finset_sub_xMinusOne_le
        (hv₁.2.1 s hsδ).1 (hv₂.2.1 s hsδ).1 (hv₁.2.1 s hsδ).2.1 (hv₂.2.1 s hsδ).2.1
        (torusSummable_zero_of_one (hv₁.2.1 s hsδ).2.2.2.1)
        (torusSummable_zero_of_one (hv₂.2.1 s hsδ).2.2.2.1) F
      have hsum0 : torusXZeroNorm (v₁ s) + torusXZeroNorm (v₂ s) ≤ 4 * A := by
        linarith [(hv₁.2.1 s hsδ).2.2.2.2.1, (hv₂.2.1 s hsδ).2.2.2.2.1]
      calc (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f_diff s k) / vecNorm (intToRealVec k))
          ≤ (torusXZeroNorm (v₁ s) + torusXZeroNorm (v₂ s)) * torusXZeroNorm (v₁ s - v₂ s) := hlip
        _ ≤ (4 * A) * (A * D) :=
            mul_le_mul hsum0 (hx0_diff s hsδ) (torusXZeroNorm_nonneg _) (by positivity)
        _ = 4 * A ^ 2 * D := by ring
    have hf_x0_le : ∀ F : Finset Wavevector, ∀ s ∈ Icc (0 : ℝ) t,
        (∑ k ∈ F, if k = 0 then (0 : ℝ) else cVecNorm (f_diff s k)) ≤ 8 * A * B * D := by
      intro F s hs
      have hsδ : s ∈ Icc (0 : ℝ) δs := hsub_0t hs
      have hlip := torusConvectiveNonlinearity_finset_sub_xZero_le
        (hv₁.2.1 s hsδ).1 (hv₂.2.1 s hsδ).1 (hv₁.2.1 s hsδ).2.1 (hv₂.2.1 s hsδ).2.1
        (hv₁.2.1 s hsδ).2.2.2.1 (hv₂.2.1 s hsδ).2.2.2.1 F
      have hsum0 : torusXZeroNorm (v₁ s) + torusXZeroNorm (v₂ s) ≤ 4 * A := by
        linarith [(hv₁.2.1 s hsδ).2.2.2.2.1, (hv₂.2.1 s hsδ).2.2.2.2.1]
      have hsum1 : torusXOneNorm (v₁ s) + torusXOneNorm (v₂ s) ≤ 4 * B := by
        linarith [(hv₁.2.1 s hsδ).2.2.2.2.2, (hv₂.2.1 s hsδ).2.2.2.2.2]
      have hp1 : (torusXZeroNorm (v₁ s) + torusXZeroNorm (v₂ s)) *
          torusXOneNorm (v₁ s - v₂ s) ≤ (4 * A) * (B * D) :=
        mul_le_mul hsum0 (hx1_diff s hsδ) (torusXOneNorm_nonneg _) (by positivity)
      have hp2 : (torusXOneNorm (v₁ s) + torusXOneNorm (v₂ s)) *
          torusXZeroNorm (v₁ s - v₂ s) ≤ (4 * B) * (A * D) :=
        mul_le_mul hsum1 (hx0_diff s hsδ) (torusXZeroNorm_nonneg _) (by positivity)
      linarith
    obtain ⟨_, hdiff_x0⟩ := duhamel_integral_xZero_of_finset_xm1 hμ ht.1 (by positivity)
      hf_diff_c hf_xm1_le
    obtain ⟨_, hdiff_x1⟩ := duhamel_integral_xOne_of_finset_x0 hμ ht.1 (by positivity)
      hf_diff_c hf_x0_le
    rw [sub_zero, ← hΦ_diff_eq] at hdiff_x0 hdiff_x1
    have hsqrt_t_le : 2 * Real.sqrt (t / μ) ≤ 1 / (32 * A) := by
      rw [← hsqrt_δs]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht.2 (le_of_lt hμ))) (by norm_num)
    have h1 : torusXZeroNorm (Φ v₁ t - Φ v₂ t) / A ≤ (1 / 8 : ℝ) * D := by
      rw [div_le_iff₀ hA_pos]
      calc torusXZeroNorm (Φ v₁ t - Φ v₂ t)
          ≤ (4 * A ^ 2 * D) * (2 * Real.sqrt (t / μ)) := by linarith [hdiff_x0]
        _ ≤ (4 * A ^ 2 * D) * (1 / (32 * A)) :=
            mul_le_mul_of_nonneg_left hsqrt_t_le (by positivity)
        _ = (1 / 8 : ℝ) * D * A := by field_simp [ne_of_gt hA_pos]; ring
    have h2 : torusXOneNorm (Φ v₁ t - Φ v₂ t) / B ≤ (1 / 4 : ℝ) * D := by
      rw [div_le_iff₀ hB_pos]
      calc torusXOneNorm (Φ v₁ t - Φ v₂ t)
          ≤ (8 * A * B * D) * (2 * Real.sqrt (t / μ)) := by linarith [hdiff_x1]
        _ ≤ (8 * A * B * D) * (1 / (32 * A)) :=
            mul_le_mul_of_nonneg_left hsqrt_t_le (by positivity)
        _ = (1 / 4 : ℝ) * D * B := by field_simp [ne_of_gt hA_pos]; ring
    dsimp [distW]; linarith
  -- Step 4: Picard iteration and telescoping series fixed point
  let iter : ℕ → ℝ → TorusVelocity := fun n => Nat.rec uLin (fun _ prev => Φ prev) n
  have hiter_zero : iter 0 = uLin := rfl
  have hiter_succ : ∀ n : ℕ, iter (n + 1) = Φ (iter n) := fun _ => rfl
  have hiter_adm : ∀ n : ℕ, Adm (iter n) := by
    intro n; induction n with
    | zero => exact huLin_adm
    | succ n ih => rw [hiter_succ]; exact hΦ_self ih
  have hiter_dist : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) δs,
      distW (iter (n + 1)) (iter n) t ≤ 8 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, mul_one]
      have h1 := hiter_adm 1
      have h0 := hiter_adm 0
      have hx0_le : torusXZeroNorm (iter 1 t - iter 0 t) ≤ 4 * A := by
        have htri := torusXZeroNorm_add_le
          (torusSummable_zero_of_one (h1.2.1 t ht).2.2.2.1)
          (torusSummableXZero_neg (torusSummable_zero_of_one (h0.2.1 t ht).2.2.2.1))
        rw [torusXZeroNorm_neg] at htri
        have : iter 1 t - iter 0 t = iter 1 t + -iter 0 t := rfl
        rw [this]
        linarith [(h1.2.1 t ht).2.2.2.2.1, (h0.2.1 t ht).2.2.2.2.1]
      have hx1_le : torusXOneNorm (iter 1 t - iter 0 t) ≤ 4 * B := by
        have htri := torusXOneNorm_add_le
          (h1.2.1 t ht).2.2.2.1 (torusSummableXOne_neg (h0.2.1 t ht).2.2.2.1)
        rw [torusXOneNorm_neg] at htri
        have : iter 1 t - iter 0 t = iter 1 t + -iter 0 t := rfl
        rw [this]
        linarith [(h1.2.1 t ht).2.2.2.2.2, (h0.2.1 t ht).2.2.2.2.2]
      dsimp [distW]
      have hd0 : torusXZeroNorm (iter 1 t - iter 0 t) / A ≤ 4 :=
        (div_le_iff₀ hA_pos).mpr (by linarith)
      have hd1 : torusXOneNorm (iter 1 t - iter 0 t) / B ≤ 4 :=
        (div_le_iff₀ hB_pos).mpr (by linarith)
      linarith
    | succ n ih =>
      intro t ht
      rw [hiter_succ (n + 1), hiter_succ n, pow_succ]
      have hc := hΦ_contract (hiter_adm (n + 1)) (hiter_adm n) (by positivity) ih t ht
      linarith
  have hiter_x0_step : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) δs,
      torusXZeroNorm (iter (n + 1) t - iter n t) ≤ 8 * A * (1 / 2 : ℝ) ^ n := by
    intro n t ht
    have hd := hiter_dist n t ht
    dsimp [distW] at hd
    have hnn1 : 0 ≤ torusXOneNorm (iter (n + 1) t - iter n t) / B :=
      div_nonneg (torusXOneNorm_nonneg _) (le_of_lt hB_pos)
    have hle : torusXZeroNorm (iter (n + 1) t - iter n t) / A ≤ 8 * (1 / 2 : ℝ) ^ n := by linarith
    have hm := (div_le_iff₀ hA_pos).mp hle
    linarith
  have hiter_x1_step : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) δs,
      torusXOneNorm (iter (n + 1) t - iter n t) ≤ 8 * B * (1 / 2 : ℝ) ^ n := by
    intro n t ht
    have hd := hiter_dist n t ht
    dsimp [distW] at hd
    have hnn0 : 0 ≤ torusXZeroNorm (iter (n + 1) t - iter n t) / A :=
      div_nonneg (torusXZeroNorm_nonneg _) (le_of_lt hA_pos)
    have hle : torusXOneNorm (iter (n + 1) t - iter n t) / B ≤ 8 * (1 / 2 : ℝ) ^ n := by linarith
    have hm := (div_le_iff₀ hB_pos).mp hle
    linarith
  -- Telescoping limit u t k j = iter 0 t k j + ∑' n, (iter (n + 1) t k j - iter n t k j)
  set u : ℝ → TorusVelocity := fun t k j =>
    iter 0 t k j + ∑' n : ℕ, (iter (n + 1) t k j - iter n t k j)
  have hdiff_coord_s : ∀ t ∈ Icc (0 : ℝ) δs, ∀ k : Wavevector, ∀ j : Fin 3,
      Summable fun n : ℕ => iter (n + 1) t k j - iter n t k j := by
    intro t ht k j
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left (8 * A)) fun n => ?_
    have hmz_d : IsMeanZero (iter (n + 1) t - iter n t) := by
      change iter (n + 1) t 0 - iter n t 0 = 0
      rw [((hiter_adm (n + 1)).2.1 t ht).1, ((hiter_adm n).2.1 t ht).1, sub_self]
    have hs0_d : TorusSummableXZero (iter (n + 1) t - iter n t) :=
      torusSummableXZero_sub
        (torusSummable_zero_of_one ((hiter_adm (n + 1)).2.1 t ht).2.2.2.1)
        (torusSummable_zero_of_one ((hiter_adm n).2.1 t ht).2.2.2.1)
    exact (coord_norm_le_cVecNorm ((iter (n + 1) t - iter n t) k) j).trans
      ((cVecNorm_le_torusXZeroNorm hmz_d hs0_d k).trans (hiter_x0_step n t ht))
  have hu_sub_iter : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) δs, ∀ k : Wavevector, ∀ j : Fin 3,
      (u t - iter N t) k j =
        ∑' m : ℕ, (iter (m + N + 1) t k j - iter (m + N) t k j) := by
    intro N t ht k j
    simp only [Pi.sub_apply]
    dsimp [u]
    rw [← (hdiff_coord_s t ht k j).sum_add_tsum_nat_add N]
    have htel : iter 0 t k j +
        ∑ i ∈ Finset.range N, (iter (i + 1) t k j - iter i t k j) = iter N t k j := by
      rw [Finset.sum_range_sub (fun i => iter i t k j) N]; ring
    have hadd_eq : iter 0 t k j +
        ((∑ i ∈ Finset.range N, (iter (i + 1) t k j - iter i t k j)) +
          ∑' i : ℕ, (iter (i + N + 1) t k j - iter (i + N) t k j)) =
        (iter 0 t k j + ∑ i ∈ Finset.range N, (iter (i + 1) t k j - iter i t k j)) +
          ∑' i : ℕ, (iter (i + N + 1) t k j - iter (i + N) t k j) := by ring
    rw [hadd_eq, htel]; ring
  -- Uniform 𝒳¹ tail bound: torusXOneNorm (u t - iter N t) ≤ 16 * B * (1 / 2) ^ N
  have hu_tail_x1 : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) δs,
      TorusSummableXOne (u t - iter N t) ∧
      torusXOneNorm (u t - iter N t) ≤ 16 * B * (1 / 2 : ℝ) ^ N := by
    intro N t ht
    have hfin : ∀ F : Finset Wavevector,
        (∑ k ∈ F, if k = 0 then (0 : ℝ)
          else vecNorm (intToRealVec k) * cVecNorm ((u t - iter N t) k)) ≤
          16 * B * (1 / 2 : ℝ) ^ N := by
      intro F
      set g : Wavevector → ℕ → ℝ := fun k m =>
        if k = 0 then 0
        else vecNorm (intToRealVec k) *
          cVecNorm ((iter (m + N + 1) t - iter (m + N) t) k)
      have hg_s : ∀ k : Wavevector, Summable (g k) := by
        intro k; dsimp [g]
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          refine Summable.of_nonneg_of_le
            (fun _ => mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
            (fun m => ?_)
            ((summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ N)).mul_left (8 * B))
          have hle_tsum : vecNorm (intToRealVec k) *
              cVecNorm ((iter (m + N + 1) t - iter (m + N) t) k) ≤
              torusXOneNorm (iter (m + N + 1) t - iter (m + N) t) := by
            have hs1 := torusSummableXOne_sub
              ((hiter_adm (m + N + 1)).2.1 t ht).2.2.2.1
              ((hiter_adm (m + N)).2.1 t ht).2.2.2.1
            have hle := hs1.le_tsum k fun q _ => by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
            simpa [torusXOneNorm, hk] using hle
          refine hle_tsum.trans ?_
          calc torusXOneNorm (iter (m + N + 1) t - iter (m + N) t)
              ≤ 8 * B * (1 / 2 : ℝ) ^ (m + N) := hiter_x1_step (m + N) t ht
            _ = 8 * B * ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ m) := by rw [pow_add]; ring
      have hmode : ∀ k ∈ F,
          (if k = 0 then (0 : ℝ)
            else vecNorm (intToRealVec k) * cVecNorm ((u t - iter N t) k)) ≤
            ∑' m : ℕ, g k m := by
        intro k _
        dsimp [g]
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hvec_eq : u t k - iter N t k = fun j =>
              ∑' m : ℕ, (iter (m + N + 1) t k j - iter (m + N) t k j) := by
            ext j; exact hu_sub_iter N t ht k j
          have hcoord_s : ∀ j : Fin 3,
              Summable fun m : ℕ => iter (m + N + 1) t k j - iter (m + N) t k j :=
            fun j => (hdiff_coord_s t ht k j).comp_injective (add_left_injective N)
          have hnorm_s : Summable fun m : ℕ =>
              cVecNorm (iter (m + N + 1) t k - iter (m + N) t k) := by
            have hgk := hg_s k
            simp only [g, hk, ↓reduceIte] at hgk
            have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
            have hkn_pos : 0 < vecNorm (intToRealVec k) := (vecNorm_pos_iff _).mpr hkR
            simpa [ne_of_gt hkn_pos] using hgk.mul_left (1 / vecNorm (intToRealVec k))
          change vecNorm (intToRealVec k) * cVecNorm (u t k - iter N t k) ≤
            ∑' m : ℕ, vecNorm (intToRealVec k) *
              cVecNorm (iter (m + N + 1) t k - iter (m + N) t k)
          rw [hvec_eq]
          refine (mul_le_mul_of_nonneg_left
            (cVecNorm_nat_tsum_le (g := fun m => iter (m + N + 1) t k - iter (m + N) t k)
              hcoord_s hnorm_s)
            (vecNorm_nonneg _)).trans (le_of_eq tsum_mul_left.symm)
      have hstep1 := (Finset.sum_le_sum hmode).trans
        (le_of_eq (Summable.tsum_finsetSum fun k _ => hg_s k).symm)
      refine hstep1.trans ?_
      have hgeom_sum : (∑' m : ℕ, 8 * B * (1 / 2 : ℝ) ^ (m + N)) = 16 * B * (1 / 2 : ℝ) ^ N := by
        have hrew : (fun m : ℕ => 8 * B * (1 / 2 : ℝ) ^ (m + N)) =
            fun m => (8 * B * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ m := by
          ext m; rw [pow_add]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_two]; ring
      rw [← hgeom_sum]
      refine (summable_sum (s := F) fun k _ => hg_s k).tsum_le_tsum (fun m => ?_)
        (by
          have : (fun m : ℕ => 8 * B * (1 / 2 : ℝ) ^ (m + N)) =
              fun m => (8 * B * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ m := by
            ext m; rw [pow_add]; ring
          rw [this]; exact summable_geometric_two.mul_left _)
      have hs1_m := torusSummableXOne_sub
        ((hiter_adm (m + N + 1)).2.1 t ht).2.2.2.1
        ((hiter_adm (m + N)).2.1 t ht).2.2.2.1
      exact (hs1_m.sum_le_tsum F fun k _ => by
        dsimp [g]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]).trans
        (hiter_x1_step (m + N) t ht)
    have hnn : ∀ k : Wavevector, 0 ≤ (if k = 0 then (0 : ℝ)
        else vecNorm (intToRealVec k) * cVecNorm ((u t - iter N t) k)) :=
      fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
    exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩
  -- Deduce regularity, continuity, and fixed-point identity for u
  have hu1 : ∀ t ∈ Icc (0 : ℝ) δs, TorusSummableXOne (u t) := by
    intro t ht
    have : u t = (u t - iter 0 t) + iter 0 t := by ext k j; simp
    rw [this]
    exact torusSummableXOne_add (hu_tail_x1 0 t ht).1 ((hiter_adm 0).2.1 t ht).2.2.2.1
  have hu0 : ∀ t ∈ Icc (0 : ℝ) δs, TorusSummableXZero (u t) :=
    fun t ht => torusSummable_zero_of_one (hu1 t ht)
  have hu_init : u 0 = w₀ := by
    ext k j
    dsimp [u]
    have h0_eq : ∀ n : ℕ, iter n 0 = w₀ := fun n => (hiter_adm n).1
    simp [h0_eq]
  have hu_mz : ∀ t ∈ Icc (0 : ℝ) δs, IsMeanZero (u t) := by
    intro t ht; unfold IsMeanZero; ext j; dsimp [u]
    have h0_n : ∀ n : ℕ, iter n t 0 j = 0 :=
      fun n => congrFun ((hiter_adm n).2.1 t ht).1 j
    simp [h0_n]
  have hu_div : ∀ t ∈ Icc (0 : ℝ) δs, IsTorusDivergenceFree (u t) := by
    intro t ht k
    by_cases hk : k = 0
    · subst hk; simp [intToRealVec_zero, realComplexDot]
    · suffices hnorm0 : ‖realComplexDot (intToRealVec k) (u t k)‖ = 0 from
        norm_eq_zero.mp hnorm0
      refine zero_of_le_const_mul_half_pow (norm_nonneg _)
        (mul_nonneg (vecNorm_nonneg (intToRealVec k)) (by positivity : (0 : ℝ) ≤ 16 * B))
        fun N => ?_
      have heq_dot : realComplexDot (intToRealVec k) (u t k) =
          realComplexDot (intToRealVec k) ((u t - iter N t) k) := by
        have : realComplexDot (intToRealVec k) (u t k) =
            realComplexDot (intToRealVec k) ((u t - iter N t) k) +
              realComplexDot (intToRealVec k) (iter N t k) := by
          unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
        rw [this, ((hiter_adm N).2.1 t ht).2.1 k, add_zero]
      rw [heq_dot]
      have hmz_sub : IsMeanZero (u t - iter N t) := by
        change u t 0 - iter N t 0 = 0
        rw [hu_mz t ht, ((hiter_adm N).2.1 t ht).1, sub_self]
      calc ‖realComplexDot (intToRealVec k) ((u t - iter N t) k)‖
          ≤ vecNorm (intToRealVec k) * cVecNorm ((u t - iter N t) k) :=
            realComplexDot_norm_le _ _
        _ ≤ vecNorm (intToRealVec k) * torusXZeroNorm (u t - iter N t) :=
            mul_le_mul_of_nonneg_left
              (cVecNorm_le_torusXZeroNorm hmz_sub
                (torusSummable_zero_of_one (hu_tail_x1 N t ht).1) k)
              (vecNorm_nonneg _)
        _ ≤ vecNorm (intToRealVec k) * torusXOneNorm (u t - iter N t) :=
            mul_le_mul_of_nonneg_left
              (torusXZeroNorm_le_torusXOneNorm (hu_tail_x1 N t ht).1) (vecNorm_nonneg _)
        _ ≤ vecNorm (intToRealVec k) * (16 * B * (1 / 2 : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_left (hu_tail_x1 N t ht).2 (vecNorm_nonneg _)
        _ = (vecNorm (intToRealVec k) * (16 * B)) * (1 / 2 : ℝ) ^ N := by ring
  have hu_real : ∀ t ∈ Icc (0 : ℝ) δs, IsTorusRealitySymmetric (u t) := by
    intro t ht k; ext j; unfold conjVec
    suffices hnorm0 : ‖u t (-k) j - starRingEnd ℂ (u t k j)‖ = 0 from
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    refine zero_of_le_const_mul_half_pow (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 32 * B)
      fun N => ?_
    have hr_N : iter N t (-k) j = starRingEnd ℂ (iter N t k j) :=
      congrFun (((hiter_adm N).2.1 t ht).2.2.1 k) j
    have hsplit : u t (-k) j - starRingEnd ℂ (u t k j) =
        (u t - iter N t) (-k) j - starRingEnd ℂ ((u t - iter N t) k j) := by
      simp only [Pi.sub_apply, map_sub]; rw [hr_N]; ring
    rw [hsplit]
    have hmz_sub : IsMeanZero (u t - iter N t) := by
      change u t 0 - iter N t 0 = 0
      rw [hu_mz t ht, ((hiter_adm N).2.1 t ht).1, sub_self]
    have hcoord_le : ∀ q : Wavevector,
        ‖(u t - iter N t) q j‖ ≤ 16 * B * (1 / 2 : ℝ) ^ N := fun q =>
      (coord_norm_le_cVecNorm _ j).trans
        ((cVecNorm_le_torusXZeroNorm hmz_sub
          (torusSummable_zero_of_one (hu_tail_x1 N t ht).1) q).trans
          ((torusXZeroNorm_le_torusXOneNorm (hu_tail_x1 N t ht).1).trans
            (hu_tail_x1 N t ht).2))
    calc ‖(u t - iter N t) (-k) j - starRingEnd ℂ ((u t - iter N t) k j)‖
        ≤ ‖(u t - iter N t) (-k) j‖ + ‖starRingEnd ℂ ((u t - iter N t) k j)‖ :=
          norm_sub_le _ _
      _ = ‖(u t - iter N t) (-k) j‖ + ‖(u t - iter N t) k j‖ := by rw [Complex.norm_conj]
      _ ≤ 16 * B * (1 / 2 : ℝ) ^ N + 16 * B * (1 / 2 : ℝ) ^ N :=
          add_le_add (hcoord_le (-k)) (hcoord_le k)
      _ = (32 * B) * (1 / 2 : ℝ) ^ N := by ring
  have hu_cont1 : IsContinuousInXOneOn (Icc (0 : ℝ) δs) u := by
    intro t ht ε hε
    set N : ℕ := Nat.ceil ((48 * B) / ε) + 1
    have htail_N : 16 * B * (1 / 2 : ℝ) ^ N < ε / 3 := by
      have hN_gt : (48 * B) / ε < ((N + 1 : ℕ) : ℝ) := by
        dsimp [N]; push_cast; linarith [Nat.le_ceil ((48 * B) / ε)]
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ N ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [one_div_pow]; exact one_div_le_one_div_of_le hN_pos (nat_succ_le_two_pow N)
      calc 16 * B * (1 / 2 : ℝ) ^ N
          ≤ 16 * B * (1 / ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (16 * B) / ((N + 1 : ℕ) : ℝ) := mul_one_div _ _
        _ < ε / 3 := by
            rw [div_lt_div_iff₀ hN_pos (by norm_num)]
            have hlt := (div_lt_iff₀ hε).mp hN_gt
            linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := (hiter_adm N).2.2 t ht (ε / 3) (by positivity)
    refine ⟨δ, hδ_pos, fun t' ht' hdist => ?_⟩
    have htri1 := torusXOneNorm_triangle (hu1 t' ht')
      (((hiter_adm N).2.1 t' ht').2.2.2.1) (hu1 t ht)
    have htri2 := torusXOneNorm_triangle (((hiter_adm N).2.1 t' ht').2.2.2.1)
      (((hiter_adm N).2.1 t ht).2.2.2.1) (hu1 t ht)
    rw [torusXOneNorm_sub_comm (iter N t) (u t)] at htri2
    have h1 := (hu_tail_x1 N t' ht').2
    have h2 := hδ t' ht' hdist
    have h3 := (hu_tail_x1 N t ht).2
    linarith
  have hu_cont0 : IsContinuousInXZeroOn (Icc (0 : ℝ) δs) u :=
    isContinuousInXZeroOn_of_xOne hu1 hu_cont1
  -- Fixed-point identity u t k j = Φ u t k j on [0, δs]
  have hu_x0_bdd : ∀ s ∈ Icc (0 : ℝ) δs, torusXZeroNorm (u s) ≤ 2 * A + 16 * B := by
    intro s hs
    have : u s = (u s - iter 0 s) + iter 0 s := by ext k j; simp
    rw [this]
    have hadd := torusXZeroNorm_add_le
      (torusSummable_zero_of_one (hu_tail_x1 0 s hs).1)
      (torusSummable_zero_of_one ((hiter_adm 0).2.1 s hs).2.2.2.1)
    have h1 := (torusXZeroNorm_le_torusXOneNorm (hu_tail_x1 0 s hs).1).trans
      (hu_tail_x1 0 s hs).2
    simp only [pow_zero, mul_one] at h1
    have h2 := ((hiter_adm 0).2.1 s hs).2.2.2.2.1
    linarith
  have hu_duh : ∀ t ∈ Icc (0 : ℝ) δs, ∀ k : Wavevector, ∀ j : Fin 3,
      u t k j = Φ u t k j := by
    intro t ht k j
    suffices hnorm0 : ‖u t k j - Φ u t k j‖ = 0 from
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    set C_kj : ℝ := 16 * B + δs * vecNorm (intToRealVec k) * (4 * A + 16 * B) * (16 * B)
    have hC_nn : 0 ≤ C_kj := by
      dsimp [C_kj]
      have hvn := vecNorm_nonneg (intToRealVec k)
      positivity
    refine zero_of_le_const_mul_half_pow (norm_nonneg _) hC_nn fun N => ?_
    have hstep_eq : u t k j - Φ u t k j =
        (u t - iter (N + 1) t) k j + (Φ (iter N) t k j - Φ u t k j) := by
      rw [hiter_succ N]; simp
    rw [hstep_eq]
    have hterm1 : ‖(u t - iter (N + 1) t) k j‖ ≤ 16 * B * (1 / 2 : ℝ) ^ N := by
      have hmz_sub : IsMeanZero (u t - iter (N + 1) t) := by
        change u t 0 - iter (N + 1) t 0 = 0
        rw [hu_mz t ht, ((hiter_adm (N + 1)).2.1 t ht).1, sub_self]
      calc ‖(u t - iter (N + 1) t) k j‖
          ≤ torusXOneNorm (u t - iter (N + 1) t) :=
            (coord_norm_le_cVecNorm _ j).trans
              ((cVecNorm_le_torusXZeroNorm hmz_sub
                (torusSummable_zero_of_one (hu_tail_x1 (N + 1) t ht).1) k).trans
                (torusXZeroNorm_le_torusXOneNorm (hu_tail_x1 (N + 1) t ht).1))
        _ ≤ 16 * B * (1 / 2 : ℝ) ^ (N + 1) := (hu_tail_x1 (N + 1) t ht).2
        _ ≤ 16 * B * (1 / 2 : ℝ) ^ N := by
            have hnn_B : 0 ≤ 16 * B * (1 / 2 : ℝ) ^ N := by positivity
            rw [pow_succ]; linarith
    have hsub_0t : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) δs := Icc_subset_Icc_right ht.2
    set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
    have hterm2 : ‖Φ (iter N) t k j - Φ u t k j‖ ≤
        (δs * vecNorm (intToRealVec k) * (4 * A + 16 * B) * (16 * B)) * (1 / 2 : ℝ) ^ N := by
      have hc_N : ∀ m : Fin 3,
          ContinuousOn (fun s => torusConvectiveNonlinearity (iter N s) k m) (Icc (0 : ℝ) t) :=
        fun m => (continuousOn_nonlinearity_mode_of_xZero hδs_nn
          (fun s hs => ((hiter_adm N).2.1 s hs).1) (fun s hs => ((hiter_adm N).2.1 s hs).2.1)
          (fun s hs => torusSummable_zero_of_one ((hiter_adm N).2.1 s hs).2.2.2.1)
          (isContinuousInXZeroOn_of_xOne
            (fun s hs => ((hiter_adm N).2.1 s hs).2.2.2.1) (hiter_adm N).2.2) k m).mono hsub_0t
      have hc_u : ∀ m : Fin 3,
          ContinuousOn (fun s => torusConvectiveNonlinearity (u s) k m) (Icc (0 : ℝ) t) :=
        fun m => (continuousOn_nonlinearity_mode_of_xZero hδs_nn
          hu_mz hu_div hu0 hu_cont0 k m).mono hsub_0t
      have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      have hi_N : IntervalIntegrable
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (iter N s) k j) volume 0 t :=
        (hexp_c.continuousOn.mul (hc_N j)).intervalIntegrable_of_Icc ht.1
      have hi_u : IntervalIntegrable
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (u s) k j) volume 0 t :=
        (hexp_c.continuousOn.mul (hc_u j)).intervalIntegrable_of_Icc ht.1
      have hdiff_int : Φ (iter N) t k j - Φ u t k j =
          ∫ s in (0 : ℝ)..t,
            ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
              (torusConvectiveNonlinearity (iter N s) k j -
                torusConvectiveNonlinearity (u s) k j) := by
        dsimp [Φ]
        have hsub_i := (intervalIntegral.integral_sub hi_N hi_u).symm
        have hcongr : (∫ s in (0 : ℝ)..t,
            (((Real.exp (nlam * (t - s)) : ℝ) : ℂ) * torusConvectiveNonlinearity (iter N s) k j -
              ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) * torusConvectiveNonlinearity (u s) k j)) =
            ∫ s in (0 : ℝ)..t,
              ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
                (torusConvectiveNonlinearity (iter N s) k j -
                  torusConvectiveNonlinearity (u s) k j) :=
          intervalIntegral.integral_congr fun s _ => by ring
        rw [← hcongr, ← hsub_i]; ring
      have hvec_eq : (fun m : Fin 3 =>
          ∫ s in (0 : ℝ)..t,
            ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
              (torusConvectiveNonlinearity (iter N s) k m -
                torusConvectiveNonlinearity (u s) k m)) j =
          Φ (iter N) t k j - Φ u t k j := hdiff_int.symm
      rw [← hvec_eq]
      have hvec_c : ∀ m : Fin 3, ContinuousOn
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            (torusConvectiveNonlinearity (iter N s) k m -
              torusConvectiveNonlinearity (u s) k m)) (Icc (0 : ℝ) t) :=
        fun m => hexp_c.continuousOn.mul ((hc_N m).sub (hc_u m))
      refine (coord_norm_le_cVecNorm _ j).trans
        ((cVecNorm_intervalIntegral_le ht.1 hvec_c).trans ?_)
      set K_N : ℝ := vecNorm (intToRealVec k) * (4 * A + 16 * B) * (16 * B * (1 / 2 : ℝ) ^ N)
      have hK_nn : 0 ≤ K_N := by
        dsimp [K_N]; have := vecNorm_nonneg (intToRealVec k); positivity
      have hmono := intervalIntegral.integral_mono_on ht.1
        ((continuousOn_cVecNorm hvec_c).intervalIntegrable_of_Icc ht.1)
        (intervalIntegrable_const (μ := volume) (c := K_N)) fun s hs => ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        refine hmono.trans ?_
        calc t * K_N ≤ δs * K_N := mul_le_mul_of_nonneg_right ht.2 hK_nn
          _ = (δs * vecNorm (intToRealVec k) * (4 * A + 16 * B) * (16 * B)) * (1 / 2 : ℝ) ^ N := by
              dsimp [K_N]; ring
      · have hsδ : s ∈ Icc (0 : ℝ) δs := hsub_0t hs
        rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        have hexp_le1 : Real.exp (nlam * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            dsimp [nlam]
            have : 0 ≤ μ * vecNormSq (intToRealVec k) * (t - s) :=
              mul_nonneg (mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)) (sub_nonneg.mpr hs.2)
            linarith)
        have hmode_sub := torusConvectiveNonlinearity_mode_sub_le
          ((hiter_adm N).2.1 s hsδ).1 (hu_mz s hsδ)
          ((hiter_adm N).2.1 s hsδ).2.1 (hu_div s hsδ)
          (torusSummable_zero_of_one ((hiter_adm N).2.1 s hsδ).2.2.2.1) (hu0 s hsδ) k
        have hsum_0 : torusXZeroNorm (iter N s) + torusXZeroNorm (u s) ≤ 4 * A + 16 * B := by
          linarith [((hiter_adm N).2.1 s hsδ).2.2.2.2.1, hu_x0_bdd s hsδ]
        have hdiff_0 : torusXZeroNorm (iter N s - u s) ≤ 16 * B * (1 / 2 : ℝ) ^ N := by
          rw [torusXZeroNorm_sub_comm]
          exact (torusXZeroNorm_le_torusXOneNorm (hu_tail_x1 N s hsδ).1).trans
            (hu_tail_x1 N s hsδ).2
        have hnl_le : cVecNorm (fun m =>
            torusConvectiveNonlinearity (iter N s) k m -
              torusConvectiveNonlinearity (u s) k m) ≤ K_N := by
          refine hmode_sub.trans ?_
          dsimp [K_N]
          calc vecNorm (intToRealVec k) *
                ((torusXZeroNorm (iter N s) + torusXZeroNorm (u s)) *
                  torusXZeroNorm (iter N s - u s))
              ≤ vecNorm (intToRealVec k) * ((4 * A + 16 * B) * (16 * B * (1 / 2 : ℝ) ^ N)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hsum_0 hdiff_0 (torusXZeroNorm_nonneg _) (by positivity))
                  (vecNorm_nonneg _)
            _ = vecNorm (intToRealVec k) * (4 * A + 16 * B) * (16 * B * (1 / 2 : ℝ) ^ N) := by ring
        calc Real.exp (nlam * (t - s)) *
              cVecNorm (fun m =>
                torusConvectiveNonlinearity (iter N s) k m -
                  torusConvectiveNonlinearity (u s) k m)
            ≤ 1 * K_N := mul_le_mul hexp_le1 hnl_le (cVecNorm_nonneg _) zero_le_one
          _ = K_N := one_mul _
    calc ‖(u t - iter (N + 1) t) k j + (Φ (iter N) t k j - Φ u t k j)‖
        ≤ ‖(u t - iter (N + 1) t) k j‖ + ‖Φ (iter N) t k j - Φ u t k j‖ := norm_add_le _ _
      _ ≤ 16 * B * (1 / 2 : ℝ) ^ N +
            (δs * vecNorm (intToRealVec k) * (4 * A + 16 * B) * (16 * B)) * (1 / 2 : ℝ) ^ N :=
          add_le_add hterm1 hterm2
      _ = C_kj * (1 / 2 : ℝ) ^ N := by dsimp [C_kj]; ring
  exact ⟨u, ⟨hu_init,
    fun t ht => ⟨hu_mz t ht, hu_div t ht, hu_real t ht, hu0 t ht⟩,
    hu_cont0, hu_duh⟩, hu1, hu_cont1⟩


/-! ## Multi-Step Gluing and Global Mild Regularity for `𝒳¹(𝕋³)` Data Below `R_μ = (32 / 11) μ` -/

/-- Gluing an `𝒳¹`-continuous mild solution `u₁` on `[0, T₁]` with a local `𝒳¹`-continuous mild
solution `v` on `[0, δ]` starting from `v 0 = u₁ T₁` produces an `𝒳¹`-continuous mild solution on
`[0, T₁ + δ]`. -/
private theorem glue_mild_solutions_xOne {μ T₁ δ : ℝ} (_hμ : 0 < μ) (hT₁ : 0 ≤ T₁) (hδ : 0 < δ)
    {u₀ : TorusVelocity} {u₁ v : ℝ → TorusVelocity}
    (hu₁ : IsTorusNavierStokesMildSolutionOn μ T₁ u₀ u₁)
    (hu₁_1 : ∀ t ∈ Icc (0 : ℝ) T₁, TorusSummableXOne (u₁ t))
    (hc₁ : IsContinuousInXOneOn (Icc (0 : ℝ) T₁) u₁)
    (hv : IsTorusNavierStokesMildSolutionOn μ δ (u₁ T₁) v)
    (hv_1 : ∀ τ ∈ Icc (0 : ℝ) δ, TorusSummableXOne (v τ))
    (hcv : IsContinuousInXOneOn (Icc (0 : ℝ) δ) v) :
    ∃ w : ℝ → TorusVelocity,
      IsTorusNavierStokesMildSolutionOn μ (T₁ + δ) u₀ w ∧
      (∀ t ∈ Icc (0 : ℝ) (T₁ + δ), TorusSummableXOne (w t)) ∧
      IsContinuousInXOneOn (Icc (0 : ℝ) (T₁ + δ)) w := by
  set w : ℝ → TorusVelocity := fun t => if t ≤ T₁ then u₁ t else v (t - T₁)
  have hw_left : ∀ t : ℝ, t ≤ T₁ → w t = u₁ t := fun t ht => by
    dsimp [w]; simp only [ht, ↓reduceIte]
  have hw_right : ∀ t : ℝ, T₁ ≤ t → w t = v (t - T₁) := by
    intro t ht
    dsimp [w]
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp [sub_self, hv.1]
    · have hnot : ¬ t ≤ T₁ := not_le_of_gt hgt
      simp only [hnot, ↓reduceIte]
  have hw_init : w 0 = u₀ := by
    rw [hw_left 0 hT₁, hu₁.1]
  have hw_reg : ∀ t ∈ Icc (0 : ℝ) (T₁ + δ),
      IsMeanZero (w t) ∧ IsTorusDivergenceFree (w t) ∧
      IsTorusRealitySymmetric (w t) ∧ TorusSummableXZero (w t) := by
    intro t ht
    rcases le_or_gt t T₁ with hle | hgt
    · rw [hw_left t hle]; exact hu₁.2.1 t ⟨ht.1, hle⟩
    · rw [hw_right t (le_of_lt hgt)]
      exact hv.2.1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  have hw_1 : ∀ t ∈ Icc (0 : ℝ) (T₁ + δ), TorusSummableXOne (w t) := by
    intro t ht
    rcases le_or_gt t T₁ with hle | hgt
    · rw [hw_left t hle]; exact hu₁_1 t ⟨ht.1, hle⟩
    · rw [hw_right t (le_of_lt hgt)]
      exact hv_1 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  have hw_cont1 : IsContinuousInXOneOn (Icc (0 : ℝ) (T₁ + δ)) w := by
    intro t ht ε hε
    rcases lt_trichotomy t T₁ with hlt | heq | hgt
    · obtain ⟨δ₁, hδ₁, h₁⟩ := hc₁ t ⟨ht.1, le_of_lt hlt⟩ ε hε
      refine ⟨min δ₁ (T₁ - t), lt_min hδ₁ (by linarith), fun t' ht' hdist => ?_⟩
      have hd₁ : |t' - t| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hd₂ : |t' - t| < T₁ - t := lt_of_lt_of_le hdist (min_le_right _ _)
      have ht'_le : t' ≤ T₁ := by linarith [(abs_lt.mp hd₂).2]
      rw [hw_left t' ht'_le, hw_left t (le_of_lt hlt)]
      exact h₁ t' ⟨ht'.1, ht'_le⟩ hd₁
    · rw [heq]
      obtain ⟨δ₁, hδ₁, h₁⟩ := hc₁ T₁ ⟨hT₁, le_rfl⟩ ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := hcv 0 ⟨le_rfl, le_of_lt hδ⟩ ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t' ht' hdist => ?_⟩
      rcases le_or_gt t' T₁ with hle | hgt
      · rw [hw_left t' hle, hw_left T₁ le_rfl]
        exact h₁ t' ⟨ht'.1, hle⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
      · rw [hw_right t' (le_of_lt hgt), hw_right T₁ le_rfl, sub_self]
        have hd₂ : |(t' - T₁) - 0| < δ₂ := by
          simpa using lt_of_lt_of_le hdist (min_le_right _ _)
        exact h₂ (t' - T₁) ⟨by linarith, by linarith [ht'.2]⟩ hd₂
    · obtain ⟨δ₂, hδ₂, h₂⟩ := hcv (t - T₁) ⟨by linarith, by linarith [ht.2]⟩ ε hε
      refine ⟨min δ₂ (t - T₁), lt_min hδ₂ (by linarith), fun t' ht' hdist => ?_⟩
      have hd₁ : |t' - t| < δ₂ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hd₂ : |t' - t| < t - T₁ := lt_of_lt_of_le hdist (min_le_right _ _)
      have ht'_ge : T₁ ≤ t' := by linarith [(abs_lt.mp hd₂).1]
      rw [hw_right t' ht'_ge, hw_right t (le_of_lt hgt)]
      have hdiff_eq : |(t' - T₁) - (t - T₁)| = |t' - t| := by
        have : (t' - T₁) - (t - T₁) = t' - t := by ring
        rw [this]
      exact h₂ (t' - T₁) ⟨by linarith, by linarith [ht'.2]⟩ (by rwa [hdiff_eq])
  have hw_cont0 : IsContinuousInXZeroOn (Icc (0 : ℝ) (T₁ + δ)) w :=
    isContinuousInXZeroOn_of_xOne hw_1 hw_cont1
  have hw_duh : ∀ t ∈ Icc (0 : ℝ) (T₁ + δ), ∀ k : Wavevector, ∀ j : Fin 3,
      w t k j =
        ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * u₀ k j +
          ∫ s in (0 : ℝ)..t,
            ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
              torusConvectiveNonlinearity (w s) k j := by
    intro t ht k j
    set nlam : ℝ := -μ * vecNormSq (intToRealVec k)
    rcases le_or_gt t T₁ with hle | hgt
    · rw [hw_left t hle, hu₁.2.2.2 t ⟨ht.1, hle⟩ k j]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hw_left s (hs.2.trans hle)]
    · have hge : T₁ ≤ t := le_of_lt hgt
      set τ : ℝ := t - T₁
      have hτ_mem : τ ∈ Icc (0 : ℝ) δ := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith [ht.2]⟩
      rw [hw_right t hge, hv.2.2.2 τ hτ_mem k j, hu₁.2.2.2 T₁ ⟨hT₁, le_rfl⟩ k j]
      -- Rewrite second integral ∫ r in 0..τ to ∫ s in T₁..t via integral_comp_sub_right
      have hshift_int :
          (∫ r in (0 : ℝ)..τ,
            ((Real.exp (nlam * (τ - r)) : ℝ) : ℂ) *
              torusConvectiveNonlinearity (v r) k j) =
          ∫ s in T₁..t,
            ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
              torusConvectiveNonlinearity (w s) k j := by
        have hcomp := intervalIntegral.integral_comp_sub_right
          (a := T₁) (b := t)
          (fun r => ((Real.exp (nlam * (τ - r)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (v r) k j) T₁
        rw [sub_self] at hcomp
        change (∫ r in (0 : ℝ)..(t - T₁), _) = _
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hge] at hs
        have hdiff_s : τ - (s - T₁) = t - s := by dsimp [τ]; ring
        rw [hdiff_s, hw_right s hs.1]
      -- Rewrite first integral e^{nlam τ} * ∫ s in 0..T₁ to ∫ s in 0..T₁ e^{nlam (t - s)} 𝒩(w s)
      have hfirst_int :
          ((Real.exp (nlam * τ) : ℝ) : ℂ) *
            (∫ s in (0 : ℝ)..T₁,
              ((Real.exp (nlam * (T₁ - s)) : ℝ) : ℂ) *
                torusConvectiveNonlinearity (u₁ s) k j) =
          ∫ s in (0 : ℝ)..T₁,
            ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
              torusConvectiveNonlinearity (w s) k j := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hT₁] at hs
        rw [hw_left s hs.2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        have hexp_arg : nlam * τ + nlam * (T₁ - s) = nlam * (t - s) := by dsimp [τ]; ring
        rw [hexp_arg]
      have hexp_0 : ((Real.exp (nlam * τ) : ℝ) : ℂ) *
          (((Real.exp (nlam * T₁) : ℝ) : ℂ) * u₀ k j) =
          ((Real.exp (nlam * t) : ℝ) : ℂ) * u₀ k j := by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        have : nlam * τ + nlam * T₁ = nlam * t := by dsimp [τ]; ring
        rw [this]
      have hw_nl_c : ContinuousOn
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (w s) k j) (Icc (0 : ℝ) (T₁ + δ)) := by
        have hexp_c : Continuous (fun s : ℝ => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        have hnl_w := continuousOn_nonlinearity_mode_of_xZero
          (by linarith : (0 : ℝ) ≤ T₁ + δ)
          (fun s hs => (hw_reg s hs).1) (fun s hs => (hw_reg s hs).2.1)
          (fun s hs => (hw_reg s hs).2.2.2) hw_cont0 k j
        exact hexp_c.continuousOn.mul hnl_w
      have hi_0T₁ : IntervalIntegrable
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (w s) k j) volume 0 T₁ :=
        (hw_nl_c.mono
          (Icc_subset_Icc_right (by linarith : T₁ ≤ T₁ + δ))).intervalIntegrable_of_Icc hT₁
      have hi_T₁t : IntervalIntegrable
          (fun s => ((Real.exp (nlam * (t - s)) : ℝ) : ℂ) *
            torusConvectiveNonlinearity (w s) k j) volume T₁ t :=
        (hw_nl_c.mono
          (fun s hs => ⟨hT₁.trans hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc hge
      rw [mul_add, hexp_0, hfirst_int, hshift_int, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals hi_0T₁ hi_T₁t]
  exact ⟨w, ⟨hw_init, hw_reg, hw_cont0, hw_duh⟩, hw_1, hw_cont1⟩

/-- **Global Mild Regularity and `𝒳¹(𝕋³)` Persistence Below `R_μ = (32 / 11) μ` on `𝕋³`**:
For every viscosity `μ > 0` and every mean-zero, divergence-free, Hermitian reality-symmetric
initial velocity field `u₀ ∈ 𝒳¹(𝕋³)` (`TorusSummableXOne u₀`) satisfying the critical Lei–Lin
smallness condition `‖u₀‖_{𝒳⁻¹(𝕋³)} < (32 / 11) μ`, there exists a global-in-time
infinite-dimensional mild Navier–Stokes solution `u` unique among all mean-zero, divergence-free,
Hermitian reality-symmetric Duhamel mild solutions in `C([0, ∞); 𝒳⁰(𝕋³))`
(`IsTorusNavierStokesMildSolution μ u₀ v`), and `u` additionally satisfies:
1. global persistence of `𝒳¹(𝕋³)` regularity and continuity `u ∈ C([0, ∞); 𝒳¹(𝕋³))`;
2. monotonic `𝒳⁻¹(𝕋³)` Lyapunov decay and strict viscous dissipation
   `‖u(t₂)‖_{𝒳⁻¹} + (μ - (11 / 32) ‖u₀‖_{𝒳⁻¹}) ∫_{t₁}^{t₂} ‖u(s)‖_{𝒳¹} ds ≤ ‖u(t₁)‖_{𝒳⁻¹}`
   for all `0 ≤ t₁ ≤ t₂`;
3. uniform global `L¹(0, ∞; 𝒳¹(𝕋³))` dissipation bound
   `∫_0^T ‖u(s)‖_{𝒳¹} ds ≤ ‖u₀‖_{𝒳⁻¹} / (μ - (11 / 32) ‖u₀‖_{𝒳⁻¹})` for all `T ≥ 0`;
4. uniform global Wiener-algebra bound
   `‖u(t)‖_{𝒳⁰} ≤ ‖u₀‖_{𝒳⁰} exp(2 ‖u₀‖_{𝒳⁻¹} / (μ - (11 / 32) ‖u₀‖_{𝒳⁻¹}))` for all `t ≥ 0`. -/
theorem torus_navierStokes_global_mild_existence_32_11 {μ : ℝ} (hμ : 0 < μ)
    {u₀ : TorusVelocity}
    (hmz₀ : IsMeanZero u₀) (hdiv₀ : IsTorusDivergenceFree u₀)
    (hreal₀ : IsTorusRealitySymmetric u₀) (hu₀_1 : TorusSummableXOne u₀)
    (hsmall : torusXMinusOneNorm u₀ < solenoidalDualityRadius μ) :
    ∃ u : ℝ → TorusVelocity,
      IsTorusNavierStokesMildSolution μ u₀ u ∧
      (∀ t : ℝ, 0 ≤ t → TorusSummableXOne (u t)) ∧
      IsContinuousInXOneOn (Ici (0 : ℝ)) u ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        torusXMinusOneNorm (u t₂) +
          (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) * ∫ s in t₁..t₂, torusXOneNorm (u s) ≤
        torusXMinusOneNorm (u t₁)) ∧
      (∀ T : ℝ, 0 ≤ T →
        ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) ≤
          torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)) ∧
      (∀ t : ℝ, 0 ≤ t →
        torusXZeroNorm (u t) ≤
          torusXZeroNorm u₀ *
            Real.exp (2 * (torusXMinusOneNorm u₀ /
              (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)))) ∧
      (∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
        ∀ t : ℝ, 0 ≤ t → v t = u t) := by
  have hgap_pos : 0 < μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀ := by
    unfold solenoidalDualityRadius at hsmall; linarith
  set D₀ : ℝ := torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀)
  have hD₀_nn : 0 ≤ D₀ := div_nonneg (torusXMinusOneNorm_nonneg u₀) (le_of_lt hgap_pos)
  set M₀ : ℝ := torusXZeroNorm u₀ * Real.exp (2 * D₀)
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (torusXZeroNorm_nonneg u₀) (le_of_lt (Real.exp_pos _))
  have hu₀_le_M₀ : torusXZeroNorm u₀ ≤ M₀ := by
    dsimp [M₀]
    have h1 : (1 : ℝ) ≤ Real.exp (2 * D₀) := Real.one_le_exp (by positivity)
    calc torusXZeroNorm u₀ = torusXZeroNorm u₀ * 1 := (mul_one _).symm
      _ ≤ torusXZeroNorm u₀ * Real.exp (2 * D₀) :=
          mul_le_mul_of_nonneg_left h1 (torusXZeroNorm_nonneg u₀)
  set δs : ℝ := μ / (4096 * (M₀ + 1) ^ 2)
  have hδs_pos : 0 < δs := div_pos hμ (by positivity)
  -- Construct mild solutions on [0, (m + 1) * δs] for every m : ℕ by induction
  have hex_m : ∀ m : ℕ, ∃ um : ℝ → TorusVelocity,
      IsTorusNavierStokesMildSolutionOn μ (((m + 1 : ℕ) : ℝ) * δs) u₀ um ∧
      (∀ t ∈ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs), TorusSummableXOne (um t)) ∧
      IsContinuousInXOneOn (Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs)) um := by
    intro m; induction m with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul]
      exact local_mild_existence_xOne_uniform_step hμ hM₀_nn hmz₀ hdiv₀ hreal₀ hu₀_1 hu₀_le_M₀
    | succ m ih =>
      obtain ⟨um, hum_sol, hum_1, hum_c1⟩ := ih
      set Tm : ℝ := ((m + 1 : ℕ) : ℝ) * δs
      have hTm_nn : 0 ≤ Tm := by dsimp [Tm]; positivity
      have hTm_mem : Tm ∈ Icc (0 : ℝ) Tm := ⟨hTm_nn, le_rfl⟩
      -- A priori 𝒳⁰ Grönwall bound at t = Tm gives ‖um(Tm)‖_{𝒳⁰} ≤ M₀!
      have hum_Tm_M₀ : torusXZeroNorm (um Tm) ≤ M₀ :=
        mild_xZero_gronwall_on hμ hTm_nn hsmall hum_sol hum_1 hum_c1 Tm hTm_mem
      have hreg_Tm := hum_sol.2.1 Tm hTm_mem
      obtain ⟨v, hv_sol, hv_1, hv_c1⟩ :=
        local_mild_existence_xOne_uniform_step hμ hM₀_nn
          hreg_Tm.1 hreg_Tm.2.1 hreg_Tm.2.2.1 (hum_1 Tm hTm_mem) hum_Tm_M₀
      obtain ⟨w, hw_sol, hw_1, hw_c1⟩ :=
        glue_mild_solutions_xOne hμ hTm_nn hδs_pos hum_sol hum_1 hum_c1 hv_sol hv_1 hv_c1
      have hT_succ : (((m + 1 + 1 : ℕ) : ℝ) * δs) = Tm + δs := by
        dsimp [Tm]; push_cast; ring
      rw [hT_succ]
      exact ⟨w, hw_sol, hw_1, hw_c1⟩
  choose uSeq huSeq_sol huSeq_1 huSeq_c1 using hex_m
  -- Pairwise consistency on overlapping prefixes by uniqueness in C([0, T]; 𝒳⁰)
  have hconsist : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      ∀ t ∈ Icc (0 : ℝ) (((m₁ + 1 : ℕ) : ℝ) * δs), uSeq m₁ t = uSeq m₂ t := by
    intro m₁ m₂ hm
    set T₁ : ℝ := ((m₁ + 1 : ℕ) : ℝ) * δs
    set T₂ : ℝ := ((m₂ + 1 : ℕ) : ℝ) * δs
    have hT₁_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
    have hT₁_le_T₂ : T₁ ≤ T₂ := by
      dsimp [T₁, T₂]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hm 1)
        (le_of_lt hδs_pos)
    have hsub : Icc (0 : ℝ) T₁ ⊆ Icc (0 : ℝ) T₂ := Icc_subset_Icc_right hT₁_le_T₂
    have hu₂_res : IsTorusNavierStokesMildSolutionOn μ T₁ u₀ (uSeq m₂) :=
      ⟨(huSeq_sol m₂).1,
       fun t ht => (huSeq_sol m₂).2.1 t (hsub ht),
       isContinuousInXZeroOn_mono hsub (huSeq_sol m₂).2.2.1,
       fun t ht => (huSeq_sol m₂).2.2.2 t (hsub ht)⟩
    exact torus_navierStokes_mild_unique_on hμ hT₁_nn (huSeq_sol m₁) hu₂_res
  -- Global trajectory u on ℝ
  set u : ℝ → TorusVelocity := fun t =>
    if t < 0 then u₀ else uSeq (Nat.floor (t / δs)) t
  have hu_eq_seq : ∀ (m : ℕ), ∀ t ∈ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs),
      u t = uSeq m t := by
    intro m t ht
    have hnot_neg : ¬ t < 0 := not_lt.mpr ht.1
    dsimp [u]; simp only [hnot_neg, ↓reduceIte]
    set k : ℕ := Nat.floor (t / δs)
    have ht_in_k : t ∈ Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * δs) := by
      refine ⟨ht.1, le_of_lt ?_⟩
      have hlt : t / δs < ((k + 1 : ℕ) : ℝ) := by
        dsimp [k]; push_cast; exact Nat.lt_floor_add_one (t / δs)
      exact (div_lt_iff₀ hδs_pos).mp hlt
    rcases le_total k m with hkm | hmk
    · exact hconsist hkm t ht_in_k
    · exact (hconsist hmk t ht).symm
  -- Transfer finite-horizon properties to u on [0, (m + 1) * δs] for every m : ℕ
  have hu_on_m : ∀ m : ℕ,
      IsTorusNavierStokesMildSolutionOn μ (((m + 1 : ℕ) : ℝ) * δs) u₀ u ∧
      (∀ t ∈ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs), TorusSummableXOne (u t)) ∧
      IsContinuousInXOneOn (Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs)) u := by
    intro m
    set Tm : ℝ := ((m + 1 : ℕ) : ℝ) * δs
    have hTm_nn : 0 ≤ Tm := by dsimp [Tm]; positivity
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tm := ⟨le_rfl, hTm_nn⟩
    have hu_0 : u 0 = u₀ := by rw [hu_eq_seq m 0 h0_mem, (huSeq_sol m).1]
    have hu_reg_m : ∀ t ∈ Icc (0 : ℝ) Tm,
        IsMeanZero (u t) ∧ IsTorusDivergenceFree (u t) ∧
        IsTorusRealitySymmetric (u t) ∧ TorusSummableXZero (u t) := by
      intro t ht; rw [hu_eq_seq m t ht]; exact (huSeq_sol m).2.1 t ht
    have hu_1_m : ∀ t ∈ Icc (0 : ℝ) Tm, TorusSummableXOne (u t) := by
      intro t ht; rw [hu_eq_seq m t ht]; exact huSeq_1 m t ht
    have hu_c1_m : IsContinuousInXOneOn (Icc (0 : ℝ) Tm) u := by
      intro t ht ε hε
      obtain ⟨δ, hδ, h⟩ := huSeq_c1 m t ht ε hε
      refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
      rw [hu_eq_seq m t' ht', hu_eq_seq m t ht]
      exact h t' ht' hd
    have hu_c0_m : IsContinuousInXZeroOn (Icc (0 : ℝ) Tm) u :=
      isContinuousInXZeroOn_of_xOne hu_1_m hu_c1_m
    have hu_duh_m : ∀ t ∈ Icc (0 : ℝ) Tm, ∀ k : Wavevector, ∀ j : Fin 3,
        u t k j =
          ((Real.exp (-μ * vecNormSq (intToRealVec k) * t) : ℝ) : ℂ) * u₀ k j +
            ∫ s in (0 : ℝ)..t,
              ((Real.exp (-μ * vecNormSq (intToRealVec k) * (t - s)) : ℝ) : ℂ) *
                torusConvectiveNonlinearity (u s) k j := by
      intro t ht k j
      rw [hu_eq_seq m t ht, (huSeq_sol m).2.2.2 t ht k j]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hu_eq_seq m s ⟨hs.1, hs.2.trans ht.2⟩]
    exact ⟨⟨hu_0, hu_reg_m, hu_c0_m, hu_duh_m⟩, hu_1_m, hu_c1_m⟩
  -- Helper: pick m covering any horizon T ≥ 0 strictly inside [0, (m + 1) * δs)
  have hex_cover : ∀ T : ℝ, 0 ≤ T → ∃ m : ℕ, T + δs ≤ ((m + 1 : ℕ) : ℝ) * δs := by
    intro T _
    set m : ℕ := Nat.floor (T / δs) + 1
    refine ⟨m, ?_⟩
    have hlt : T / δs < (Nat.floor (T / δs) : ℝ) + 1 := Nat.lt_floor_add_one (T / δs)
    have hT_lt : T < (Nat.floor (T / δs) + 1 : ℝ) * δs := (div_lt_iff₀ hδs_pos).mp hlt
    dsimp [m]; push_cast; linarith
  -- Global mild solution on [0, ∞)
  have hu_c1_global : IsContinuousInXOneOn (Ici (0 : ℝ)) u := by
    intro t ht ε hε
    obtain ⟨m, hm_cov⟩ := hex_cover t ht
    have ht_mem : t ∈ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs) :=
      ⟨ht, by linarith⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := (hu_on_m m).2.2 t ht_mem ε hε
    refine ⟨min δ δs, lt_min hδ_pos hδs_pos, fun t' ht' hdist => ?_⟩
    have hd_δ : |t' - t| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hd_δs : |t' - t| < δs := lt_of_lt_of_le hdist (min_le_right _ _)
    have ht'_mem : t' ∈ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δs) :=
      ⟨ht', by linarith [(abs_lt.mp hd_δs).2]⟩
    exact hδ t' ht'_mem hd_δ
  have hu_1_global : ∀ t : ℝ, 0 ≤ t → TorusSummableXOne (u t) := by
    intro t ht
    obtain ⟨m, hm_cov⟩ := hex_cover t ht
    exact (hu_on_m m).2.1 t ⟨ht, by linarith⟩
  have hu_c0_global : IsContinuousInXZeroOn (Ici (0 : ℝ)) u :=
    isContinuousInXZeroOn_of_xOne (fun t ht => hu_1_global t ht) hu_c1_global
  have hu_mild_global : IsTorusNavierStokesMildSolution μ u₀ u := by
    refine ⟨(hu_on_m 0).1.1, ?_, hu_c0_global, ?_⟩
    · intro t ht
      obtain ⟨m, hm_cov⟩ := hex_cover t ht
      exact (hu_on_m m).1.2.1 t ⟨ht, by linarith⟩
    · intro t ht k j
      obtain ⟨m, hm_cov⟩ := hex_cover t ht
      exact (hu_on_m m).1.2.2.2 t ⟨ht, by linarith⟩ k j
  have hu_lyap_global : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      torusXMinusOneNorm (u t₂) +
        (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) * ∫ s in t₁..t₂, torusXOneNorm (u s) ≤
      torusXMinusOneNorm (u t₁) := by
    intro t₁ t₂ ht₁ ht
    obtain ⟨m, hm_cov⟩ := hex_cover t₂ (ht₁.trans ht)
    have hTm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * δs := by positivity
    have hlyap := (mild_xMinusOne_lyapunov_and_dissipation_on hμ hTm_nn hsmall
      (hu_on_m m).1 (hu_on_m m).2.1 (hu_on_m m).2.2).2.1
    exact hlyap t₁ t₂ ht₁ ht (by linarith)
  have hu_dissip_global : ∀ T : ℝ, 0 ≤ T →
      ∫ s in (0 : ℝ)..T, torusXOneNorm (u s) ≤
        torusXMinusOneNorm u₀ / (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀) := by
    intro T hT
    have h0T := hu_lyap_global 0 T le_rfl hT
    rw [hu_mild_global.1] at h0T
    have hnn_T : 0 ≤ torusXMinusOneNorm (u T) := torusXMinusOneNorm_nonneg _
    rw [le_div_iff₀ hgap_pos, mul_comm]
    linarith
  have hu_x0_global : ∀ t : ℝ, 0 ≤ t →
      torusXZeroNorm (u t) ≤
        torusXZeroNorm u₀ *
          Real.exp (2 * (torusXMinusOneNorm u₀ /
            (μ - (11 / 32 : ℝ) * torusXMinusOneNorm u₀))) := by
    intro t ht
    obtain ⟨m, hm_cov⟩ := hex_cover t ht
    have hTm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * δs := by positivity
    exact mild_xZero_gronwall_on hμ hTm_nn hsmall
      (hu_on_m m).1 (hu_on_m m).2.1 (hu_on_m m).2.2 t ⟨ht, by linarith⟩
  have hu_uniq_global : ∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
      ∀ t : ℝ, 0 ≤ t → v t = u t :=
    fun v hv t ht => torus_navierStokes_mild_unique hμ hv hu_mild_global t ht
  exact ⟨u, hu_mild_global, hu_1_global, hu_c1_global, hu_lyap_global,
    hu_dissip_global, hu_x0_global, hu_uniq_global⟩

/-! ## Explicit Supercritical-to-Zhang–Liu Nonlinear Initial Velocity Witness -/

/-- Explicit 4-mode divergence-free 3D periodic velocity field on `𝕋³` with
`‖u₀‖_{𝒳⁻¹(𝕋³)} = (14 / 5) μ = 2.8 μ ∈ ((3 √3 / 2) μ, (32 / 11) μ)` and genuinely nonvanishing
convective nonlinearity `𝒩_{𝕋³}(u₀)_{(1, 1, 0)} = (0, 0, -i (49 / 100) μ²) ≠ 0`. -/
noncomputable def beyondZhangLiuVelocity (μ : ℝ) (k : Wavevector) : Vec3C :=
  if k = ![1, 0, 0] ∨ k = ![-1, 0, 0] then
    ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)]
  else if k = ![0, 1, 0] ∨ k = ![0, -1, 0] then
    ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0]
  else 0

/-- **Non-Vacuousness Beyond Zhang & Liu's Radius**:
For every viscosity `μ > 0`, `u₀ := beyondZhangLiuVelocity μ` is a mean-zero, divergence-free,
Hermitian reality-symmetric initial velocity field in `𝒳¹(𝕋³)` satisfying:
1. `(3 √3 / 2) μ < ‖u₀‖_{𝒳⁻¹(𝕋³)} = (14 / 5) μ < (32 / 11) μ`
   (strictly exceeding Zhang & Liu's `arXiv:2612.05338v1` global existence threshold while lying
   inside the expanded `(32 / 11) μ` regularity ball);
2. `𝒩_{𝕋³}(u₀) ≠ 0` (the convective nonlinearity is genuinely active at `t = 0`, so `u₀` is not a
   Beltrami or parallel linear-heat flow); and
3. `u₀` admits a unique global-in-time mild 3D Navier–Stokes solution `u ∈ C([0, ∞); 𝒳¹(𝕋³))`. -/
theorem torus_navierStokes_beyond_zhang_liu_witness {μ : ℝ} (hμ : 0 < μ) :
    ∃ u₀ : TorusVelocity,
      IsMeanZero u₀ ∧
      IsTorusDivergenceFree u₀ ∧
      IsTorusRealitySymmetric u₀ ∧
      TorusSummableXOne u₀ ∧
      torusXMinusOneNorm u₀ = (14 / 5 : ℝ) * μ ∧
      zhangLiuRadius μ < torusXMinusOneNorm u₀ ∧
      torusXMinusOneNorm u₀ < solenoidalDualityRadius μ ∧
      torusConvectiveNonlinearity u₀ ![1, 1, 0] 2 =
        -Complex.I * (((7 / 10 : ℝ) * μ : ℝ) : ℂ) ^ 2 ∧
      torusConvectiveNonlinearity u₀ ≠ 0 ∧
      ∃ u : ℝ → TorusVelocity,
        IsTorusNavierStokesMildSolution μ u₀ u ∧
        IsContinuousInXOneOn (Ici (0 : ℝ)) u ∧
        (∀ v : ℝ → TorusVelocity, IsTorusNavierStokesMildSolution μ u₀ v →
          ∀ t : ℝ, 0 ≤ t → v t = u t) := by
  set u₀ : TorusVelocity := beyondZhangLiuVelocity μ
  set e1 : Wavevector := ![1, 0, 0]
  set ne1 : Wavevector := ![-1, 0, 0]
  set e2 : Wavevector := ![0, 1, 0]
  set ne2 : Wavevector := ![0, -1, 0]
  have he1_ne0 : e1 ≠ 0 := fun h => by have := congrFun h 0; norm_num [e1] at this
  have hne1_ne0 : ne1 ≠ 0 := fun h => by have := congrFun h 0; norm_num [ne1] at this
  have he2_ne0 : e2 ≠ 0 := fun h => by have := congrFun h 1; norm_num [e2] at this
  have hne2_ne0 : ne2 ≠ 0 := fun h => by have := congrFun h 1; norm_num [ne2] at this
  have he1_ne_ne1 : e1 ≠ ne1 := fun h => by have := congrFun h 0; norm_num [e1, ne1] at this
  have he1_ne_e2 : e1 ≠ e2 := fun h => by have := congrFun h 0; norm_num [e1, e2] at this
  have he1_ne_ne2 : e1 ≠ ne2 := fun h => by have := congrFun h 0; norm_num [e1, ne2] at this
  have hne1_ne_e2 : ne1 ≠ e2 := fun h => by have := congrFun h 0; norm_num [ne1, e2] at this
  have hne1_ne_ne2 : ne1 ≠ ne2 := fun h => by have := congrFun h 0; norm_num [ne1, ne2] at this
  have he2_ne_ne2 : e2 ≠ ne2 := fun h => by have := congrFun h 1; norm_num [e2, ne2] at this
  have hmz₀ : IsMeanZero u₀ := by
    unfold IsMeanZero; dsimp [u₀, beyondZhangLiuVelocity]
    have h1 : ¬ ((0 : Wavevector) = e1 ∨ (0 : Wavevector) = ne1) := by
      rintro (h | h) <;> [exact he1_ne0 h.symm; exact hne1_ne0 h.symm]
    have h2 : ¬ ((0 : Wavevector) = e2 ∨ (0 : Wavevector) = ne2) := by
      rintro (h | h) <;> [exact he2_ne0 h.symm; exact hne2_ne0 h.symm]
    change (if (0 : Wavevector) = e1 ∨ (0 : Wavevector) = ne1 then _
      else if (0 : Wavevector) = e2 ∨ (0 : Wavevector) = ne2 then _ else 0) = 0
    simp only [h1, h2, ↓reduceIte]
  have hdiv₀ : IsTorusDivergenceFree u₀ := by
    intro k
    dsimp [u₀, beyondZhangLiuVelocity]
    change realComplexDot (intToRealVec k)
      (if k = e1 ∨ k = ne1 then ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)]
       else if k = e2 ∨ k = ne2 then ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0]
       else 0) = 0
    by_cases h1 : k = e1 ∨ k = ne1
    · simp only [h1, ↓reduceIte]
      rcases h1 with rfl | rfl <;>
        (unfold realComplexDot intToRealVec; simp [Fin.sum_univ_three, e1, ne1])
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k = e2 ∨ k = ne2
      · simp only [h2, ↓reduceIte]
        rcases h2 with rfl | rfl <;>
          (unfold realComplexDot intToRealVec; simp [Fin.sum_univ_three, e2, ne2])
      · simp [h2, realComplexDot]
  have hreal₀ : IsTorusRealitySymmetric u₀ := by
    intro k
    have hneg_1 : (-k = e1 ∨ -k = ne1) ↔ (k = e1 ∨ k = ne1) := by
      have hne_e1 : -e1 = ne1 := by ext i; fin_cases i <;> simp [e1, ne1]
      have hne_ne1 : -ne1 = e1 := by ext i; fin_cases i <;> simp [e1, ne1]
      constructor
      · rintro (h | h)
        · right; rw [← hne_e1, ← h, neg_neg]
        · left; rw [← hne_ne1, ← h, neg_neg]
      · rintro (rfl | rfl)
        · right; exact hne_e1
        · left; exact hne_ne1
    have hneg_2 : (-k = e2 ∨ -k = ne2) ↔ (k = e2 ∨ k = ne2) := by
      have hne_e2 : -e2 = ne2 := by ext i; fin_cases i <;> simp [e2, ne2]
      have hne_ne2 : -ne2 = e2 := by ext i; fin_cases i <;> simp [e2, ne2]
      constructor
      · rintro (h | h)
        · right; rw [← hne_e2, ← h, neg_neg]
        · left; rw [← hne_ne2, ← h, neg_neg]
      · rintro (rfl | rfl)
        · right; exact hne_e2
        · left; exact hne_ne2
    ext j; unfold conjVec; dsimp [u₀, beyondZhangLiuVelocity]
    change (if -k = e1 ∨ -k = ne1 then ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)]
      else if -k = e2 ∨ -k = ne2 then ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0] else 0) j =
      starRingEnd ℂ ((if k = e1 ∨ k = ne1 then ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)]
        else if k = e2 ∨ k = ne2 then ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0] else 0) j)
    by_cases h1 : k = e1 ∨ k = ne1
    · have h1' : -k = e1 ∨ -k = ne1 := hneg_1.mpr h1
      simp only [h1, h1', ↓reduceIte]
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Complex.conj_ofReal, map_zero]
    · have h1' : ¬ (-k = e1 ∨ -k = ne1) := fun h => h1 (hneg_1.mp h)
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : k = e2 ∨ k = ne2
      · have h2' : -k = e2 ∨ -k = ne2 := hneg_2.mpr h2
        simp only [h2, h2', ↓reduceIte]
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Complex.conj_ofReal, map_zero]
      · have h2' : ¬ (-k = e2 ∨ -k = ne2) := fun h => h2 (hneg_2.mp h)
        simp only [h2, h2', ↓reduceIte]
        simp
  set D4 : Finset Wavevector := {e1, ne1, e2, ne2}
  have hsupp : ∀ k : Wavevector, k ∉ D4 → u₀ k = 0 := by
    intro k hk
    simp only [D4, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    dsimp [u₀, beyondZhangLiuVelocity]
    have h1 : ¬ (k = e1 ∨ k = ne1) := by tauto
    have h2 : ¬ (k = e2 ∨ k = ne2) := by tauto
    change (if k = e1 ∨ k = ne1 then _ else if k = e2 ∨ k = ne2 then _ else 0) = 0
    simp only [h1, h2, ↓reduceIte]
  have hu₀_1 : TorusSummableXOne u₀ := by
    refine summable_of_ne_finset_zero (s := D4) fun k hk => ?_
    rw [hsupp k hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
  -- Exact evaluation ‖u₀‖_{𝒳⁻¹} = (14 / 5) * μ
  have hvn_1 : ∀ k ∈ D4, vecNorm (intToRealVec k) = 1 := by
    intro k hk
    simp only [D4, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      (unfold vecNorm vecNormSq vecDot intToRealVec;
       simp [Fin.sum_univ_three, e1, ne1, e2, ne2])
  have hcn_c : ∀ k ∈ D4, cVecNorm (u₀ k) = (7 / 10 : ℝ) * μ := by
    intro k hk
    have hc_nn : 0 ≤ (7 / 10 : ℝ) * μ := by positivity
    have hsq_eq : ((7 / 10 : ℝ) * μ) * ((7 / 10 : ℝ) * μ) = ((7 / 10 : ℝ) * μ) ^ 2 := (sq _).symm
    simp only [D4, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · have hu_val : u₀ e1 = ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)] := by
        dsimp [u₀, beyondZhangLiuVelocity]; simp [e1]
      rw [hu_val]; unfold cVecNorm cVecNormSq
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.normSq_zero, Complex.normSq_ofReal, zero_add]
      rw [hsq_eq, Real.sqrt_sq hc_nn]
    · have hu_val : u₀ ne1 = ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)] := by
        dsimp [u₀, beyondZhangLiuVelocity]; simp [ne1]
      rw [hu_val]; unfold cVecNorm cVecNormSq
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.normSq_zero, Complex.normSq_ofReal, zero_add]
      rw [hsq_eq, Real.sqrt_sq hc_nn]
    · have hu_val : u₀ e2 = ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0] := by
        have hnot : ¬ (e2 = e1 ∨ e2 = ne1) := by
          rintro (h | h) <;> [exact he1_ne_e2 h.symm; exact hne1_ne_e2 h.symm]
        dsimp [u₀, beyondZhangLiuVelocity]
        change (if e2 = e1 ∨ e2 = ne1 then _ else if e2 = e2 ∨ e2 = ne2 then _ else 0) = _
        simp only [hnot, true_or, ↓reduceIte]
      rw [hu_val]; unfold cVecNorm cVecNormSq
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.normSq_zero, Complex.normSq_ofReal, add_zero]
      rw [hsq_eq, Real.sqrt_sq hc_nn]
    · have hu_val : u₀ ne2 = ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0] := by
        have hnot : ¬ (ne2 = e1 ∨ ne2 = ne1) := by
          rintro (h | h) <;> [exact he1_ne_ne2 h.symm; exact hne1_ne_ne2 h.symm]
        dsimp [u₀, beyondZhangLiuVelocity]
        change (if ne2 = e1 ∨ ne2 = ne1 then _ else if ne2 = e2 ∨ ne2 = ne2 then _ else 0) = _
        simp only [hnot, or_true, ↓reduceIte]
      rw [hu_val]; unfold cVecNorm cVecNormSq
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.normSq_zero, Complex.normSq_ofReal, add_zero]
      rw [hsq_eq, Real.sqrt_sq hc_nn]
  have hxm1_val : torusXMinusOneNorm u₀ = (14 / 5 : ℝ) * μ := by
    unfold torusXMinusOneNorm
    rw [tsum_eq_sum (s := D4) fun k hk => by
      rw [hsupp k hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp]
    have hcongr_D4 : ∀ k ∈ D4,
        (if k = 0 then (0 : ℝ) else cVecNorm (u₀ k) / vecNorm (intToRealVec k)) =
          (7 / 10 : ℝ) * μ := by
      intro k hk
      have hk0 : k ≠ 0 := by
        simp only [D4, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> assumption
      simp only [hk0, ↓reduceIte, hvn_1 k hk, hcn_c k hk, div_one]
    rw [Finset.sum_congr rfl hcongr_D4, Finset.sum_const]
    have hcard : D4.card = 4 := by
      dsimp [D4]
      rw [Finset.card_insert_of_notMem (by simp [he1_ne_ne1, he1_ne_e2, he1_ne_ne2]),
        Finset.card_insert_of_notMem (by simp [hne1_ne_e2, hne1_ne_ne2]),
        Finset.card_insert_of_notMem (by simp [he2_ne_ne2]),
        Finset.card_singleton]
    rw [hcard, nsmul_eq_mul]; norm_num; ring
  have hgt_zl : zhangLiuRadius μ < torusXMinusOneNorm u₀ := by
    rw [hxm1_val]; unfold zhangLiuRadius
    have h15_lt_28 : 15 * Real.sqrt 3 < 28 := by
      have hsq : (15 * Real.sqrt 3) ^ 2 < (28 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hnn : 0 ≤ 15 * Real.sqrt 3 := by positivity
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hrat : 3 * Real.sqrt 3 / 2 < (14 / 5 : ℝ) := by linarith
    exact mul_lt_mul_of_pos_right hrat hμ
  have hlt_sd : torusXMinusOneNorm u₀ < solenoidalDualityRadius μ := by
    rw [hxm1_val]; unfold solenoidalDualityRadius
    exact mul_lt_mul_of_pos_right (by norm_num) hμ
  -- Nonvanishing nonlinearity at k = (1, 1, 0), component 2
  set kC : Wavevector := ![1, 1, 0]
  have hkC_ne0 : kC ≠ 0 := fun h => by have := congrFun h 0; norm_num [kC] at this
  have hnl_eval : torusConvectiveNonlinearity u₀ kC 2 =
      -Complex.I * (((7 / 10 : ℝ) * μ : ℝ) : ℂ) ^ 2 := by
    unfold torusConvectiveNonlinearity torusConvectiveBilinear
    simp only [hkC_ne0, ↓reduceIte]
    have hsum_m : ∀ m : Fin 3,
        (∑' p : Wavevector, realComplexDot (intToRealVec (kC - p)) (u₀ p) * u₀ (kC - p) m) =
          (![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ) ^ 2] : Vec3C) m := by
      intro m
      rw [tsum_eq_single e2]
      · have hkC_e2 : kC - e2 = e1 := by ext i; fin_cases i <;> simp [kC, e2, e1]
        rw [hkC_e2]
        have hue2 : u₀ e2 = ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0] := by
          have hnot : ¬ (e2 = e1 ∨ e2 = ne1) := by
            rintro (h | h) <;> [exact he1_ne_e2 h.symm; exact hne1_ne_e2 h.symm]
          dsimp [u₀, beyondZhangLiuVelocity]
          change (if e2 = e1 ∨ e2 = ne1 then _ else if e2 = e2 ∨ e2 = ne2 then _ else 0) = _
          simp only [hnot, true_or, ↓reduceIte]
        have hue1 : u₀ e1 = ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)] := by
          dsimp [u₀, beyondZhangLiuVelocity]; simp [e1]
        rw [hue2, hue1]
        have hdot : realComplexDot (intToRealVec e1)
            ![(((7 / 10 : ℝ) * μ : ℝ) : ℂ), 0, 0] = (((7 / 10 : ℝ) * μ : ℝ) : ℂ) := by
          unfold realComplexDot intToRealVec; simp [Fin.sum_univ_three, e1]
        rw [hdot]
        fin_cases m <;> simp [sq]
      · intro p hp_ne_e2
        by_cases hpD : p ∈ D4
        · simp only [D4, Finset.mem_insert, Finset.mem_singleton] at hpD
          rcases hpD with rfl | rfl | h_eq | rfl
          · -- p = e1: kC - e1 = e2, and e2 · u₀(e1) = (0,1,0) · (0,0,c) = 0
            have hkC_e1 : kC - e1 = e2 := by ext i; fin_cases i <;> simp [kC, e1, e2]
            have hue1 : u₀ e1 = ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)] := by
              dsimp [u₀, beyondZhangLiuVelocity]; simp [e1]
            rw [hkC_e1, hue1]
            have hdot0 : realComplexDot (intToRealVec e2)
                ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ)] = 0 := by
              unfold realComplexDot intToRealVec; simp [Fin.sum_univ_three, e2]
            rw [hdot0, zero_mul]
          · -- p = ne1: (kC - ne1) 0 = 2, so kC - ne1 ∉ D4
            have hnotD : kC - ne1 ∉ D4 := by
              simp only [D4, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
                (intro h; have := congrFun h 0; norm_num [kC, ne1, e1, e2, ne2] at this)
            rw [hsupp (kC - ne1) hnotD]; simp
          · exact absurd h_eq hp_ne_e2
          · -- p = ne2: (kC - ne2) 1 = 2, so kC - ne2 ∉ D4
            have hnotD : kC - ne2 ∉ D4 := by
              simp only [D4, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
                (intro h; have := congrFun h 1; norm_num [kC, ne2, e1, ne1, e2] at this)
            rw [hsupp (kC - ne2) hnotD]; simp
        · rw [hsupp p hpD]
          have hdot0 : realComplexDot (intToRealVec (kC - p)) 0 = 0 := by
            unfold realComplexDot; simp
          rw [hdot0, zero_mul]
    have hvec_eq : (fun m => ∑' p : Wavevector,
        realComplexDot (intToRealVec (kC - p)) (u₀ p) * u₀ (kC - p) m) =
        ![0, 0, (((7 / 10 : ℝ) * μ : ℝ) : ℂ) ^ 2] := funext hsum_m
    rw [hvec_eq]
    unfold lerayProject realComplexDot vecNormSq vecDot intToRealVec
    simp [Fin.sum_univ_three, kC]
  have hnl_ne0 : torusConvectiveNonlinearity u₀ ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 kC) 2
    rw [hnl_eval] at hval
    simp only [Pi.zero_apply, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, sq_eq_zero_iff,
      Complex.ofReal_eq_zero, false_or] at hval
    rcases hval with h | h <;> linarith
  obtain ⟨u, hu_mild, _, hu_c1, _, _, _, hu_uniq⟩ :=
    torus_navierStokes_global_mild_existence_32_11 hμ hmz₀ hdiv₀ hreal₀ hu₀_1 hlt_sd
  exact ⟨u₀, hmz₀, hdiv₀, hreal₀, hu₀_1, hxm1_val, hgt_zl, hlt_sd, hnl_eval, hnl_ne0,
    ⟨u, hu_mild, hu_c1, hu_uniq⟩⟩

end TruthMines.NavierStokesLeiLinRadius
