/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.TwoPiSqFloor

/-!
# Global Discrete `L³` Gagliardo–Nirenberg Profile Bounds and Upgraded Vacuum Isolation on `ℤ⁴`

Transfers the compiled compact-cube 4D `L³` Gagliardo–Nirenberg inequality
(`gagliardo_nirenberg_L3_4d_compact` in `Sobolev4D.lean`, with constant
`C_GN = (6561 * √6) / (65536 * π) ≈ 0.0780577`) directly to `ℓ²(ℤ⁴)` via globally `C¹`
cellwise symmetric `S`-ramp basis interpolants `bump(u) = s(1 + u) - s(u)` and 4-axis
Efron–Stein Bernoulli variance tensorization, completely bypassing both the scale-critical
`d = 4` Fourier–Hausdorff–Young logarithmic divergence on `𝕋⁴` and the `1 / 12` moment lower
bound on translation-invariant partition-of-unity smoothing kernels.

## Main Results
1. **`discrete_gagliardo_nirenberg_L3_Z4_symRamp`**: General 4D discrete `L³` Gagliardo–Nirenberg
   inequality on `SiteZ4` for any `SymRamp1D` profile `R`:
   `∑'_x f(x)³ ≤ (C_GN * (∫_0^1 R.ds²) * √(∑'_x f(x)²) + 3 * (∫_0^1 R.s(1 - R.s)) * M_inf) * ∑'_x ∑_i (f(x + e_i) - f(x))²`.
2. **`discrete_gagliardo_nirenberg_L3_Z4_hermite`**: Width-`α` (`α ∈ (0, 1]`) polynomial `C¹`
   cubic Hermite `S`-ramp (`6 u (1 - u)` slope, `∫ ds² = 6 / (5 α)`, `3 ∫ s(1 - s) = 27 α / 70`),
   achieving product `(6 / 5) * (27 / 70) = 81 / 175 < 1 / 2` for unconditional global stationary
   action gap lifting.
3. **`discrete_gagliardo_nirenberg_L3_Z4` & `discrete_gagliardo_nirenberg_L3_Z4_envelope`**:
   Sharp continuum-limit `S`-ramp bound (`α ∈ (0, 1]`, quadratic-cap rounding `ε → 0⁺`):
   `∑'_x f(x)³ ≤ ((C_GN / α) * √(∑'_x f(x)²) + (α / 2) * M_inf) * ∑'_x ∑_i (f(x + e_i) - f(x))²`,
   yielding the explicit concave profile envelope
   `C_{3, ℤ⁴}(μ) ≤ min_{α ∈ (0, 1]} (C_GN / α + (α / 2) * μ)`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. Globally `C¹` Symmetric 1D Ramps and Compactly Supported Basis Bumps -/

/-- A globally `C¹` symmetric 1D transition ramp `s : ℝ → [0, 1]` vanishing on `(-∞, 0]`,
equal to `1` on `[1, ∞)`, and satisfying `s(1 - t) = 1 - s(t)`. -/
structure SymRamp1D where
  s : ℝ → ℝ
  ds : ℝ → ℝ
  cont_s : Continuous s
  cont_ds : Continuous ds
  deriv_s : ∀ t : ℝ, HasDerivAt s (ds t) t
  zero_of_nonpos : ∀ {t : ℝ}, t ≤ 0 → s t = 0
  one_of_one_le : ∀ {t : ℝ}, 1 ≤ t → s t = 1
  ds_zero_of_nonpos : ∀ {t : ℝ}, t ≤ 0 → ds t = 0
  ds_zero_of_one_le : ∀ {t : ℝ}, 1 ≤ t → ds t = 0
  bounds : ∀ t : ℝ, 0 ≤ s t ∧ s t ≤ 1
  symm : ∀ t : ℝ, s (1 - t) = 1 - s t

namespace SymRamp1D

theorem int_s_eq_half (R : SymRamp1D) :
    (∫ t in (0 : ℝ)..1, R.s t) = 1 / 2 := by
  have hcomp : (∫ t in (0 : ℝ)..1, R.s (1 - t)) = ∫ t in (0 : ℝ)..1, R.s t := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => R.s t) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at h
    exact h
  have hsum : (∫ t in (0 : ℝ)..1, (R.s t + R.s (1 - t))) = 1 := by
    have hcongr : ∀ t : ℝ, R.s t + R.s (1 - t) = 1 := fun t => by rw [R.symm t]; ring
    simp_rw [hcongr]
    simp
  have hadd : (∫ t in (0 : ℝ)..1, (R.s t + R.s (1 - t))) =
      (∫ t in (0 : ℝ)..1, R.s t) + (∫ t in (0 : ℝ)..1, R.s (1 - t)) :=
    intervalIntegral.integral_add (R.cont_s.intervalIntegrable 0 1)
      ((R.cont_s.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
  linarith

theorem int_one_sub_s_eq_half (R : SymRamp1D) :
    (∫ t in (0 : ℝ)..1, (1 - R.s t)) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        (R.cont_s.intervalIntegrable 0 1),
      R.int_s_eq_half]
  simp; norm_num

/-- Compactly supported `C¹` basis bump `φ(u) = s(1 + u) - s(u)` supported in `[-1, 1]`. -/
def bump (R : SymRamp1D) (u : ℝ) : ℝ :=
  R.s (1 + u) - R.s u

/-- Derivative `φ'(u) = s'(1 + u) - s'(u)` of `bump R`. -/
def dbump (R : SymRamp1D) (u : ℝ) : ℝ :=
  R.ds (1 + u) - R.ds u

theorem cont_bump (R : SymRamp1D) : Continuous R.bump :=
  (R.cont_s.comp (continuous_const.add continuous_id)).sub R.cont_s

theorem cont_dbump (R : SymRamp1D) : Continuous R.dbump :=
  (R.cont_ds.comp (continuous_const.add continuous_id)).sub R.cont_ds

theorem hasDerivAt_bump (R : SymRamp1D) (u : ℝ) :
    HasDerivAt R.bump (R.dbump u) u := by
  unfold bump dbump
  have h1 : HasDerivAt (fun x : ℝ => R.s (1 + x)) (R.ds (1 + u) * 1) u :=
    (R.deriv_s (1 + u)).comp u ((hasDerivAt_id u).const_add 1)
  rw [mul_one] at h1
  exact h1.sub (R.deriv_s u)

theorem bump_eq_zero_of_le_neg_one (R : SymRamp1D) {u : ℝ} (hu : u ≤ -1) :
    R.bump u = 0 := by
  unfold bump
  rw [R.zero_of_nonpos (by linarith), R.zero_of_nonpos (by linarith), sub_self]

theorem bump_eq_zero_of_one_le (R : SymRamp1D) {u : ℝ} (hu : 1 ≤ u) :
    R.bump u = 0 := by
  unfold bump
  rw [R.one_of_one_le (by linarith), R.one_of_one_le hu, sub_self]

theorem bump_eq_one_sub_on (R : SymRamp1D) {u : ℝ} (hu0 : 0 ≤ u) :
    R.bump u = 1 - R.s u := by
  unfold bump
  rw [R.one_of_one_le (by linarith)]

theorem bump_sub_one_eq_on (R : SymRamp1D) {u : ℝ} (hu1 : u ≤ 1) :
    R.bump (u - 1) = R.s u := by
  unfold bump
  have hz : R.s (u - 1) = 0 := R.zero_of_nonpos (by linarith)
  rw [hz, sub_zero, show 1 + (u - 1) = u by ring]

theorem dbump_eq_zero_of_le_neg_one (R : SymRamp1D) {u : ℝ} (hu : u ≤ -1) :
    R.dbump u = 0 := by
  unfold dbump
  rw [R.ds_zero_of_nonpos (by linarith), R.ds_zero_of_nonpos (by linarith), sub_self]

theorem dbump_eq_zero_of_one_le (R : SymRamp1D) {u : ℝ} (hu : 1 ≤ u) :
    R.dbump u = 0 := by
  unfold dbump
  rw [R.ds_zero_of_one_le (by linarith), R.ds_zero_of_one_le hu, sub_self]

theorem dbump_eq_neg_ds_on (R : SymRamp1D) {u : ℝ} (hu0 : 0 ≤ u) :
    R.dbump u = -R.ds u := by
  unfold dbump
  rw [R.ds_zero_of_one_le (by linarith), zero_sub]

theorem dbump_sub_one_eq_ds_on (R : SymRamp1D) {u : ℝ} (hu1 : u ≤ 1) :
    R.dbump (u - 1) = R.ds u := by
  unfold dbump
  have hz : R.ds (u - 1) = 0 := R.ds_zero_of_nonpos (by linarith)
  rw [hz, sub_zero, show 1 + (u - 1) = u by ring]

theorem bump_nonneg (R : SymRamp1D) (u : ℝ) : 0 ≤ R.bump u := by
  by_cases h1 : u ≤ -1
  · rw [R.bump_eq_zero_of_le_neg_one h1]
  · by_cases h0 : u ≤ 0
    · unfold bump
      rw [R.zero_of_nonpos h0, sub_zero]
      exact (R.bounds (1 + u)).1
    · by_cases h2 : u ≤ 1
      · rw [R.bump_eq_one_sub_on (by linarith)]
        linarith [(R.bounds u).2]
      · rw [R.bump_eq_zero_of_one_le (by linarith)]

/-- Width-`α` (`α ∈ (0, 1]`) symmetric rescaling `s_α(t) = s((t - (1 - α)/2) / α)`. -/
noncomputable def rescale (R : SymRamp1D) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : SymRamp1D where
  s t := R.s ((t - (1 - α) / 2) / α)
  ds t := R.ds ((t - (1 - α) / 2) / α) / α
  cont_s := R.cont_s.comp ((continuous_id.sub continuous_const).div_const α)
  cont_ds := (R.cont_ds.comp ((continuous_id.sub continuous_const).div_const α)).div_const α
  deriv_s t := by
    have haff : HasDerivAt (fun x : ℝ => (x - (1 - α) / 2) / α) (1 / α) t :=
      (((hasDerivAt_id' t).sub_const ((1 - α) / 2)).div_const α)
    exact ((R.deriv_s ((t - (1 - α) / 2) / α)).comp t haff).congr_deriv (by ring)
  zero_of_nonpos {t} ht := R.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hα0))
  one_of_one_le {t} ht := R.one_of_one_le ((one_le_div hα0).mpr (by linarith))
  ds_zero_of_nonpos {t} ht := by
    rw [R.ds_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hα0)), zero_div]
  ds_zero_of_one_le {t} ht := by
    rw [R.ds_zero_of_one_le ((one_le_div hα0).mpr (by linarith)), zero_div]
  bounds t := R.bounds _
  symm t := by
    have harg : (1 - t - (1 - α) / 2) / α = 1 - (t - (1 - α) / 2) / α := by
      field_simp [ne_of_gt hα0]; ring
    rw [harg, R.symm]

theorem int_ds_sq_rescale (R : SymRamp1D) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∫ t in (0 : ℝ)..1, (R.rescale hα0 hα1).ds t ^ 2) =
      (1 / α) * ∫ u in (0 : ℝ)..1, R.ds u ^ 2 := by
  let a : ℝ := (1 - α) / 2
  let b : ℝ := (1 + α) / 2
  have h0a : 0 ≤ a := by dsimp [a]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hc : Continuous (fun t : ℝ => (R.rescale hα0 hα1).ds t ^ 2) :=
    (R.rescale hα0 hα1).cont_ds.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
        (hc.intervalIntegrable a 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
        (hc.intervalIntegrable b 1)]
  have hz1 : (∫ t in (0 : ℝ)..a, (R.rescale hα0 hα1).ds t ^ 2) = 0 := by
    have hcongr : EqOn (fun t : ℝ => (R.rescale hα0 hα1).ds t ^ 2) (fun _ => 0) (uIcc 0 a) := by
      intro t ht; rw [uIcc_of_le h0a] at ht
      dsimp only [rescale]; dsimp [a] at ht
      rw [R.ds_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (le_of_lt hα0))]
      norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hz2 : (∫ t in b..1, (R.rescale hα0 hα1).ds t ^ 2) = 0 := by
    have hcongr : EqOn (fun t : ℝ => (R.rescale hα0 hα1).ds t ^ 2) (fun _ => 0) (uIcc b 1) := by
      intro t ht; rw [uIcc_of_le hb1] at ht
      dsimp only [rescale]
      have hge1 : 1 ≤ (t - a) / α := (one_le_div hα0).mpr (by dsimp [a, b] at ht ⊢; linarith [ht.1])
      rw [R.ds_zero_of_one_le hge1]; norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hz1, hz2, zero_add, add_zero]
  change (∫ t in a..b, (R.ds ((t - a) / α) / α) ^ 2) = _
  have hrew : (fun t : ℝ => (R.ds ((t - a) / α) / α) ^ 2) =
      fun t : ℝ => (1 / α ^ 2) * (R.ds ((1 / α) * t + (-a / α)) ^ 2) := by
    funext t
    have harg : (t - a) / α = (1 / α) * t + (-a / α) := by field_simp [ne_of_gt hα0]; ring
    rw [harg]; field_simp [ne_of_gt hα0]
  rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun u => R.ds u ^ 2)
        (show (1 / α : ℝ) ≠ 0 from one_div_ne_zero (ne_of_gt hα0)) (-a / α)]
  have ha0 : (1 / α) * a + (-a / α) = 0 := by field_simp [ne_of_gt hα0]; ring
  have hb0 : (1 / α) * b + (-a / α) = 1 := by dsimp [a, b]; field_simp [ne_of_gt hα0]; ring
  rw [ha0, hb0]
  simp only [smul_eq_mul, one_div, inv_inv]
  field_simp [ne_of_gt hα0]

theorem int_var_rescale (R : SymRamp1D) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∫ t in (0 : ℝ)..1, (R.rescale hα0 hα1).s t * (1 - (R.rescale hα0 hα1).s t)) =
      α * ∫ u in (0 : ℝ)..1, R.s u * (1 - R.s u) := by
  let a : ℝ := (1 - α) / 2
  let b : ℝ := (1 + α) / 2
  have h0a : 0 ≤ a := by dsimp [a]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  let g (t : ℝ) : ℝ := (R.rescale hα0 hα1).s t * (1 - (R.rescale hα0 hα1).s t)
  have hc : Continuous g := (R.rescale hα0 hα1).cont_s.mul (continuous_const.sub (R.rescale hα0 hα1).cont_s)
  change (∫ t in (0 : ℝ)..1, g t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
        (hc.intervalIntegrable a 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
        (hc.intervalIntegrable b 1)]
  have hz1 : (∫ t in (0 : ℝ)..a, g t) = 0 := by
    have hcongr : EqOn g (fun _ => 0) (uIcc 0 a) := by
      intro t ht; rw [uIcc_of_le h0a] at ht; dsimp only [g, rescale]; dsimp [a] at ht
      rw [R.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (le_of_lt hα0)), zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hz2 : (∫ t in b..1, g t) = 0 := by
    have hcongr : EqOn g (fun _ => 0) (uIcc b 1) := by
      intro t ht; rw [uIcc_of_le hb1] at ht; dsimp only [g, rescale]
      have hge1 : 1 ≤ (t - a) / α := (one_le_div hα0).mpr (by dsimp [a, b] at ht ⊢; linarith [ht.1])
      rw [R.one_of_one_le hge1, sub_self, mul_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hz1, hz2, zero_add, add_zero]
  have hrew : g = fun t : ℝ => (fun u => R.s u * (1 - R.s u)) ((1 / α) * t + (-a / α)) := by
    funext t; dsimp only [g, rescale]
    have harg : (t - a) / α = (1 / α) * t + (-a / α) := by field_simp [ne_of_gt hα0]; ring
    rw [harg]
  rw [hrew, intervalIntegral.integral_comp_mul_add (fun u => R.s u * (1 - R.s u))
        (show (1 / α : ℝ) ≠ 0 from one_div_ne_zero (ne_of_gt hα0)) (-a / α)]
  have ha0 : (1 / α) * a + (-a / α) = 0 := by field_simp [ne_of_gt hα0]; ring
  have hb0 : (1 / α) * b + (-a / α) = 1 := by dsimp [a, b]; field_simp [ne_of_gt hα0]; ring
  rw [ha0, hb0]; simp [smul_eq_mul]

end SymRamp1D

/-! ### 2. Concrete `SymRamp1D` Profiles: Polynomial Cubic Hermite and Quadratic-Cap Ramps -/

def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clamp01_bounds (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private theorem clamp01_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith), max_eq_left ht]

private theorem clamp01_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01
  rw [min_eq_left ht, max_eq_right zero_le_one]

private theorem clamp01_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

/-- Derivative `6 u (1 - u)` on `[0, 1]` (clamped to `0` outside `[0, 1]`) of the cubic Hermite ramp. -/
def hermiteSlope1D (t : ℝ) : ℝ :=
  6 * clamp01 t * (1 - clamp01 t)

theorem continuous_hermiteSlope1D : Continuous hermiteSlope1D := by
  unfold hermiteSlope1D
  exact (continuous_const.mul continuous_clamp01).mul (continuous_const.sub continuous_clamp01)

/-- Unit cubic Hermite ramp `3 t² - 2 t³` on `[0, 1]`, defined as `∫_0^t hermiteSlope1D`. -/
noncomputable def hermiteRamp1D (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, hermiteSlope1D u

private theorem hermiteRamp1D_eq_poly_on {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteRamp1D t = 3 * t ^ 2 - 2 * t ^ 3 := by
  unfold hermiteRamp1D
  have hcongr : EqOn hermiteSlope1D (fun u : ℝ => 6 * u * (1 - u)) (uIcc 0 t) := by
    intro u hu; rw [uIcc_of_le h0] at hu
    unfold hermiteSlope1D
    dsimp only
    rw [clamp01_eq_self hu.1 (le_trans hu.2 h1)]
  rw [intervalIntegral.integral_congr hcongr]
  have hd : ∀ u ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * u * (1 - u)) u := fun u _ => by
    have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * u ^ 1)) u :=
      (hasDerivAt_pow 2 u).const_mul 3
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul 2
    convert h2.sub h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).intervalIntegrable 0 t)]
  ring

/-- Unit `SymRamp1D` instance for the `C¹` polynomial cubic Hermite ramp `3 t² - 2 t³`. -/
noncomputable def hermiteUnit : SymRamp1D where
  s := hermiteRamp1D
  ds := hermiteSlope1D
  cont_s := by
    have h : ∀ t, HasDerivAt hermiteRamp1D (hermiteSlope1D t) t := fun t =>
      (intervalIntegral.integral_hasStrictDerivAt_right
        (continuous_hermiteSlope1D.intervalIntegrable 0 t)
        (continuous_hermiteSlope1D.stronglyMeasurableAtFilter volume (𝓝 t))
        continuous_hermiteSlope1D.continuousAt).hasDerivAt
    exact continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  cont_ds := continuous_hermiteSlope1D
  deriv_s t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (continuous_hermiteSlope1D.intervalIntegrable 0 t)
      (continuous_hermiteSlope1D.stronglyMeasurableAtFilter volume (𝓝 t))
      continuous_hermiteSlope1D.continuousAt).hasDerivAt
  zero_of_nonpos {t} ht := by
    unfold hermiteRamp1D
    have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 0 t) := by
      intro u hu; rw [uIcc_of_ge ht] at hu
      unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_zero_of_nonpos hu.2]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  one_of_one_le {t} ht := by
    unfold hermiteRamp1D
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (continuous_hermiteSlope1D.intervalIntegrable 0 1)
          (continuous_hermiteSlope1D.intervalIntegrable 1 t)]
    have hbase : (∫ u in (0 : ℝ)..1, hermiteSlope1D u) = 1 := by
      have h2 := hermiteRamp1D_eq_poly_on (t := 1) zero_le_one (le_refl 1)
      unfold hermiteRamp1D at h2; norm_num at h2; exact h2
    have htail : (∫ u in (1 : ℝ)..t, hermiteSlope1D u) = 0 := by
      have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 1 t) := by
        intro u hu; rw [uIcc_of_le ht] at hu
        unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_one_of_one_le hu.1]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  ds_zero_of_nonpos {t} ht := by
    unfold hermiteSlope1D; rw [clamp01_eq_zero_of_nonpos ht]; ring
  ds_zero_of_one_le {t} ht := by
    unfold hermiteSlope1D; rw [clamp01_eq_one_of_one_le ht]; ring
  bounds t := by
    by_cases h0 : t ≤ 0
    · have hz : hermiteRamp1D t = 0 := by
        unfold hermiteRamp1D
        have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 0 t) := by
          intro u hu; rw [uIcc_of_ge h0] at hu
          unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_zero_of_nonpos hu.2]; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hz]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases h1 : t ≤ 1
      · rw [hermiteRamp1D_eq_poly_on (by linarith) h1]
        constructor
        · have hfac : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
          rw [hfac]; exact mul_nonneg (sq_nonneg t) (by linarith)
        · have hfac : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
          linarith [mul_nonneg (sq_nonneg (1 - t)) (show (0 : ℝ) ≤ 1 + 2 * t by linarith)]
      · have hone : hermiteRamp1D t = 1 := by
          unfold hermiteRamp1D
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (continuous_hermiteSlope1D.intervalIntegrable 0 1)
                (continuous_hermiteSlope1D.intervalIntegrable 1 t)]
          have h2 := hermiteRamp1D_eq_poly_on (t := 1) zero_le_one (le_refl 1)
          unfold hermiteRamp1D at h2
          have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 1 t) := by
            intro u hu; rw [uIcc_of_le (by linarith)] at hu
            unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_one_of_one_le hu.1]; ring
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]; linarith
        rw [hone]; exact ⟨zero_le_one, le_rfl⟩
  symm t := by
    by_cases h0 : t ≤ 0
    · have hz : hermiteRamp1D t = 0 := by
        unfold hermiteRamp1D
        have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 0 t) := by
          intro u hu; rw [uIcc_of_ge h0] at hu
          unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_zero_of_nonpos hu.2]; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have hone : hermiteRamp1D (1 - t) = 1 := by
        unfold hermiteRamp1D
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (continuous_hermiteSlope1D.intervalIntegrable 0 1)
              (continuous_hermiteSlope1D.intervalIntegrable 1 (1 - t))]
        have h2 := hermiteRamp1D_eq_poly_on (t := 1) zero_le_one (le_refl 1)
        unfold hermiteRamp1D at h2
        have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 1 (1 - t)) := by
          intro u hu; rw [uIcc_of_le (by linarith)] at hu
          unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_one_of_one_le hu.1]; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]; linarith
      rw [hz, hone]; ring
    · by_cases h1 : t ≤ 1
      · rw [hermiteRamp1D_eq_poly_on (by linarith) h1,
            hermiteRamp1D_eq_poly_on (by linarith) (by linarith)]
        ring
      · have hone : hermiteRamp1D t = 1 := by
          unfold hermiteRamp1D
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (continuous_hermiteSlope1D.intervalIntegrable 0 1)
                (continuous_hermiteSlope1D.intervalIntegrable 1 t)]
          have h2 := hermiteRamp1D_eq_poly_on (t := 1) zero_le_one (le_refl 1)
          unfold hermiteRamp1D at h2
          have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 1 t) := by
            intro u hu; rw [uIcc_of_le (by linarith)] at hu
            unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_one_of_one_le hu.1]; ring
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]; linarith
        have hz : hermiteRamp1D (1 - t) = 0 := by
          unfold hermiteRamp1D
          have hcongr : EqOn hermiteSlope1D (fun _ => 0) (uIcc 0 (1 - t)) := by
            intro u hu; rw [uIcc_of_ge (by linarith)] at hu
            unfold hermiteSlope1D; dsimp only; rw [clamp01_eq_zero_of_nonpos hu.2]; ring
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
        rw [hone, hz, sub_self]

theorem int_hermiteUnit_ds_sq :
    (∫ u in (0 : ℝ)..1, hermiteUnit.ds u ^ 2) = 6 / 5 := by
  change (∫ u in (0 : ℝ)..1, hermiteSlope1D u ^ 2) = 6 / 5
  have hcongr : EqOn (fun u : ℝ => hermiteSlope1D u ^ 2)
      (fun u : ℝ => 36 * u ^ 2 - 72 * u ^ 3 + 36 * u ^ 4) (uIcc 0 1) := by
    intro u hu; rw [uIcc_of_le zero_le_one] at hu
    dsimp only [hermiteSlope1D]
    rw [clamp01_eq_self hu.1 hu.2]; ring
  rw [intervalIntegral.integral_congr hcongr]
  let P (x : ℝ) : ℝ := 12 * x ^ 3 - 18 * x ^ 4 + (36 / 5 : ℝ) * x ^ 5
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt P (36 * u ^ 2 - 72 * u ^ 3 + 36 * u ^ 4) u := fun u _ => by
    dsimp [P]
    have d3 := (hasDerivAt_pow 3 u).const_mul 12
    have d4 := (hasDerivAt_pow 4 u).const_mul 18
    have d5 := (hasDerivAt_pow 5 u).const_mul (36 / 5 : ℝ)
    convert (d3.sub d4).add d5 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul (continuous_pow 3))).add
      (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1)]
  dsimp [P]; norm_num

theorem int_hermiteUnit_var :
    (∫ u in (0 : ℝ)..1, hermiteUnit.s u * (1 - hermiteUnit.s u)) = 9 / 70 := by
  change (∫ u in (0 : ℝ)..1, hermiteRamp1D u * (1 - hermiteRamp1D u)) = 9 / 70
  have hcongr : EqOn (fun u : ℝ => hermiteRamp1D u * (1 - hermiteRamp1D u))
      (fun u : ℝ => 3 * u ^ 2 - 2 * u ^ 3 - 9 * u ^ 4 + 12 * u ^ 5 - 4 * u ^ 6) (uIcc 0 1) := by
    intro u hu; rw [uIcc_of_le zero_le_one] at hu
    dsimp only
    rw [hermiteRamp1D_eq_poly_on hu.1 hu.2]; ring
  rw [intervalIntegral.integral_congr hcongr]
  let P (x : ℝ) : ℝ :=
    x ^ 3 - (1 / 2 : ℝ) * x ^ 4 - (9 / 5 : ℝ) * x ^ 5 + 2 * x ^ 6 - (4 / 7 : ℝ) * x ^ 7
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt P (3 * u ^ 2 - 2 * u ^ 3 - 9 * u ^ 4 + 12 * u ^ 5 - 4 * u ^ 6) u := fun u _ => by
    dsimp [P]
    have d3 := hasDerivAt_pow 3 u
    have d4 := (hasDerivAt_pow 4 u).const_mul (1 / 2 : ℝ)
    have d5 := (hasDerivAt_pow 5 u).const_mul (9 / 5 : ℝ)
    have d6 := (hasDerivAt_pow 6 u).const_mul 2
    have d7 := (hasDerivAt_pow 7 u).const_mul (4 / 7 : ℝ)
    convert (((d3.sub d4).sub d5).add d6).sub d7 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul (continuous_pow 3))).sub
      (continuous_const.mul (continuous_pow 4))).add
      (continuous_const.mul (continuous_pow 5))).sub
      (continuous_const.mul (continuous_pow 6))).intervalIntegrable 0 1)]
  dsimp [P]; norm_num

/-- Trapezoidal `C⁰` slope of width-`ε` (`0 < ε < 1 / 2`) quadratic-cap ramp on `[0, 1]`. -/
noncomputable def quadCapSlope1D (ε t : ℝ) : ℝ :=
  max 0 (min (1 / (1 - ε)) (min (t / (ε * (1 - ε))) ((1 - t) / (ε * (1 - ε)))))

theorem continuous_quadCapSlope1D (ε : ℝ) : Continuous (quadCapSlope1D ε) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.div_const (ε * (1 - ε)))).min
      (((continuous_const.sub continuous_id).div_const (ε * (1 - ε))))))

noncomputable def quadCapRamp1D (ε t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, quadCapSlope1D ε u

private theorem quadCapSlope1D_symm (ε t : ℝ) :
    quadCapSlope1D ε (1 - t) = quadCapSlope1D ε t := by
  unfold quadCapSlope1D
  rw [show 1 - (1 - t) = t by ring, min_comm ((1 - t) / (ε * (1 - ε))) (t / (ε * (1 - ε)))]

private theorem quadCapSlope1D_bounds {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) :
    0 ≤ quadCapSlope1D ε t ∧ quadCapSlope1D ε t ≤ 1 / (1 - ε) := by
  have h1m : 0 < 1 - ε := by linarith
  unfold quadCapSlope1D
  exact ⟨le_max_left 0 _, max_le (by positivity) (min_le_left _ _)⟩

private theorem int_quadCapSlope1D_zero_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∫ u in (0 : ℝ)..1, quadCapSlope1D ε u) = 1 := by
  have hc := continuous_quadCapSlope1D ε
  have h1m : 0 < 1 - ε := by linarith
  have hden : 0 < ε * (1 - ε) := mul_pos hε0 h1m
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable ε (1 - ε)) (hc.intervalIntegrable (1 - ε) 1)]
  have h_left : (∫ u in (0 : ℝ)..ε, quadCapSlope1D ε u) = ε / (2 * (1 - ε)) := by
    have hcongr : EqOn (quadCapSlope1D ε) (fun u : ℝ => u / (ε * (1 - ε))) (uIcc 0 ε) := by
      intro u hu; rw [uIcc_of_le (le_of_lt hε0)] at hu
      unfold quadCapSlope1D
      have hle_R : u / (ε * (1 - ε)) ≤ (1 - u) / (ε * (1 - ε)) :=
        div_le_div_of_nonneg_right (by linarith [hu.2]) (le_of_lt hden)
      have hle_top : u / (ε * (1 - ε)) ≤ 1 / (1 - ε) := by
        rw [div_le_div_iff₀ hden h1m]; nlinarith [hu.2]
      rw [min_eq_left hle_R, min_eq_right hle_top,
          max_eq_right (div_nonneg hu.1 (le_of_lt hden))]
    rw [intervalIntegral.integral_congr hcongr]
    let P (x : ℝ) : ℝ := x ^ 2 / (2 * ε * (1 - ε))
    have hd : ∀ u ∈ uIcc (0 : ℝ) ε, HasDerivAt P (u / (ε * (1 - ε))) u := fun u _ => by
      dsimp [P]
      convert (hasDerivAt_pow 2 u).div_const (2 * ε * (1 - ε)) using 1
      field_simp [ne_of_gt hε0, ne_of_gt h1m]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.div_const _).intervalIntegrable 0 ε)]
    dsimp [P]; field_simp [ne_of_gt hε0, ne_of_gt h1m]; ring
  have h_right : (∫ u in (1 - ε)..1, quadCapSlope1D ε u) = ε / (2 * (1 - ε)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (quadCapSlope1D ε) (1 : ℝ)
      (a := (1 - ε)) (b := 1)
    simp only [sub_self, show 1 - (1 - ε) = ε by ring] at hcomp
    simp_rw [quadCapSlope1D_symm] at hcomp
    linarith [hcomp, h_left]
  have h_mid : (∫ u in ε..(1 - ε), quadCapSlope1D ε u) = (1 - 2 * ε) / (1 - ε) := by
    have hle_mid : ε ≤ 1 - ε := by linarith
    have hcongr : EqOn (quadCapSlope1D ε) (fun _ : ℝ => 1 / (1 - ε)) (uIcc ε (1 - ε)) := by
      intro u hu; rw [uIcc_of_le hle_mid] at hu
      unfold quadCapSlope1D
      have hge1 : 1 / (1 - ε) ≤ u / (ε * (1 - ε)) := by
        rw [div_le_div_iff₀ h1m hden]; nlinarith [hu.1]
      have hge2 : 1 / (1 - ε) ≤ (1 - u) / (ε * (1 - ε)) := by
        rw [div_le_div_iff₀ h1m hden]; nlinarith [hu.2]
      rw [min_eq_left (le_min hge1 hge2), max_eq_right (by positivity)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp [smul_eq_mul]; field_simp [ne_of_gt h1m]; ring
  rw [h_left, h_mid, h_right]
  field_simp [ne_of_gt h1m]; ring

/-- Unit `SymRamp1D` instance with quadratic corner caps of width `ε ∈ (0, 1 / 2)`. -/
noncomputable def quadCapUnit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : SymRamp1D where
  s := quadCapRamp1D ε
  ds := quadCapSlope1D ε
  cont_s := by
    have hc := continuous_quadCapSlope1D ε
    have h : ∀ t, HasDerivAt (quadCapRamp1D ε) (quadCapSlope1D ε t) t := fun t =>
      (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 t)
        (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).hasDerivAt
    exact continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  cont_ds := continuous_quadCapSlope1D ε
  deriv_s t := by
    have hc := continuous_quadCapSlope1D ε
    exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).hasDerivAt
  zero_of_nonpos {t} ht := by
    unfold quadCapRamp1D
    have hden : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
    have hcongr : EqOn (quadCapSlope1D ε) (fun _ => 0) (uIcc 0 t) := by
      intro u hu; rw [uIcc_of_ge ht] at hu
      unfold quadCapSlope1D
      have hnp : u / (ε * (1 - ε)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 (le_of_lt hden)
      exact max_eq_left (le_trans (min_le_of_right_le (min_le_of_left_le hnp)) le_rfl)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  one_of_one_le {t} ht := by
    have hc := continuous_quadCapSlope1D ε
    have hden : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
    unfold quadCapRamp1D
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t),
        int_quadCapSlope1D_zero_one hε0 hε1]
    have hcongr : EqOn (quadCapSlope1D ε) (fun _ => 0) (uIcc 1 t) := by
      intro u hu; rw [uIcc_of_le ht] at hu
      unfold quadCapSlope1D
      have hnp : (1 - u) / (ε * (1 - ε)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (le_of_lt hden)
      exact max_eq_left (le_trans (min_le_of_right_le (min_le_of_right_le hnp)) le_rfl)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]
  ds_zero_of_nonpos {t} ht := by
    unfold quadCapSlope1D
    have hden : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
    have hnp : t / (ε * (1 - ε)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (le_of_lt hden)
    exact max_eq_left (le_trans (min_le_of_right_le (min_le_of_left_le hnp)) le_rfl)
  ds_zero_of_one_le {t} ht := by
    unfold quadCapSlope1D
    have hden : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
    have hnp : (1 - t) / (ε * (1 - ε)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
    exact max_eq_left (le_trans (min_le_of_right_le (min_le_of_right_le hnp)) le_rfl)
  bounds t := by
    have hc := continuous_quadCapSlope1D ε
    by_cases h0 : t ≤ 0
    · have hz : quadCapRamp1D ε t = 0 := by
        unfold quadCapRamp1D
        have hden : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
        have hcongr : EqOn (quadCapSlope1D ε) (fun _ => 0) (uIcc 0 t) := by
          intro u hu; rw [uIcc_of_ge h0] at hu; unfold quadCapSlope1D
          exact max_eq_left (min_le_of_right_le (min_le_of_left_le
            (div_nonpos_of_nonpos_of_nonneg hu.2 (le_of_lt hden))))
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hz]; exact ⟨le_rfl, zero_le_one⟩
    · constructor
      · unfold quadCapRamp1D
        exact integral_nonneg (by linarith) fun u _ => (quadCapSlope1D_bounds hε0 hε1 u).1
      · by_cases h1 : t ≤ 1
        · unfold quadCapRamp1D
          rw [← int_quadCapSlope1D_zero_one hε0 hε1,
              ← intervalIntegral.integral_add_adjacent_intervals
                (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
          have hnn : 0 ≤ ∫ u in t..1, quadCapSlope1D ε u :=
            integral_nonneg h1 fun u _ => (quadCapSlope1D_bounds hε0 hε1 u).1
          linarith
        · have hone : quadCapRamp1D ε t = 1 := by
            have hden : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
            unfold quadCapRamp1D
            rw [← intervalIntegral.integral_add_adjacent_intervals
                  (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t),
                int_quadCapSlope1D_zero_one hε0 hε1]
            have hcongr : EqOn (quadCapSlope1D ε) (fun _ => 0) (uIcc 1 t) := by
              intro u hu; rw [uIcc_of_le (by linarith)] at hu; unfold quadCapSlope1D
              exact max_eq_left (min_le_of_right_le (min_le_of_right_le
                (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (le_of_lt hden))))
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]
          rw [hone]
  symm t := by
    have hc := continuous_quadCapSlope1D ε
    unfold quadCapRamp1D
    have hcomp := intervalIntegral.integral_comp_sub_left (quadCapSlope1D ε) (1 : ℝ)
      (a := 0) (b := 1 - t)
    simp only [sub_zero, show 1 - (1 - t) = t by ring] at hcomp
    simp_rw [quadCapSlope1D_symm] at hcomp
    have htot := int_quadCapSlope1D_zero_one hε0 hε1
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)
    linarith

theorem int_quadCapUnit_ds_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∫ u in (0 : ℝ)..1, (quadCapUnit hε0 hε1).ds u ^ 2) ≤ 1 / (1 - ε) := by
  have hc := continuous_quadCapSlope1D ε
  change (∫ u in (0 : ℝ)..1, quadCapSlope1D ε u ^ 2) ≤ 1 / (1 - ε)
  calc (∫ u in (0 : ℝ)..1, quadCapSlope1D ε u ^ 2)
      ≤ ∫ u in (0 : ℝ)..1, (1 / (1 - ε)) * quadCapSlope1D ε u :=
        integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable 0 1)
          ((continuous_const.mul hc).intervalIntegrable 0 1) fun u _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (quadCapSlope1D_bounds hε0 hε1 u).2
              (quadCapSlope1D_bounds hε0 hε1 u).1
    _ = (1 / (1 - ε)) * ∫ u in (0 : ℝ)..1, quadCapSlope1D ε u :=
        intervalIntegral.integral_const_mul _ _
    _ = 1 / (1 - ε) := by rw [int_quadCapSlope1D_zero_one hε0 hε1, mul_one]

theorem int_quadCapUnit_var_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∫ u in (0 : ℝ)..1, (quadCapUnit hε0 hε1).s u * (1 - (quadCapUnit hε0 hε1).s u)) ≤
      1 / 6 + ε := by
  let R := quadCapUnit hε0 hε1
  have hc := continuous_quadCapSlope1D ε
  have h1m : 0 < 1 - ε := by linarith
  have hupper : ∀ u ∈ Icc (0 : ℝ) 1, R.s u - u ≤ ε := fun u hu => by
    have h1 : (1 - ε) * R.s u ≤ u := by
      change (1 - ε) * (∫ τ in (0 : ℝ)..u, quadCapSlope1D ε τ) ≤ u
      rw [← intervalIntegral.integral_const_mul]
      calc (∫ τ in (0 : ℝ)..u, (1 - ε) * quadCapSlope1D ε τ)
          ≤ ∫ _τ in (0 : ℝ)..u, (1 : ℝ) :=
            integral_mono_on hu.1 ((continuous_const.mul hc).intervalIntegrable 0 u)
              (continuous_const.intervalIntegrable 0 u) fun τ _ => by
                have hb := (quadCapSlope1D_bounds hε0 hε1 τ).2
                calc (1 - ε) * quadCapSlope1D ε τ
                    ≤ (1 - ε) * (1 / (1 - ε)) := mul_le_mul_of_nonneg_left hb (le_of_lt h1m)
                  _ = 1 := mul_one_div_cancel (ne_of_gt h1m)
        _ = u := by simp
    have hsb := (R.bounds u).2
    nlinarith
  have habs : ∀ u ∈ Icc (0 : ℝ) 1, |R.s u - u| ≤ ε := fun u hu => by
    rw [abs_le]
    refine ⟨?_, hupper u hu⟩
    have h2 := hupper (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [R.symm u] at h2
    linarith
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, R.s u * (1 - R.s u) ≤ u * (1 - u) + ε := fun u hu => by
    have hid : R.s u * (1 - R.s u) - u * (1 - u) = (R.s u - u) * (1 - R.s u - u) := by ring
    have h1 : |1 - R.s u - u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(R.bounds u).1, (R.bounds u).2, hu.1, hu.2]
    have hmul : |(R.s u - u) * (1 - R.s u - u)| ≤ ε * 1 := by
      rw [abs_mul]; exact mul_le_mul (habs u hu) h1 (abs_nonneg _) (le_of_lt hε0)
    linarith [le_abs_self ((R.s u - u) * (1 - R.s u - u))]
  have hint_u : (∫ u in (0 : ℝ)..1, (u * (1 - u) + ε)) = 1 / 6 + ε := by
    let P (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2 - (1 / 3 : ℝ) * x ^ 3 + ε * x
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt P (u * (1 - u) + ε) u := fun u _ => by
      have d2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * (2 * u ^ 1)) u :=
        (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
      have d3 : HasDerivAt (fun x : ℝ => (1 / 3 : ℝ) * x ^ 3) ((1 / 3 : ℝ) * (3 * u ^ 2)) u :=
        (hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)
      have d1 : HasDerivAt (fun x : ℝ => ε * x) (ε * 1) u :=
        (hasDerivAt_id u).const_mul ε
      exact ((d2.sub d3).add d1).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.mul (continuous_const.sub continuous_id)).add
        continuous_const).intervalIntegrable 0 1)]
    dsimp [P]; ring
  rw [← hint_u]
  exact integral_mono_on zero_le_one
    ((R.cont_s.mul (continuous_const.sub R.cont_s)).intervalIntegrable 0 1)
    (((continuous_id.mul (continuous_const.sub continuous_id)).add continuous_const).intervalIntegrable 0 1)
    hpt

/-! ### 3. 4-Axis Efron–Stein Bernoulli Variance Tensorization on `Fin 4 → Bool` -/

/-- Single-bit Bernoulli weight `p` (`b = true`) or `1 - p` (`b = false`). -/
def bernBit (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

theorem bernBit_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernBit p b := by
  unfold bernBit; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem sum_bernBit (p : ℝ) : (∑ b : Bool, bernBit p b) = 1 := by
  rw [Fintype.sum_bool]; unfold bernBit; simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- Product 4-bit Bernoulli weight on `Fin 4 → Bool`. -/
def bernWeight4 (s : Fin 4 → ℝ) (b : Fin 4 → Bool) : ℝ :=
  ∏ k : Fin 4, bernBit (s k) (b k)

theorem bernWeight4_nonneg {s : Fin 4 → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (b : Fin 4 → Bool) :
    0 ≤ bernWeight4 s b :=
  Finset.prod_nonneg fun k _ => bernBit_nonneg (hs k).1 (hs k).2 (b k)

theorem sum_bernWeight4 (s : Fin 4 → ℝ) :
    (∑ b : Fin 4 → Bool, bernWeight4 s b) = 1 := by
  unfold bernWeight4
  rw [← Fintype.prod_sum]
  simp_rw [sum_bernBit]
  simp

private theorem cond_var_bit_eq (p m₀ m₁ μ : ℝ) :
    (1 - p) * (m₀ - μ) ^ 2 + p * (m₁ - μ) ^ 2 =
      p * (1 - p) * (m₁ - m₀) ^ 2 + ((1 - p) * m₀ + p * m₁ - μ) ^ 2 := by
  ring

private theorem conv_sq_bit_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a₀ a₁ : ℝ) :
    ((1 - p) * a₀ + p * a₁) ^ 2 ≤ (1 - p) * a₀ ^ 2 + p * a₁ ^ 2 := by
  have hdiff : ((1 - p) * a₀ ^ 2 + p * a₁ ^ 2) - ((1 - p) * a₀ + p * a₁) ^ 2 =
      p * (1 - p) * (a₁ - a₀) ^ 2 := by ring
  have hnn : 0 ≤ p * (1 - p) * (a₁ - a₀) ^ 2 :=
    mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)
  linarith

private theorem diff_sq_bool_avg_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ a₀ b₁ b₀ : ℝ) :
    (((1 - p) * a₁ + p * b₁) - ((1 - p) * a₀ + p * b₀)) ^ 2 ≤
      ∑ b : Bool, bernBit p b * ((if b then b₁ else a₁) - (if b then b₀ else a₀)) ^ 2 := by
  rw [Fintype.sum_bool]; dsimp only [bernBit]; simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : ((1 - p) * a₁ + p * b₁) - ((1 - p) * a₀ + p * b₀) =
      (1 - p) * (a₁ - a₀) + p * (b₁ - b₀) := by ring
  rw [h1]
  linarith [conv_sq_bit_le hp0 hp1 (a₁ - a₀) (b₁ - b₀)]

/-- **4-Axis Efron–Stein Variance Inequality on `Fin 4 → Bool`**:
For any product Bernoulli weights `s : Fin 4 → [0, 1]` and `h : (Fin 4 → Bool) → ℝ`,
`Var_{bernWeight4 s}(h) ≤ ∑_{l=0}^3 s_l (1 - s_l) ∑_{b : b_l = false} (∏_{k ≠ l} bernBit (s k) (b k)) (h(b[l := true]) - h(b))²`. -/
theorem bernWeight4_var_le {s : Fin 4 → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (h : (Fin 4 → Bool) → ℝ) :
    let μ := ∑ b : Fin 4 → Bool, bernWeight4 s b * h b
    (∑ b : Fin 4 → Bool, bernWeight4 s b * (h b - μ) ^ 2) ≤
      ∑ l : Fin 4, s l * (1 - s l) *
        ∑ b : Fin 4 → Bool,
          (if b l then 0 else
            (∏ k ∈ Finset.univ.erase l, bernBit (s k) (b k)) *
              (h (Function.update b l true) - h b) ^ 2) := by
  intro μ
  have hp0 := hs 0; have hp1 := hs 1; have hp2 := hs 2; have hp3 := hs 3
  -- Opaque intermediate conditional expectations via `generalize`:
  generalize hH : (fun b₀ b₁ b₂ b₃ : Bool => h (quadEquivBool4 (b₀, b₁, b₂, b₃))) = H
  generalize hg3 : (fun b₀ b₁ b₂ : Bool => (1 - s 3) * H b₀ b₁ b₂ false + s 3 * H b₀ b₁ b₂ true) = g₃
  generalize hg2 : (fun b₀ b₁ : Bool => (1 - s 2) * g₃ b₀ b₁ false + s 2 * g₃ b₀ b₁ true) = g₂
  generalize hg1 : (fun b₀ : Bool => (1 - s 1) * g₂ b₀ false + s 1 * g₂ b₀ true) = g₁
  have hH_ap : ∀ b₀ b₁ b₂ b₃, h (quadEquivBool4 (b₀, b₁, b₂, b₃)) = H b₀ b₁ b₂ b₃ :=
    fun b₀ b₁ b₂ b₃ => congrFun (congrFun (congrFun (congrFun hH b₀) b₁) b₂) b₃
  have hg3_ap : ∀ b₀ b₁ b₂, (1 - s 3) * H b₀ b₁ b₂ false + s 3 * H b₀ b₁ b₂ true = g₃ b₀ b₁ b₂ :=
    fun b₀ b₁ b₂ => congrFun (congrFun (congrFun hg3 b₀) b₁) b₂
  have hg2_ap : ∀ b₀ b₁, (1 - s 2) * g₃ b₀ b₁ false + s 2 * g₃ b₀ b₁ true = g₂ b₀ b₁ :=
    fun b₀ b₁ => congrFun (congrFun hg2 b₀) b₁
  have hg1_ap : ∀ b₀, (1 - s 1) * g₂ b₀ false + s 1 * g₂ b₀ true = g₁ b₀ :=
    fun b₀ => congrFun hg1 b₀
  have hμ_eq : μ = (1 - s 0) * g₁ false + s 0 * g₁ true := by
    dsimp only [μ]
    rw [← Equiv.sum_comp quadEquivBool4 (fun b => bernWeight4 s b * h b)]
    simp only [Fintype.sum_prod_type, hH_ap]
    have e3 : ∀ b₀ b₁ b₂,
        ∑ b₃ : Bool, bernWeight4 s (quadEquivBool4 (b₀, b₁, b₂, b₃)) * H b₀ b₁ b₂ b₃ =
          bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * g₃ b₀ b₁ b₂ := fun b₀ b₁ b₂ => by
      rw [Fintype.sum_bool, ← hg3_ap b₀ b₁ b₂]
      unfold bernWeight4; simp only [Fin.prod_univ_four, quadEquivBool4, Equiv.coe_fn_mk]
      have hbf : bernBit (s 3) false = 1 - s 3 := rfl
      have hbt : bernBit (s 3) true = s 3 := rfl
      rw [hbf, hbt]; ring
    have e2 : ∀ b₀ b₁,
        ∑ b₂ : Bool, bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * g₃ b₀ b₁ b₂ =
          bernBit (s 0) b₀ * bernBit (s 1) b₁ * g₂ b₀ b₁ := fun b₀ b₁ => by
      rw [Fintype.sum_bool, ← hg2_ap b₀ b₁]
      have hbf : bernBit (s 2) false = 1 - s 2 := rfl
      have hbt : bernBit (s 2) true = s 2 := rfl
      rw [hbf, hbt]; ring
    have e1 : ∀ b₀,
        ∑ b₁ : Bool, bernBit (s 0) b₀ * bernBit (s 1) b₁ * g₂ b₀ b₁ =
          bernBit (s 0) b₀ * g₁ b₀ := fun b₀ => by
      rw [Fintype.sum_bool, ← hg1_ap b₀]
      have hbf : bernBit (s 1) false = 1 - s 1 := rfl
      have hbt : bernBit (s 1) true = s 1 := rfl
      rw [hbf, hbt]; ring
    simp_rw [e3, e2, e1]
    rw [Fintype.sum_bool]
    have hbf : bernBit (s 0) false = 1 - s 0 := rfl
    have hbt : bernBit (s 0) true = s 0 := rfl
    rw [hbf, hbt]; ring
  -- Step-by-step variance decomposition without large expansions:
  have hv3 : ∀ b₀ b₁ b₂ : Bool,
      ∑ b₃ : Bool, bernWeight4 s (quadEquivBool4 (b₀, b₁, b₂, b₃)) * (H b₀ b₁ b₂ b₃ - μ) ^ 2 =
        s 3 * (1 - s 3) *
          (bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (H b₀ b₁ b₂ true - H b₀ b₁ b₂ false) ^ 2) +
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (g₃ b₀ b₁ b₂ - μ) ^ 2 := by
    intro b₀ b₁ b₂
    rw [Fintype.sum_bool, ← hg3_ap b₀ b₁ b₂]
    unfold bernWeight4; simp only [Fin.prod_univ_four, quadEquivBool4, Equiv.coe_fn_mk]
    have hc := cond_var_bit_eq (s 3) (H b₀ b₁ b₂ false) (H b₀ b₁ b₂ true) μ
    have hb3f : bernBit (s 3) false = 1 - s 3 := rfl
    have hb3t : bernBit (s 3) true = s 3 := rfl
    rw [hb3f, hb3t]
    calc bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * s 3 * (H b₀ b₁ b₂ true - μ) ^ 2 +
          bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (1 - s 3) * (H b₀ b₁ b₂ false - μ) ^ 2
        = (bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂) *
            ((1 - s 3) * (H b₀ b₁ b₂ false - μ) ^ 2 + s 3 * (H b₀ b₁ b₂ true - μ) ^ 2) := by ring
      _ = (bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂) *
            (s 3 * (1 - s 3) * (H b₀ b₁ b₂ true - H b₀ b₁ b₂ false) ^ 2 +
              ((1 - s 3) * H b₀ b₁ b₂ false + s 3 * H b₀ b₁ b₂ true - μ) ^ 2) := by rw [hc]
      _ = _ := by ring
  have hv2 : ∀ b₀ b₁ : Bool,
      ∑ b₂ : Bool, bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (g₃ b₀ b₁ b₂ - μ) ^ 2 =
        s 2 * (1 - s 2) * (bernBit (s 0) b₀ * bernBit (s 1) b₁ * (g₃ b₀ b₁ true - g₃ b₀ b₁ false) ^ 2) +
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * (g₂ b₀ b₁ - μ) ^ 2 := by
    intro b₀ b₁
    rw [Fintype.sum_bool, ← hg2_ap b₀ b₁]
    have hc := cond_var_bit_eq (s 2) (g₃ b₀ b₁ false) (g₃ b₀ b₁ true) μ
    have hbf : bernBit (s 2) false = 1 - s 2 := rfl
    have hbt : bernBit (s 2) true = s 2 := rfl
    rw [hbf, hbt]
    calc bernBit (s 0) b₀ * bernBit (s 1) b₁ * s 2 * (g₃ b₀ b₁ true - μ) ^ 2 +
          bernBit (s 0) b₀ * bernBit (s 1) b₁ * (1 - s 2) * (g₃ b₀ b₁ false - μ) ^ 2
        = (bernBit (s 0) b₀ * bernBit (s 1) b₁) *
            ((1 - s 2) * (g₃ b₀ b₁ false - μ) ^ 2 + s 2 * (g₃ b₀ b₁ true - μ) ^ 2) := by ring
      _ = (bernBit (s 0) b₀ * bernBit (s 1) b₁) *
            (s 2 * (1 - s 2) * (g₃ b₀ b₁ true - g₃ b₀ b₁ false) ^ 2 +
              ((1 - s 2) * g₃ b₀ b₁ false + s 2 * g₃ b₀ b₁ true - μ) ^ 2) := by rw [hc]
      _ = _ := by ring
  have hv1 : ∀ b₀ : Bool,
      ∑ b₁ : Bool, bernBit (s 0) b₀ * bernBit (s 1) b₁ * (g₂ b₀ b₁ - μ) ^ 2 =
        s 1 * (1 - s 1) * (bernBit (s 0) b₀ * (g₂ b₀ true - g₂ b₀ false) ^ 2) +
        bernBit (s 0) b₀ * (g₁ b₀ - μ) ^ 2 := by
    intro b₀
    rw [Fintype.sum_bool, ← hg1_ap b₀]
    have hc := cond_var_bit_eq (s 1) (g₂ b₀ false) (g₂ b₀ true) μ
    have hbf : bernBit (s 1) false = 1 - s 1 := rfl
    have hbt : bernBit (s 1) true = s 1 := rfl
    rw [hbf, hbt]
    calc bernBit (s 0) b₀ * s 1 * (g₂ b₀ true - μ) ^ 2 +
          bernBit (s 0) b₀ * (1 - s 1) * (g₂ b₀ false - μ) ^ 2
        = bernBit (s 0) b₀ * ((1 - s 1) * (g₂ b₀ false - μ) ^ 2 + s 1 * (g₂ b₀ true - μ) ^ 2) := by ring
      _ = bernBit (s 0) b₀ *
            (s 1 * (1 - s 1) * (g₂ b₀ true - g₂ b₀ false) ^ 2 +
              ((1 - s 1) * g₂ b₀ false + s 1 * g₂ b₀ true - μ) ^ 2) := by rw [hc]
      _ = _ := by ring
  have hv0 : ∑ b₀ : Bool, bernBit (s 0) b₀ * (g₁ b₀ - μ) ^ 2 =
      s 0 * (1 - s 0) * (g₁ true - g₁ false) ^ 2 := by
    rw [Fintype.sum_bool]
    have hc := cond_var_bit_eq (s 0) (g₁ false) (g₁ true) μ
    rw [← hμ_eq, sub_self, zero_pow two_ne_zero, add_zero] at hc
    have hbf : bernBit (s 0) false = 1 - s 0 := rfl
    have hbt : bernBit (s 0) true = s 0 := rfl
    rw [hbf, hbt]; linarith [hc]
  have hvar_eq : (∑ b : Fin 4 → Bool, bernWeight4 s b * (h b - μ) ^ 2) =
      s 3 * (1 - s 3) * (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (H b₀ b₁ b₂ true - H b₀ b₁ b₂ false) ^ 2) +
      s 2 * (1 - s 2) * (∑ b₀ : Bool, ∑ b₁ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * (g₃ b₀ b₁ true - g₃ b₀ b₁ false) ^ 2) +
      s 1 * (1 - s 1) * (∑ b₀ : Bool,
        bernBit (s 0) b₀ * (g₂ b₀ true - g₂ b₀ false) ^ 2) +
      s 0 * (1 - s 0) * (g₁ true - g₁ false) ^ 2 := by
    rw [← Equiv.sum_comp quadEquivBool4 (fun b => bernWeight4 s b * (h b - μ) ^ 2)]
    simp only [Fintype.sum_prod_type, hH_ap]
    simp_rw [hv3, Finset.sum_add_distrib, ← Finset.mul_sum,
      hv2, Finset.sum_add_distrib, ← Finset.mul_sum,
      hv1, Finset.sum_add_distrib, ← Finset.mul_sum, hv0]
    ring
  -- Convexity bounds on opaque `g₃, g₂, g₁` across each flipped coordinate:
  have hg3_flip2 : ∀ b₀ b₁ : Bool,
      (g₃ b₀ b₁ true - g₃ b₀ b₁ false) ^ 2 ≤
        ∑ b₃ : Bool, bernBit (s 3) b₃ * (H b₀ b₁ true b₃ - H b₀ b₁ false b₃) ^ 2 := by
    intro b₀ b₁
    rw [← hg3_ap b₀ b₁ true, ← hg3_ap b₀ b₁ false]
    refine le_trans (diff_sq_bool_avg_le hp3.1 hp3.2 _ _ _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun b₃ _ => ?_; cases b₃ <;> rfl
  have hg3_flip1 : ∀ b₀ b₂ : Bool,
      (g₃ b₀ true b₂ - g₃ b₀ false b₂) ^ 2 ≤
        ∑ b₃ : Bool, bernBit (s 3) b₃ * (H b₀ true b₂ b₃ - H b₀ false b₂ b₃) ^ 2 := by
    intro b₀ b₂
    rw [← hg3_ap b₀ true b₂, ← hg3_ap b₀ false b₂]
    refine le_trans (diff_sq_bool_avg_le hp3.1 hp3.2 _ _ _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun b₃ _ => ?_; cases b₃ <;> rfl
  have hg3_flip0 : ∀ b₁ b₂ : Bool,
      (g₃ true b₁ b₂ - g₃ false b₁ b₂) ^ 2 ≤
        ∑ b₃ : Bool, bernBit (s 3) b₃ * (H true b₁ b₂ b₃ - H false b₁ b₂ b₃) ^ 2 := by
    intro b₁ b₂
    rw [← hg3_ap true b₁ b₂, ← hg3_ap false b₁ b₂]
    refine le_trans (diff_sq_bool_avg_le hp3.1 hp3.2 _ _ _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun b₃ _ => ?_; cases b₃ <;> rfl
  have hg2_flip1 : ∀ b₀ : Bool,
      (g₂ b₀ true - g₂ b₀ false) ^ 2 ≤
        ∑ b₂ : Bool, ∑ b₃ : Bool, bernBit (s 2) b₂ * bernBit (s 3) b₃ *
          (H b₀ true b₂ b₃ - H b₀ false b₂ b₃) ^ 2 := by
    intro b₀
    have h1 : (g₂ b₀ true - g₂ b₀ false) ^ 2 ≤
        ∑ b₂ : Bool, bernBit (s 2) b₂ * (g₃ b₀ true b₂ - g₃ b₀ false b₂) ^ 2 := by
      rw [← hg2_ap b₀ true, ← hg2_ap b₀ false]
      refine le_trans (diff_sq_bool_avg_le hp2.1 hp2.2 _ _ _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun b₂ _ => ?_; cases b₂ <;> rfl
    refine le_trans h1 (Finset.sum_le_sum fun b₂ _ => ?_)
    have hm := mul_le_mul_of_nonneg_left (hg3_flip1 b₀ b₂) (bernBit_nonneg hp2.1 hp2.2 b₂)
    rw [Finset.mul_sum] at hm
    exact le_trans hm (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
  have hg2_flip0 : ∀ b₁ : Bool,
      (g₂ true b₁ - g₂ false b₁) ^ 2 ≤
        ∑ b₂ : Bool, ∑ b₃ : Bool, bernBit (s 2) b₂ * bernBit (s 3) b₃ *
          (H true b₁ b₂ b₃ - H false b₁ b₂ b₃) ^ 2 := by
    intro b₁
    have h1 : (g₂ true b₁ - g₂ false b₁) ^ 2 ≤
        ∑ b₂ : Bool, bernBit (s 2) b₂ * (g₃ true b₁ b₂ - g₃ false b₁ b₂) ^ 2 := by
      rw [← hg2_ap true b₁, ← hg2_ap false b₁]
      refine le_trans (diff_sq_bool_avg_le hp2.1 hp2.2 _ _ _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun b₂ _ => ?_; cases b₂ <;> rfl
    refine le_trans h1 (Finset.sum_le_sum fun b₂ _ => ?_)
    have hm := mul_le_mul_of_nonneg_left (hg3_flip0 b₁ b₂) (bernBit_nonneg hp2.1 hp2.2 b₂)
    rw [Finset.mul_sum] at hm
    exact le_trans hm (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
  have hg1_le :
      (g₁ true - g₁ false) ^ 2 ≤
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          bernBit (s 1) b₁ * bernBit (s 2) b₂ * bernBit (s 3) b₃ *
            (H true b₁ b₂ b₃ - H false b₁ b₂ b₃) ^ 2 := by
    have h1 : (g₁ true - g₁ false) ^ 2 ≤
        ∑ b₁ : Bool, bernBit (s 1) b₁ * (g₂ true b₁ - g₂ false b₁) ^ 2 := by
      rw [← hg1_ap true, ← hg1_ap false]
      refine le_trans (diff_sq_bool_avg_le hp1.1 hp1.2 _ _ _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun b₁ _ => ?_; cases b₁ <;> rfl
    refine le_trans h1 (Finset.sum_le_sum fun b₁ _ => ?_)
    have hm := mul_le_mul_of_nonneg_left (hg2_flip0 b₁) (bernBit_nonneg hp1.1 hp1.2 b₁)
    rw [Finset.mul_sum] at hm
    refine le_trans hm (le_of_eq (Finset.sum_congr rfl fun b₂ _ => ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Match RHS `Fin 4` sum via `quadEquivBool4`:
  have hrhs_eq :
      (∑ l : Fin 4, s l * (1 - s l) *
        ∑ b : Fin 4 → Bool,
          (if b l then 0 else
            (∏ k ∈ Finset.univ.erase l, bernBit (s k) (b k)) *
              (h (Function.update b l true) - h b) ^ 2)) =
      s 3 * (1 - s 3) * (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (H b₀ b₁ b₂ true - H b₀ b₁ b₂ false) ^ 2) +
      s 2 * (1 - s 2) * (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₃ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 3) b₃ * (H b₀ b₁ true b₃ - H b₀ b₁ false b₃) ^ 2) +
      s 1 * (1 - s 1) * (∑ b₀ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        bernBit (s 0) b₀ * bernBit (s 2) b₂ * bernBit (s 3) b₃ * (H b₀ true b₂ b₃ - H b₀ false b₂ b₃) ^ 2) +
      s 0 * (1 - s 0) * (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        bernBit (s 1) b₁ * bernBit (s 2) b₂ * bernBit (s 3) b₃ * (H true b₁ b₂ b₃ - H false b₁ b₂ b₃) ^ 2) := by
    have he : ∀ (a : Fin 4) (S : Finset (Fin 4)), a ∉ S →
        ∀ f : Fin 4 → ℝ, ∏ j ∈ insert a S, f j = f a * ∏ j ∈ S, f j :=
      fun _ _ ha _ => Finset.prod_insert ha
    have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    have hu0 : ∀ b₁ b₂ b₃ : Bool,
        Function.update (quadEquivBool4 (false, b₁, b₂, b₃)) 0 true =
          quadEquivBool4 (true, b₁, b₂, b₃) := fun _ _ _ => by ext k; fin_cases k <;> rfl
    have hu1 : ∀ b₀ b₂ b₃ : Bool,
        Function.update (quadEquivBool4 (b₀, false, b₂, b₃)) 1 true =
          quadEquivBool4 (b₀, true, b₂, b₃) := fun _ _ _ => by ext k; fin_cases k <;> rfl
    have hu2 : ∀ b₀ b₁ b₃ : Bool,
        Function.update (quadEquivBool4 (b₀, b₁, false, b₃)) 2 true =
          quadEquivBool4 (b₀, b₁, true, b₃) := fun _ _ _ => by ext k; fin_cases k <;> rfl
    have hu3 : ∀ b₀ b₁ b₂ : Bool,
        Function.update (quadEquivBool4 (b₀, b₁, b₂, false)) 3 true =
          quadEquivBool4 (b₀, b₁, b₂, true) := fun _ _ _ => by ext k; fin_cases k <;> rfl
    rw [Fin.sum_univ_four]
    have t0 : (∑ b : Fin 4 → Bool,
        if b 0 then 0 else (∏ k ∈ Finset.univ.erase 0, bernBit (s k) (b k)) *
          (h (Function.update b 0 true) - h b) ^ 2) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        bernBit (s 1) b₁ * bernBit (s 2) b₂ * bernBit (s 3) b₃ * (H true b₁ b₂ b₃ - H false b₁ b₂ b₃) ^ 2 := by
      rw [← Equiv.sum_comp quadEquivBool4, Fintype.sum_prod_type, Fintype.sum_bool]
      have hzt : (∑ x : Bool × Bool × Bool,
          if quadEquivBool4 (true, x) 0 then (0 : ℝ)
          else (∏ k ∈ Finset.univ.erase 0, bernBit (s k) (quadEquivBool4 (true, x) k)) *
            (h (Function.update (quadEquivBool4 (true, x)) 0 true) - h (quadEquivBool4 (true, x))) ^ 2) = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [hzt, zero_add, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₃ _ => ?_
      have hb0 : quadEquivBool4 (false, b₁, b₂, b₃) 0 = false := rfl
      rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hu0 b₁ b₂ b₃, hH_ap, hH_ap, e0,
          he 1 {2, 3} (by decide), he 2 {3} (by decide), Finset.prod_singleton]
      dsimp only [quadEquivBool4, Equiv.coe_fn_mk]; ring
    have t1 : (∑ b : Fin 4 → Bool,
        if b 1 then 0 else (∏ k ∈ Finset.univ.erase 1, bernBit (s k) (b k)) *
          (h (Function.update b 1 true) - h b) ^ 2) =
      ∑ b₀ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        bernBit (s 0) b₀ * bernBit (s 2) b₂ * bernBit (s 3) b₃ * (H b₀ true b₂ b₃ - H b₀ false b₂ b₃) ^ 2 := by
      rw [← Equiv.sum_comp quadEquivBool4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hzt : (∑ x : Bool × Bool,
          if quadEquivBool4 (b₀, true, x) 1 then (0 : ℝ)
          else (∏ k ∈ Finset.univ.erase 1, bernBit (s k) (quadEquivBool4 (b₀, true, x) k)) *
            (h (Function.update (quadEquivBool4 (b₀, true, x)) 1 true) - h (quadEquivBool4 (b₀, true, x))) ^ 2) = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [hzt, zero_add, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₃ _ => ?_
      have hb1 : quadEquivBool4 (b₀, false, b₂, b₃) 1 = false := rfl
      rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hu1 b₀ b₂ b₃, hH_ap, hH_ap, e1,
          he 0 {2, 3} (by decide), he 2 {3} (by decide), Finset.prod_singleton]
      dsimp only [quadEquivBool4, Equiv.coe_fn_mk]; ring
    have t2 : (∑ b : Fin 4 → Bool,
        if b 2 then 0 else (∏ k ∈ Finset.univ.erase 2, bernBit (s k) (b k)) *
          (h (Function.update b 2 true) - h b) ^ 2) =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₃ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 3) b₃ * (H b₀ b₁ true b₃ - H b₀ b₁ false b₃) ^ 2 := by
      rw [← Equiv.sum_comp quadEquivBool4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hzt : (∑ b₃ : Bool,
          if quadEquivBool4 (b₀, b₁, true, b₃) 2 then (0 : ℝ)
          else (∏ k ∈ Finset.univ.erase 2, bernBit (s k) (quadEquivBool4 (b₀, b₁, true, b₃) k)) *
            (h (Function.update (quadEquivBool4 (b₀, b₁, true, b₃)) 2 true) - h (quadEquivBool4 (b₀, b₁, true, b₃))) ^ 2) = 0 :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [hzt, zero_add]
      refine Finset.sum_congr rfl fun b₃ _ => ?_
      have hb2 : quadEquivBool4 (b₀, b₁, false, b₃) 2 = false := rfl
      rw [hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hu2 b₀ b₁ b₃, hH_ap, hH_ap, e2,
          he 0 {1, 3} (by decide), he 1 {3} (by decide), Finset.prod_singleton]
      dsimp only [quadEquivBool4, Equiv.coe_fn_mk]; ring
    have t3 : (∑ b : Fin 4 → Bool,
        if b 3 then 0 else (∏ k ∈ Finset.univ.erase 3, bernBit (s k) (b k)) *
          (h (Function.update b 3 true) - h b) ^ 2) =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 2) b₂ * (H b₀ b₁ b₂ true - H b₀ b₁ b₂ false) ^ 2 := by
      rw [← Equiv.sum_comp quadEquivBool4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Fintype.sum_bool]
      have hzt : (if quadEquivBool4 (b₀, b₁, b₂, true) 3 then (0 : ℝ)
          else (∏ k ∈ Finset.univ.erase 3, bernBit (s k) (quadEquivBool4 (b₀, b₁, b₂, true) k)) *
            (h (Function.update (quadEquivBool4 (b₀, b₁, b₂, true)) 3 true) - h (quadEquivBool4 (b₀, b₁, b₂, true))) ^ 2) = 0 := rfl
      rw [hzt, zero_add]
      have hb3 : quadEquivBool4 (b₀, b₁, b₂, false) 3 = false := rfl
      rw [hb3]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hu3 b₀ b₁ b₂, hH_ap, hH_ap, e3,
          he 0 {1, 2} (by decide), he 1 {2} (by decide), Finset.prod_singleton]
      dsimp only [quadEquivBool4, Equiv.coe_fn_mk]; ring
    rw [t0, t1, t2, t3]; ring
  rw [hvar_eq, hrhs_eq]
  have hb2_le :
      (∑ b₀ : Bool, ∑ b₁ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * (g₃ b₀ b₁ true - g₃ b₀ b₁ false) ^ 2) ≤
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₃ : Bool,
        bernBit (s 0) b₀ * bernBit (s 1) b₁ * bernBit (s 3) b₃ * (H b₀ b₁ true b₃ - H b₀ b₁ false b₃) ^ 2 := by
    refine Finset.sum_le_sum fun b₀ _ => Finset.sum_le_sum fun b₁ _ => ?_
    have hm := mul_le_mul_of_nonneg_left (hg3_flip2 b₀ b₁)
      (mul_nonneg (bernBit_nonneg hp0.1 hp0.2 b₀) (bernBit_nonneg hp1.1 hp1.2 b₁))
    rw [Finset.mul_sum] at hm
    exact le_trans hm (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
  have hb1_le :
      (∑ b₀ : Bool, bernBit (s 0) b₀ * (g₂ b₀ true - g₂ b₀ false) ^ 2) ≤
      ∑ b₀ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        bernBit (s 0) b₀ * bernBit (s 2) b₂ * bernBit (s 3) b₃ * (H b₀ true b₂ b₃ - H b₀ false b₂ b₃) ^ 2 := by
    refine Finset.sum_le_sum fun b₀ _ => ?_
    have hm := mul_le_mul_of_nonneg_left (hg2_flip1 b₀) (bernBit_nonneg hp0.1 hp0.2 b₀)
    rw [Finset.mul_sum] at hm
    refine le_trans hm (le_of_eq (Finset.sum_congr rfl fun b₂ _ => ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc2 := mul_le_mul_of_nonneg_left hb2_le (mul_nonneg hp2.1 (sub_nonneg.mpr hp2.2))
  have hc1 := mul_le_mul_of_nonneg_left hb1_le (mul_nonneg hp1.1 (sub_nonneg.mpr hp1.2))
  have hc0 := mul_le_mul_of_nonneg_left hg1_le (mul_nonneg hp0.1 (sub_nonneg.mpr hp0.2))
  exact add_le_add (add_le_add (add_le_add le_rfl hc2) hc1) hc0

/-- Pointwise cubic deficit bound `E[h³] - (E[h])³ ≤ 3 M_inf Var(h)` for `0 ≤ h ≤ M_inf`. -/
theorem bernWeight4_cube_sub_mean_cube_le {s : Fin 4 → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    {h : (Fin 4 → Bool) → ℝ} {M_inf : ℝ} (_hh_nn : ∀ b, 0 ≤ h b) (hh_le : ∀ b, h b ≤ M_inf) :
    let μ := ∑ b : Fin 4 → Bool, bernWeight4 s b * h b
    (∑ b : Fin 4 → Bool, bernWeight4 s b * h b ^ 3) - μ ^ 3 ≤
      3 * M_inf * ∑ b : Fin 4 → Bool, bernWeight4 s b * (h b - μ) ^ 2 := by
  intro μ
  have hμ_le : μ ≤ M_inf := by
    calc (∑ b : Fin 4 → Bool, bernWeight4 s b * h b)
        ≤ ∑ b : Fin 4 → Bool, bernWeight4 s b * M_inf :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hh_le b) (bernWeight4_nonneg hs b)
      _ = (∑ b : Fin 4 → Bool, bernWeight4 s b) * M_inf := (Finset.sum_mul _ _ _).symm
      _ = M_inf := by rw [sum_bernWeight4 s, one_mul]
  have hid : (∑ b : Fin 4 → Bool, bernWeight4 s b * h b ^ 3) - μ ^ 3 =
      ∑ b : Fin 4 → Bool, bernWeight4 s b * ((h b - μ) ^ 2 * (h b + 2 * μ)) := by
    have hexp : ∀ b : Fin 4 → Bool,
        bernWeight4 s b * ((h b - μ) ^ 2 * (h b + 2 * μ)) =
          (bernWeight4 s b * h b ^ 3 - 3 * μ ^ 2 * (bernWeight4 s b * h b)) +
            2 * μ ^ 3 * bernWeight4 s b := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    have hμ_def : (∑ b : Fin 4 → Bool, bernWeight4 s b * h b) = μ := rfl
    rw [hμ_def, sum_bernWeight4 s]
    ring
  rw [hid, Finset.mul_sum Finset.univ (fun b : Fin 4 → Bool => bernWeight4 s b * (h b - μ) ^ 2) (3 * M_inf)]
  refine Finset.sum_le_sum (s := Finset.univ) fun b _ => ?_
  have h1 : h b + 2 * μ ≤ 3 * M_inf := by linarith [hh_le b]
  calc bernWeight4 s b * ((h b - μ) ^ 2 * (h b + 2 * μ))
      ≤ bernWeight4 s b * ((h b - μ) ^ 2 * (3 * M_inf)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
          (bernWeight4_nonneg hs b)
    _ = 3 * M_inf * (bernWeight4 s b * (h b - μ) ^ 2) := by ring

/-! ### 4. 4D Cellwise `S`-Ramp Interpolation and Compact-Support Discrete `L³` Gagliardo–Nirenberg -/

/-- 4D continuum Gaussian `L³` Gagliardo–Nirenberg constant `(6561 * √6) / (65536 * π)`. -/
noncomputable abbrev cGN4D : ℝ :=
  (6561 * Real.sqrt 6) / (65536 * Real.pi)

theorem cGN4D_pos : 0 < cGN4D := by
  unfold cGN4D; positivity

/-- Half-open integer 4-cube `[-N, N)⁴ ⊂ ℤ⁴` indexing the `(2N)⁴` unit cells of `[-N, N]⁴`. -/
def siteHalfOpenCube (N : ℕ) : Finset SiteZ4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Ico (-(N : ℤ)) (N : ℤ)

/-- Closed integer 4-cube `[-K, K]⁴ ⊂ ℤ⁴`. -/
def siteClosedCube (K : ℕ) : Finset SiteZ4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) (K : ℤ)

private def vec4Int (n₀ n₁ n₂ n₃ : ℤ) : SiteZ4
  | 0 => n₀
  | 1 => n₁
  | 2 => n₂
  | 3 => n₃

private def siteEquivQuad : (ℤ × ℤ × ℤ × ℤ) ≃ SiteZ4 where
  toFun p := vec4Int p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv p := by rcases p with ⟨n₀, n₁, n₂, n₃⟩; rfl
  right_inv x := by ext k; fin_cases k <;> rfl

/-- Lattice-shifted continuum point `x + u ∈ ℝ⁴`. -/
def latticeShiftPt4 (x : SiteZ4) (u : Pt4) : Pt4 :=
  fun k => (x k : ℝ) + u k

theorem continuous_latticeShiftPt4 (x : SiteZ4) : Continuous (latticeShiftPt4 x) :=
  continuous_pi fun k => continuous_const.add (continuous_apply k)

/-- 4D iterated integral over the unit hypercube `[0, 1]⁴`. -/
noncomputable def unitCubeInt4 (G : Pt4 → ℝ) : ℝ :=
  ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1,
    G (vec4 u₀ u₁ u₂ u₃)

private theorem continuous_int01_last {G : ℝ × ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ × ℝ => ∫ u₃ in (0 : ℝ)..1, G (p.1, p.2.1, p.2.2, u₃)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ × ℝ) (u₃ : ℝ) => G (p.1, p.2.1, p.2.2, u₃))
    (by
      have heq : Function.uncurry (fun (p : ℝ × ℝ × ℝ) (u₃ : ℝ) => G (p.1, p.2.1, p.2.2, u₃)) =
          fun q : (ℝ × ℝ × ℝ) × ℝ => G (q.1.1, q.1.2.1, q.1.2.2, q.2) := by
        funext q; rfl
      rw [heq]
      exact hG.comp (continuous_fst.fst.prodMk
        (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
          (((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk continuous_snd))))
    0 1

private theorem continuous_int01_last2 {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ => ∫ u₂ in (0 : ℝ)..1, G (p.1, p.2, u₂)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (u₂ : ℝ) => G (p.1, p.2, u₂))
    (by
      have heq : Function.uncurry (fun (p : ℝ × ℝ) (u₂ : ℝ) => G (p.1, p.2, u₂)) =
          fun q : (ℝ × ℝ) × ℝ => G (q.1.1, q.1.2, q.2) := by
        funext q; rfl
      rw [heq]
      exact hG.comp (continuous_fst.fst.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    0 1

private theorem continuous_int01_last1 {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun u₀ : ℝ => ∫ u₁ in (0 : ℝ)..1, G (u₀, u₁)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u₀ u₁ => G (u₀, u₁)) hG 0 1

private theorem unitCubeInt4_const_mul (c : ℝ) (G : Pt4 → ℝ) :
    unitCubeInt4 (fun u => c * G u) = c * unitCubeInt4 G := by
  unfold unitCubeInt4
  simp_rw [intervalIntegral.integral_const_mul]

private theorem unitCubeInt4_add {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    unitCubeInt4 (fun u => F u + G u) = unitCubeInt4 F + unitCubeInt4 G := by
  unfold unitCubeInt4
  have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hF.comp continuous_vec4
  have hG4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => G (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hG.comp continuous_vec4
  have hF3 := continuous_int01_last hF4
  have hG3 := continuous_int01_last hG4
  have hF2 := continuous_int01_last2 hF3
  have hG2 := continuous_int01_last2 hG3
  have hF1 := continuous_int01_last1 hF2
  have hG1 := continuous_int01_last1 hG2
  have hs3 : ∀ u₀ u₁ u₂,
      (∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃) + G (vec4 u₀ u₁ u₂ u₃)) =
        (∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) + (∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) := by
    intro u₀ u₁ u₂
    have cF : Continuous (fun u₃ : ℝ => F (vec4 u₀ u₁ u₂ u₃)) :=
      hF4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have cG : Continuous (fun u₃ : ℝ => G (vec4 u₀ u₁ u₂ u₃)) :=
      hG4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  simp_rw [hs3]
  have hs2 : ∀ u₀ u₁,
      (∫ u₂ in (0 : ℝ)..1, (∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) +
        (∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃))) =
      (∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) +
        (∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) := by
    intro u₀ u₁
    have cF : Continuous (fun u₂ : ℝ => ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) :=
      hF3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have cG : Continuous (fun u₂ : ℝ => ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) :=
      hG3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  simp_rw [hs2]
  have hs1 : ∀ u₀,
      (∫ u₁ in (0 : ℝ)..1, (∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) +
        (∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃))) =
      (∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) +
        (∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) := by
    intro u₀
    have cF : Continuous (fun u₁ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) :=
      hF2.comp (continuous_const.prodMk continuous_id)
    have cG : Continuous (fun u₁ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) :=
      hG2.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
  simp_rw [hs1]
  exact intervalIntegral.integral_add (hF1.intervalIntegrable _ _) (hG1.intervalIntegrable _ _)

private theorem unitCubeInt4_sub {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    unitCubeInt4 (fun u => F u - G u) = unitCubeInt4 F - unitCubeInt4 G := by
  have hrew : (fun u => F u - G u) = fun u => F u + (-1 : ℝ) * G u := by funext u; ring
  have hcG : Continuous (fun u => (-1 : ℝ) * G u) := continuous_const.mul hG
  rw [hrew, unitCubeInt4_add hF hcG, unitCubeInt4_const_mul]
  ring

private theorem unitCubeInt4_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {F : ι → Pt4 → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) :
    unitCubeInt4 (fun u => ∑ i ∈ s, F i u) = ∑ i ∈ s, unitCubeInt4 (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold unitCubeInt4; simp
  | @insert a s ha ih =>
    have ha_cont : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun u => ∑ i ∈ s, F i u) :=
      continuous_finsetSum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [unitCubeInt4_add ha_cont hs_cont, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private theorem unitCubeInt4_mono_on {F G : Pt4 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, ∀ u₃ ∈ Icc (0 : ℝ) 1,
      F (vec4 u₀ u₁ u₂ u₃) ≤ G (vec4 u₀ u₁ u₂ u₃)) :
    unitCubeInt4 F ≤ unitCubeInt4 G := by
  have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hF.comp continuous_vec4
  have hG4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => G (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hG.comp continuous_vec4
  have hF3 := continuous_int01_last hF4
  have hG3 := continuous_int01_last hG4
  have hF2 := continuous_int01_last2 hF3
  have hG2 := continuous_int01_last2 hG3
  have hF1 := continuous_int01_last1 hF2
  have hG1 := continuous_int01_last1 hG2
  unfold unitCubeInt4
  refine integral_mono_on zero_le_one (hF1.intervalIntegrable _ _) (hG1.intervalIntegrable _ _)
    fun u₀ hu₀ => ?_
  have cF1 : Continuous (fun u₁ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) :=
    hF2.comp (continuous_const.prodMk continuous_id)
  have cG1 : Continuous (fun u₁ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) :=
    hG2.comp (continuous_const.prodMk continuous_id)
  refine integral_mono_on zero_le_one (cF1.intervalIntegrable _ _) (cG1.intervalIntegrable _ _)
    fun u₁ hu₁ => ?_
  have cF2 : Continuous (fun u₂ : ℝ => ∫ u₃ in (0 : ℝ)..1, F (vec4 u₀ u₁ u₂ u₃)) :=
    hF3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have cG2 : Continuous (fun u₂ : ℝ => ∫ u₃ in (0 : ℝ)..1, G (vec4 u₀ u₁ u₂ u₃)) :=
    hG3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine integral_mono_on zero_le_one (cF2.intervalIntegrable _ _) (cG2.intervalIntegrable _ _)
    fun u₂ hu₂ => ?_
  have cF3 : Continuous (fun u₃ : ℝ => F (vec4 u₀ u₁ u₂ u₃)) :=
    hF4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have cG3 : Continuous (fun u₃ : ℝ => G (vec4 u₀ u₁ u₂ u₃)) :=
    hG4.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  exact integral_mono_on zero_le_one (cF3.intervalIntegrable _ _) (cG3.intervalIntegrable _ _)
    fun u₃ hu₃ => hle u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ hu₃

private theorem unitCubeInt4_prod4 (f : Fin 4 → ℝ → ℝ) :
    unitCubeInt4 (fun u => ∏ k : Fin 4, f k (u k)) =
      ∏ k : Fin 4, ∫ t in (0 : ℝ)..1, f k t := by
  unfold unitCubeInt4
  simp only [Fin.prod_univ_four, vec4_0, vec4_1, vec4_2, vec4_3]
  have h3 : ∀ u₀ u₁ u₂ : ℝ,
      (∫ u₃ in (0 : ℝ)..1, f 0 u₀ * f 1 u₁ * f 2 u₂ * f 3 u₃) =
        (f 0 u₀ * f 1 u₁ * f 2 u₂) * ∫ t in (0 : ℝ)..1, f 3 t :=
    fun u₀ u₁ u₂ => intervalIntegral.integral_const_mul _ _
  simp_rw [h3, intervalIntegral.integral_mul_const]
  have h2 : ∀ u₀ u₁ : ℝ,
      (∫ u₂ in (0 : ℝ)..1, f 0 u₀ * f 1 u₁ * f 2 u₂) =
        (f 0 u₀ * f 1 u₁) * ∫ t in (0 : ℝ)..1, f 2 t :=
    fun u₀ u₁ => intervalIntegral.integral_const_mul _ _
  simp_rw [h2, intervalIntegral.integral_mul_const]
  have h1 : ∀ u₀ : ℝ,
      (∫ u₁ in (0 : ℝ)..1, f 0 u₀ * f 1 u₁) =
        f 0 u₀ * ∫ t in (0 : ℝ)..1, f 1 t :=
    fun u₀ => intervalIntegral.integral_const_mul _ _
  simp_rw [h1, intervalIntegral.integral_mul_const]

private theorem int_Ico_int_shift {φ : ℝ → ℝ} (hφ : Continuous φ) (a : ℤ) (m : ℕ) :
    (∫ t in (a : ℝ)..((a + (m : ℤ) : ℤ) : ℝ), φ t) =
      ∑ n ∈ Finset.Ico a (a + (m : ℤ)), ∫ u in (0 : ℝ)..1, φ ((n : ℝ) + u) := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : (∫ t in (a : ℝ)..((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ), φ t) =
        (∫ t in (a : ℝ)..((a + (k : ℤ) : ℤ) : ℝ), φ t) +
          (∫ t in ((a + (k : ℤ) : ℤ) : ℝ)..((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ), φ t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)).symm
    have hstep : (∫ u in (0 : ℝ)..1, φ (((a + (k : ℤ) : ℤ) : ℝ) + u)) =
        ∫ t in ((a + (k : ℤ) : ℤ) : ℝ)..((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ), φ t := by
      have hc := intervalIntegral.integral_comp_add_left φ ((a + (k : ℤ) : ℤ) : ℝ)
        (a := (0 : ℝ)) (b := 1)
      have h0 : ((a + (k : ℤ) : ℤ) : ℝ) + 0 = ((a + (k : ℤ) : ℤ) : ℝ) := by ring
      have h1 : ((a + (k : ℤ) : ℤ) : ℝ) + 1 = ((a + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h0, h1] at hc
      exact hc
    have hico : Finset.Ico a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + (k : ℤ) ∉ Finset.Ico a (a + (k : ℤ)) := by simp
    rw [hsplit, ih, ← hstep, hico, Finset.sum_insert hnotmem, add_comm]

private theorem int_symm_nat_eq_sum_Ico {φ : ℝ → ℝ} (hφ : Continuous φ) (N : ℕ) :
    (∫ t in (-(N : ℝ))..(N : ℝ), φ t) =
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∫ u in (0 : ℝ)..1, φ ((n : ℝ) + u) := by
  have h1 := int_Ico_int_shift hφ (-(N : ℤ)) (2 * N)
  have heqZ : -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) := by omega
  rw [heqZ] at h1
  simpa using h1

/-- Exact decomposition of `boxInt4 (N : ℝ) F` into `(2N)⁴` unit-cell integrals over `siteHalfOpenCube N`. -/
theorem boxInt4_nat_eq_sum_unitCubeInt4 (N : ℕ) {F : Pt4 → ℝ} (hF : Continuous F) :
    boxInt4 (N : ℝ) F =
      ∑ x ∈ siteHalfOpenCube N, unitCubeInt4 (fun u => F (latticeShiftPt4 x u)) := by
  let I := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hF.comp continuous_vec4
  have hF3 := continuous_int_last (A := (N : ℝ)) hF4
  have hF2 := continuous_int_last2 (A := (N : ℝ)) hF3
  have hF1 := continuous_int_last1 (A := (N : ℝ)) hF2
  unfold boxInt4
  rw [int_symm_nat_eq_sum_Ico hF1 N]
  have hs1 : ∀ n₀ : ℤ,
      (∫ u₀ in (0 : ℝ)..1, ∫ x₁ in (-(N : ℝ))..(N : ℝ), ∫ x₂ in (-(N : ℝ))..(N : ℝ),
        ∫ x₃ in (-(N : ℝ))..(N : ℝ), F (vec4 ((n₀ : ℝ) + u₀) x₁ x₂ x₃)) =
      ∑ n₁ ∈ I, ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, ∫ x₂ in (-(N : ℝ))..(N : ℝ),
        ∫ x₃ in (-(N : ℝ))..(N : ℝ), F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) x₂ x₃) := by
    intro n₀
    have hinner : ∀ u₀ : ℝ,
        (∫ x₁ in (-(N : ℝ))..(N : ℝ), ∫ x₂ in (-(N : ℝ))..(N : ℝ),
          ∫ x₃ in (-(N : ℝ))..(N : ℝ), F (vec4 ((n₀ : ℝ) + u₀) x₁ x₂ x₃)) =
        ∑ n₁ ∈ I, ∫ u₁ in (0 : ℝ)..1, ∫ x₂ in (-(N : ℝ))..(N : ℝ),
          ∫ x₃ in (-(N : ℝ))..(N : ℝ), F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) x₂ x₃) :=
      fun u₀ => int_symm_nat_eq_sum_Ico (hF2.comp (continuous_const.prodMk continuous_id)) N
    simp_rw [hinner]
    refine intervalIntegral.integral_finsetSum fun n₁ _ => ?_
    have hc : Continuous (fun p : ℝ × ℝ => ∫ x₂ in (-(N : ℝ))..(N : ℝ),
        ∫ x₃ in (-(N : ℝ))..(N : ℝ), F (vec4 ((n₀ : ℝ) + p.1) ((n₁ : ℝ) + p.2) x₂ x₃)) :=
      hF2.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
    exact (continuous_int01_last1 hc).intervalIntegrable 0 1
  have hs2 : ∀ n₀ n₁ : ℤ,
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, ∫ x₂ in (-(N : ℝ))..(N : ℝ),
        ∫ x₃ in (-(N : ℝ))..(N : ℝ), F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) x₂ x₃)) =
      ∑ n₂ ∈ I, ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1,
        ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) x₃) := by
    intro n₀ n₁
    have hinner : ∀ u₀ u₁ : ℝ,
        (∫ x₂ in (-(N : ℝ))..(N : ℝ), ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) x₂ x₃)) =
        ∑ n₂ ∈ I, ∫ u₂ in (0 : ℝ)..1, ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) x₃) :=
      fun u₀ u₁ => int_symm_nat_eq_sum_Ico
        (hF3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) N
    simp_rw [hinner]
    have hc2 : ∀ n₂ : ℤ, Continuous (fun p : ℝ × ℝ => ∫ u₂ in (0 : ℝ)..1,
        ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + p.1) ((n₁ : ℝ) + p.2) ((n₂ : ℝ) + u₂) x₃)) := fun n₂ => by
      have hm' : Continuous (fun r : ℝ × ℝ × ℝ =>
          ((n₀ : ℝ) + r.1, (n₁ : ℝ) + r.2.1, (n₂ : ℝ) + r.2.2)) :=
        (continuous_const.add continuous_fst).prodMk
          ((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk
            (continuous_const.add (continuous_snd.comp continuous_snd)))
      exact continuous_int01_last2 (hF3.comp hm')
    have hstep1 : ∀ u₀ : ℝ,
        (∫ u₁ in (0 : ℝ)..1, ∑ n₂ ∈ I, ∫ u₂ in (0 : ℝ)..1, ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) x₃)) =
        ∑ n₂ ∈ I, ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) x₃) := fun u₀ =>
      intervalIntegral.integral_finsetSum fun n₂ _ =>
        ((hc2 n₂).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    simp_rw [hstep1]
    exact intervalIntegral.integral_finsetSum fun n₂ _ =>
      (continuous_int01_last1 (hc2 n₂)).intervalIntegrable 0 1
  have hs3 : ∀ n₀ n₁ n₂ : ℤ,
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1,
        ∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) x₃)) =
      ∑ n₃ ∈ I, unitCubeInt4 (fun u => F (latticeShiftPt4 (vec4Int n₀ n₁ n₂ n₃) u)) := by
    intro n₀ n₁ n₂
    have hinner : ∀ u₀ u₁ u₂ : ℝ,
        (∫ x₃ in (-(N : ℝ))..(N : ℝ),
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) x₃)) =
        ∑ n₃ ∈ I, ∫ u₃ in (0 : ℝ)..1,
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃)) :=
      fun u₀ u₁ u₂ => int_symm_nat_eq_sum_Ico
        (hF4.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk continuous_id)))) N
    simp_rw [hinner]
    have hc3 : ∀ n₃ : ℤ, Continuous (fun p : ℝ × ℝ × ℝ => ∫ u₃ in (0 : ℝ)..1,
        F (vec4 ((n₀ : ℝ) + p.1) ((n₁ : ℝ) + p.2.1) ((n₂ : ℝ) + p.2.2) ((n₃ : ℝ) + u₃))) :=
      fun n₃ => by
        have hm' : Continuous (fun r : ℝ × ℝ × ℝ × ℝ =>
            ((n₀ : ℝ) + r.1, (n₁ : ℝ) + r.2.1, (n₂ : ℝ) + r.2.2.1, (n₃ : ℝ) + r.2.2.2)) :=
          (continuous_const.add continuous_fst).prodMk
            ((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk
              ((continuous_const.add (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
                (continuous_const.add (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
        exact continuous_int01_last (hF4.comp hm')
    have hc2 : ∀ n₃ : ℤ, Continuous (fun p : ℝ × ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1,
        F (vec4 ((n₀ : ℝ) + p.1) ((n₁ : ℝ) + p.2) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃))) :=
      fun n₃ => continuous_int01_last2 (hc3 n₃)
    have hstep2 : ∀ u₀ u₁ : ℝ,
        (∫ u₂ in (0 : ℝ)..1, ∑ n₃ ∈ I, ∫ u₃ in (0 : ℝ)..1,
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃))) =
        ∑ n₃ ∈ I, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1,
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃)) :=
      fun u₀ u₁ => intervalIntegral.integral_finsetSum fun n₃ _ =>
        ((hc3 n₃).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    simp_rw [hstep2]
    have hstep1 : ∀ u₀ : ℝ,
        (∫ u₁ in (0 : ℝ)..1, ∑ n₃ ∈ I, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1,
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃))) =
        ∑ n₃ ∈ I, ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1,
          F (vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃)) :=
      fun u₀ => intervalIntegral.integral_finsetSum fun n₃ _ =>
        ((hc2 n₃).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    simp_rw [hstep1]
    rw [intervalIntegral.integral_finsetSum fun n₃ _ =>
      (continuous_int01_last1 (hc2 n₃)).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun n₃ _ => ?_
    unfold unitCubeInt4
    congr 1; funext u₀; congr 1; funext u₁; congr 1; funext u₂; congr 1; funext u₃
    have hlat : vec4 ((n₀ : ℝ) + u₀) ((n₁ : ℝ) + u₁) ((n₂ : ℝ) + u₂) ((n₃ : ℝ) + u₃) =
        latticeShiftPt4 (vec4Int n₀ n₁ n₂ n₃) (vec4 u₀ u₁ u₂ u₃) := by
      ext k; fin_cases k <;> rfl
    rw [hlat]
  simp_rw [hs1, hs2, hs3]
  have hcube : siteHalfOpenCube N =
      (I ×ˢ (I ×ˢ (I ×ˢ I))).map siteEquivQuad.toEmbedding := by
    ext x
    simp only [siteHalfOpenCube, I, Fintype.mem_piFinset, Finset.mem_map_equiv,
      Finset.mem_product, siteEquivQuad, Equiv.coe_fn_symm_mk]
    constructor
    · intro hx; exact ⟨hx 0, hx 1, hx 2, hx 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ k; fin_cases k <;> assumption
  rw [hcube, Finset.sum_map]
  simp only [Finset.sum_product, Equiv.toEmbedding_apply, siteEquivQuad, Equiv.coe_fn_mk]
  rfl

/-- Corner shift equivalence `x ↦ x + b` (`b : Fin 4 → Bool`) on `SiteZ4`. -/
def cornerSiteEquiv (b : Fin 4 → Bool) : SiteZ4 ≃ SiteZ4 where
  toFun x k := x k + if b k then 1 else 0
  invFun y k := y k - if b k then 1 else 0
  left_inv x := by ext k; dsimp; omega
  right_inv y := by ext k; dsimp; omega

private theorem cornerSiteEquiv_update_true {b : Fin 4 → Bool} {l : Fin 4} (hb : b l = false)
    (x : SiteZ4) :
    cornerSiteEquiv (Function.update b l true) x = shiftSiteZ4 (cornerSiteEquiv b x) l := by
  ext k
  by_cases h : k = l
  · subst h
    simp [cornerSiteEquiv, shiftSiteZ4, hb]
  · simp [cornerSiteEquiv, shiftSiteZ4, Function.update_of_ne h]

private def flipBitEquiv (l : Fin 4) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun b := Function.update b l (!b l)
  invFun b := Function.update b l (!b l)
  left_inv b := by
    ext k; by_cases h : k = l
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv b := by
    ext k; by_cases h : k = l
    · subst h; simp
    · simp [Function.update_of_ne h]

private theorem sum_bool4_pair_axis (l : Fin 4) (F : (Fin 4 → Bool) → ℝ) :
    (∑ b : Fin 4 → Bool, F b) =
      ∑ b : Fin 4 → Bool, (if b l then 0 else F b + F (Function.update b l true)) := by
  have hsplit : (∑ b : Fin 4 → Bool, F b) =
      ∑ b : Fin 4 → Bool, ((if b l then 0 else F b) + (if b l then F b else 0)) :=
    Finset.sum_congr rfl fun b _ => by cases b l <;> simp
  rw [hsplit, Finset.sum_add_distrib]
  have hflip : (∑ b : Fin 4 → Bool, if b l then F b else 0) =
      ∑ b : Fin 4 → Bool, if b l then 0 else F (Function.update b l true) := by
    rw [← Equiv.sum_comp (flipBitEquiv l) (fun b => if b l then F b else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbl : (flipBitEquiv l b) l = !b l := by simp [flipBitEquiv]
    rw [hbl]
    cases hb : b l
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      congr 1; ext k; by_cases hk : k = l
      · subst hk; simp [flipBitEquiv, hb]
      · simp [flipBitEquiv, Function.update_of_ne hk]
    · simp
  rw [hflip, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases b l <;> simp

/-- 3-axis transverse Bernoulli weight on `{b : b_l = false}`. -/
def bernEraseWeight4 (s : Fin 4 → ℝ) (l : Fin 4) (b : Fin 4 → Bool) : ℝ :=
  if b l then 0 else ∏ k ∈ Finset.univ.erase l, bernBit (s k) (b k)

private theorem bernEraseWeight4_nonneg {s : Fin 4 → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (l : Fin 4) (b : Fin 4 → Bool) : 0 ≤ bernEraseWeight4 s l b := by
  unfold bernEraseWeight4
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun k _ => bernBit_nonneg (hs k).1 (hs k).2 (b k)

private theorem sum_bernEraseWeight4 (s : Fin 4 → ℝ) (l : Fin 4) :
    (∑ b : Fin 4 → Bool, bernEraseWeight4 s l b) = 1 := by
  have hpair := sum_bool4_pair_axis l (bernWeight4 s)
  rw [← sum_bernWeight4 s, hpair]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hbl : b l = true
  · simp [bernEraseWeight4, hbl]
  · have hbf : b l = false := Bool.eq_false_iff.mpr hbl
    unfold bernEraseWeight4 bernWeight4
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => bernBit (s k) (b k)) (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ
          (fun k => bernBit (s k) (Function.update b l true k)) (Finset.mem_univ l)]
    have hp : (∏ k ∈ Finset.univ.erase l, bernBit (s k) (Function.update b l true k)) =
        ∏ k ∈ Finset.univ.erase l, bernBit (s k) (b k) :=
      Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hp, hbf, Function.update_self]
    dsimp only [bernBit]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

private theorem convex_sq_sum_le {α : Type*} [Fintype α] {w : α → ℝ}
    (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : (∑ a : α, w a) = 1) (d : α → ℝ) :
    (∑ a : α, w a * d a) ^ 2 ≤ ∑ a : α, w a * d a ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * d a)
  have h1 : (∑ a : α, Real.sqrt (w a) * (Real.sqrt (w a) * d a)) = ∑ a : α, w a * d a :=
    Finset.sum_congr rfl fun a _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn a)]
  have h2 : (∑ a : α, Real.sqrt (w a) ^ 2) = 1 := by
    rw [← hw_sum]; exact Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hw_nn a)
  have h3 : (∑ a : α, (Real.sqrt (w a) * d a) ^ 2) = ∑ a : α, w a * d a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hw_nn a)]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

/-- 4D tensor-product `C¹` basis bump centered at `y ∈ ℤ⁴`. -/
noncomputable def bump4D (R : SymRamp1D) (y : SiteZ4) (z : Pt4) : ℝ :=
  ∏ k : Fin 4, R.bump (z k - (y k : ℝ))

/-- Axis-`l` partial derivative of `bump4D R y`. -/
noncomputable def bump4DDeriv (R : SymRamp1D) (y : SiteZ4) (l : Fin 4) (z : Pt4) : ℝ :=
  R.dbump (z l - (y l : ℝ)) * ∏ k ∈ Finset.univ.erase l, R.bump (z k - (y k : ℝ))

/-- 4D cellwise `S`-ramp interpolant of `g` supported in `S`. -/
noncomputable def interp4D (R : SymRamp1D) (S : Finset SiteZ4) (g : SiteZ4 → ℝ) (z : Pt4) : ℝ :=
  ∑ y ∈ S, g y * bump4D R y z

/-- Axis-`l` partial derivative of `interp4D R S g`. -/
noncomputable def interp4DDeriv (R : SymRamp1D) (S : Finset SiteZ4) (g : SiteZ4 → ℝ)
    (l : Fin 4) (z : Pt4) : ℝ :=
  ∑ y ∈ S, g y * bump4DDeriv R y l z

private theorem continuous_interp4D (R : SymRamp1D) (S : Finset SiteZ4) (g : SiteZ4 → ℝ) :
    Continuous (interp4D R S g) :=
  continuous_finsetSum S fun _y _ =>
    continuous_const.mul (continuous_finsetProd Finset.univ fun k _ =>
      R.cont_bump.comp ((continuous_apply k).sub continuous_const))

private theorem continuous_interp4DDeriv (R : SymRamp1D) (S : Finset SiteZ4) (g : SiteZ4 → ℝ)
    (l : Fin 4) : Continuous (interp4DDeriv R S g l) :=
  continuous_finsetSum S fun _y _ =>
    continuous_const.mul
      ((R.cont_dbump.comp ((continuous_apply l).sub continuous_const)).mul
        (continuous_finsetProd (Finset.univ.erase l) fun k _ =>
          R.cont_bump.comp ((continuous_apply k).sub continuous_const)))

private theorem interp4D_nonneg (R : SymRamp1D) (S : Finset SiteZ4) {g : SiteZ4 → ℝ}
    (hg : ∀ y, 0 ≤ g y) (z : Pt4) : 0 ≤ interp4D R S g z :=
  Finset.sum_nonneg fun y _ =>
    mul_nonneg (hg y) (Finset.prod_nonneg fun _k _ => R.bump_nonneg _)

private theorem hasDerivAt_interp4D_axis (R : SymRamp1D) (S : Finset SiteZ4) (g : SiteZ4 → ℝ)
    (l : Fin 4) (y₀ y₁ y₂ t : ℝ) :
    HasDerivAt (fun s : ℝ => interp4D R S g (insCoord4 l s y₀ y₁ y₂))
      (interp4DDeriv R S g l (insCoord4 l t y₀ y₁ y₂)) t := by
  unfold interp4D interp4DDeriv
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | @insert y S hy ih =>
    simp_rw [Finset.sum_insert hy]
    refine HasDerivAt.add ?_ ih
    have hindep : ∀ s : ℝ,
        (∏ k ∈ Finset.univ.erase l, R.bump (insCoord4 l s y₀ y₁ y₂ k - (y k : ℝ))) =
          ∏ k ∈ Finset.univ.erase l, R.bump (insCoord4 l t y₀ y₁ y₂ k - (y k : ℝ)) := fun s => by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ l := (Finset.mem_erase.mp hk).1
      fin_cases l <;> fin_cases k <;> first | contradiction | rfl
    have hrew : (fun s : ℝ => g y * bump4D R y (insCoord4 l s y₀ y₁ y₂)) =
        fun s : ℝ => (g y * ∏ k ∈ Finset.univ.erase l, R.bump (insCoord4 l t y₀ y₁ y₂ k - (y k : ℝ))) *
          R.bump (s - (y l : ℝ)) := by
      funext s
      unfold bump4D
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), insCoord4_self, hindep s]
      ring
    rw [hrew]
    have haff : HasDerivAt (fun s : ℝ => s - (y l : ℝ)) 1 t :=
      (hasDerivAt_id' t).sub_const (y l : ℝ)
    refine (((R.hasDerivAt_bump (t - (y l : ℝ))).comp t haff).const_mul _).congr_deriv ?_
    unfold bump4DDeriv
    rw [insCoord4_self]
    ring

private theorem interp4D_bdry_zero (R : SymRamp1D) (K : ℕ) (g : SiteZ4 → ℝ)
    (l : Fin 4) (y₀ y₁ y₂ : ℝ) :
    interp4D R (siteClosedCube K) g (insCoord4 l (-((K + 2 : ℕ) : ℝ)) y₀ y₁ y₂) = 0 ∧
      interp4D R (siteClosedCube K) g (insCoord4 l ((K + 2 : ℕ) : ℝ) y₀ y₁ y₂) = 0 := by
  constructor
  · unfold interp4D
    refine Finset.sum_eq_zero fun y hy => ?_
    simp only [siteClosedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hy
    have hyl : -(K : ℝ) ≤ (y l : ℝ) := by exact_mod_cast (hy l).1
    unfold bump4D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), insCoord4_self,
        R.bump_eq_zero_of_le_neg_one (by push_cast; linarith), zero_mul, mul_zero]
  · unfold interp4D
    refine Finset.sum_eq_zero fun y hy => ?_
    simp only [siteClosedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hy
    have hyl : (y l : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hy l).2
    unfold bump4D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), insCoord4_self,
        R.bump_eq_zero_of_one_le (by push_cast; linarith), zero_mul, mul_zero]

private theorem cornerSiteEquiv_inj (x : SiteZ4) :
    Function.Injective (fun b : Fin 4 → Bool => cornerSiteEquiv b x) := by
  intro b₁ b₂ h
  ext k
  have hk0 := congrFun h k
  dsimp only [cornerSiteEquiv, Equiv.coe_fn_mk] at hk0
  cases hb1 : b₁ k <;> cases hb2 : b₂ k
  · rfl
  · rw [hb1, hb2] at hk0; simp only [↓reduceIte, Bool.false_eq_true] at hk0; omega
  · rw [hb1, hb2] at hk0; simp only [↓reduceIte, Bool.false_eq_true] at hk0; omega
  · rfl

private theorem sum_finset_eq_sum_corners (S : Finset SiteZ4) {g : SiteZ4 → ℝ}
    (hsupp : ∀ y ∉ S, g y = 0) (x : SiteZ4) {Φ : SiteZ4 → ℝ}
    (hΦ : ∀ y : SiteZ4, (∃ k : Fin 4, y k ≠ x k ∧ y k ≠ x k + 1) → Φ y = 0) :
    (∑ y ∈ S, g y * Φ y) =
      ∑ b : Fin 4 → Bool, g (cornerSiteEquiv b x) * Φ (cornerSiteEquiv b x) := by
  let emb : (Fin 4 → Bool) ↪ SiteZ4 := ⟨fun b => cornerSiteEquiv b x, cornerSiteEquiv_inj x⟩
  let C : Finset SiteZ4 := Finset.univ.map emb
  have houtC : ∀ y ∉ C, Φ y = 0 := by
    intro y hy
    refine hΦ y ?_
    by_contra h_no
    refine hy (Finset.mem_map.mpr ⟨fun k => decide (y k = x k + 1), Finset.mem_univ _, ?_⟩)
    ext k
    change x k + (if decide (y k = x k + 1) then (1 : ℤ) else 0) = y k
    by_cases hk0 : y k = x k
    · rw [hk0]; simp
    · by_cases hk1 : y k = x k + 1
      · rw [hk1]; simp
      · exact False.elim (h_no ⟨k, hk0, hk1⟩)
  have h1 : (∑ y ∈ S, g y * Φ y) = ∑ y ∈ S ∪ C, g y * Φ y := by
    refine Finset.sum_subset Finset.subset_union_left fun y _ hyS => ?_
    rw [hsupp y hyS, zero_mul]
  have h2 : (∑ y ∈ C, g y * Φ y) = ∑ y ∈ S ∪ C, g y * Φ y := by
    refine Finset.sum_subset Finset.subset_union_right fun y _ hyC => ?_
    rw [houtC y hyC, mul_zero]
  rw [h1, ← h2, Finset.sum_map]
  rfl

private theorem bump_corner_eq_bernBit (R : SymRamp1D) {u_k : ℝ} (hu : u_k ∈ Icc (0 : ℝ) 1)
    (x_k : ℤ) (b_k : Bool) :
    R.bump (((x_k : ℝ) + u_k) - (((x_k + if b_k then 1 else 0 : ℤ) : ℝ))) =
      bernBit (R.s u_k) b_k := by
  cases b_k
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bernBit]
    have harg : (x_k : ℝ) + u_k - (x_k : ℝ) = u_k := by ring
    rw [harg, R.bump_eq_one_sub_on hu.1]
  · simp only [↓reduceIte, Int.cast_add, Int.cast_one, bernBit]
    have harg : (x_k : ℝ) + u_k - ((x_k : ℝ) + 1) = u_k - 1 := by ring
    rw [harg, R.bump_sub_one_eq_on hu.2]

private theorem interp4D_latticeShift_eq (R : SymRamp1D) (S : Finset SiteZ4) {g : SiteZ4 → ℝ}
    (hsupp : ∀ y ∉ S, g y = 0) (x : SiteZ4) {u : Pt4} (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    interp4D R S g (latticeShiftPt4 x u) =
      ∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) := by
  unfold interp4D
  rw [sum_finset_eq_sum_corners S hsupp x (fun y ⟨k, _hk0, _hk1⟩ => by
    unfold bump4D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hbk : R.bump (latticeShiftPt4 x u k - (y k : ℝ)) = 0 := by
      dsimp only [latticeShiftPt4]
      by_cases hlt : y k < x k
      · have hle : (y k : ℝ) ≤ (x k : ℝ) - 1 := by
          have : y k ≤ x k - 1 := by omega
          exact_mod_cast this
        exact R.bump_eq_zero_of_one_le (by linarith [(hu k).1])
      · have hge : (x k : ℝ) + 2 ≤ (y k : ℝ) := by
          have : x k + 2 ≤ y k := by omega
          exact_mod_cast this
        exact R.bump_eq_zero_of_le_neg_one (by linarith [(hu k).2])
    rw [hbk, zero_mul])]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  congr 1
  unfold bump4D bernWeight4
  exact Finset.prod_congr rfl fun k _ => bump_corner_eq_bernBit R (hu k) (x k) (b k)

private theorem interp4DDeriv_latticeShift_eq (R : SymRamp1D) (S : Finset SiteZ4) {g : SiteZ4 → ℝ}
    (hsupp : ∀ y ∉ S, g y = 0) (l : Fin 4) (x : SiteZ4) {u : Pt4}
    (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    interp4DDeriv R S g l (latticeShiftPt4 x u) =
      R.ds (u l) * ∑ b : Fin 4 → Bool,
        bernEraseWeight4 (fun k => R.s (u k)) l b *
          (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) := by
  unfold interp4DDeriv
  rw [sum_finset_eq_sum_corners S hsupp x (fun y ⟨k, _hk0, _hk1⟩ => by
    unfold bump4DDeriv
    by_cases hkl : k = l
    · subst hkl
      have hdk : R.dbump (latticeShiftPt4 x u k - (y k : ℝ)) = 0 := by
        dsimp only [latticeShiftPt4]
        by_cases hlt : y k < x k
        · have hle : (y k : ℝ) ≤ (x k : ℝ) - 1 := by
            have : y k ≤ x k - 1 := by omega
            exact_mod_cast this
          exact R.dbump_eq_zero_of_one_le (by linarith [(hu k).1])
        · have hge : (x k : ℝ) + 2 ≤ (y k : ℝ) := by
            have : x k + 2 ≤ y k := by omega
            exact_mod_cast this
          exact R.dbump_eq_zero_of_le_neg_one (by linarith [(hu k).2])
      rw [hdk, zero_mul]
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) _
        (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩)]
      have hbk : R.bump (latticeShiftPt4 x u k - (y k : ℝ)) = 0 := by
        dsimp only [latticeShiftPt4]
        by_cases hlt : y k < x k
        · have hle : (y k : ℝ) ≤ (x k : ℝ) - 1 := by
            have : y k ≤ x k - 1 := by omega
            exact_mod_cast this
          exact R.bump_eq_zero_of_one_le (by linarith [(hu k).1])
        · have hge : (x k : ℝ) + 2 ≤ (y k : ℝ) := by
            have : x k + 2 ≤ y k := by omega
            exact_mod_cast this
          exact R.bump_eq_zero_of_le_neg_one (by linarith [(hu k).2])
      rw [hbk, zero_mul, mul_zero])]
  rw [sum_bool4_pair_axis l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hbl : b l = true
  · simp [bernEraseWeight4, hbl]
  · have hbf : b l = false := Bool.eq_false_iff.mpr hbl
    simp only [bernEraseWeight4, hbf, Bool.false_eq_true, ↓reduceIte]
    have hprod_eq : ∀ b' : Fin 4 → Bool, (∀ k ≠ l, b' k = b k) →
        (∏ k ∈ Finset.univ.erase l,
          R.bump (latticeShiftPt4 x u k - ((cornerSiteEquiv b' x k : ℤ) : ℝ))) =
        ∏ k ∈ Finset.univ.erase l, bernBit (R.s (u k)) (b k) := by
      intro b' hb'
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ l := (Finset.mem_erase.mp hk).1
      have h1 := bump_corner_eq_bernBit R (hu k) (x k) (b' k)
      rw [hb' k hne] at h1
      dsimp only [latticeShiftPt4, cornerSiteEquiv, Equiv.coe_fn_mk]
      rw [hb' k hne]
      exact h1
    have hp0 := hprod_eq b (fun _ _ => rfl)
    have hp1 := hprod_eq (Function.update b l true) (fun k hk => Function.update_of_ne hk _ _)
    have hd0 : R.dbump (latticeShiftPt4 x u l - ((cornerSiteEquiv b x l : ℤ) : ℝ)) = -R.ds (u l) := by
      dsimp only [latticeShiftPt4, cornerSiteEquiv, Equiv.coe_fn_mk]
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [show (x l : ℝ) + u l - (x l : ℝ) = u l by ring, R.dbump_eq_neg_ds_on (hu l).1]
    have hd1 : R.dbump (latticeShiftPt4 x u l -
        ((cornerSiteEquiv (Function.update b l true) x l : ℤ) : ℝ)) = R.ds (u l) := by
      dsimp only [latticeShiftPt4, cornerSiteEquiv, Equiv.coe_fn_mk]
      simp only [Function.update_self, ↓reduceIte, Int.cast_add, Int.cast_one]
      rw [show (x l : ℝ) + u l - ((x l : ℝ) + 1) = u l - 1 by ring,
          R.dbump_sub_one_eq_ds_on (hu l).2]
    unfold bump4DDeriv
    rw [hd0, hd1, hp0, hp1, cornerSiteEquiv_update_true hbf x]
    ring

private theorem int_bernBit_ramp (R : SymRamp1D) (b : Bool) :
    (∫ t in (0 : ℝ)..1, bernBit (R.s t) b) = 1 / 2 := by
  cases b
  · dsimp only [bernBit]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact R.int_one_sub_s_eq_half
  · dsimp only [bernBit]; simp only [↓reduceIte]
    exact R.int_s_eq_half

private theorem unitCubeInt4_bernWeight4 (R : SymRamp1D) (b : Fin 4 → Bool) :
    unitCubeInt4 (fun u => bernWeight4 (fun k => R.s (u k)) b) = 1 / 16 := by
  unfold bernWeight4
  rw [unitCubeInt4_prod4 (fun k t => bernBit (R.s t) (b k))]
  simp_rw [int_bernBit_ramp R]
  norm_num

private theorem unitCubeInt4_axis_mul_bernEraseWeight4 (R : SymRamp1D) (φ : ℝ → ℝ)
    (l : Fin 4) {b : Fin 4 → Bool} (hbf : b l = false) :
    unitCubeInt4 (fun u => φ (u l) * bernEraseWeight4 (fun k => R.s (u k)) l b) =
      (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..1, φ t := by
  have hrew : (fun u : Pt4 => φ (u l) * bernEraseWeight4 (fun k => R.s (u k)) l b) =
      fun u : Pt4 => ∏ k : Fin 4, (if k = l then φ (u k) else bernBit (R.s (u k)) (b k)) := by
    funext u
    unfold bernEraseWeight4
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin 4 => if k = l then φ (u k) else bernBit (R.s (u k)) (b k))
      (Finset.mem_univ l)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ l := (Finset.mem_erase.mp hk).1
    simp [hne]
  rw [hrew, unitCubeInt4_prod4 (fun k t => if k = l then φ t else bernBit (R.s t) (b k)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  have hl : (∫ t in (0 : ℝ)..1, (if l = l then φ t else bernBit (R.s t) (b l))) =
      ∫ t in (0 : ℝ)..1, φ t := by simp
  have her : (∏ k ∈ Finset.univ.erase l,
      ∫ t in (0 : ℝ)..1, (if k = l then φ t else bernBit (R.s t) (b k))) = 1 / 8 := by
    have hcongr : (∏ k ∈ Finset.univ.erase l,
        ∫ t in (0 : ℝ)..1, (if k = l then φ t else bernBit (R.s t) (b k))) =
        ∏ _k ∈ Finset.univ.erase l, (1 / 2 : ℝ) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ l := (Finset.mem_erase.mp hk).1
      simp only [hne, ↓reduceIte]
      exact int_bernBit_ramp R (b k)
    rw [hcongr, Finset.prod_const]
    have hcard : (Finset.univ.erase l).card = 3 := by fin_cases l <;> decide
    rw [hcard]; norm_num
  rw [hl, her]; ring

/-- **Compact-Support Discrete `L³` Gagliardo–Nirenberg Inequality on `ℤ⁴` for Any `SymRamp1D`**:
For every `g : SiteZ4 → ℝ` vanishing outside `siteClosedCube K` with `0 ≤ g ≤ M_inf`,
`∑_{y ∈ siteClosedCube K} g(y)³ ≤ (cGN4D * (∫_0^1 R.ds²) * √(∑'_y g(y)²) + 3 * (∫_0^1 R.s(1 - R.s)) * M_inf) * ∑'_y ∑_i (g(y + e_i) - g(y))²`. -/
theorem finSupp_gagliardo_nirenberg_L3_Z4_symRamp (R : SymRamp1D) (K : ℕ)
    {g : SiteZ4 → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    {M_inf : ℝ} (hg_le : ∀ y, g y ≤ M_inf)
    (hsupp : ∀ y ∉ siteClosedCube K, g y = 0) :
    (∑ y ∈ siteClosedCube K, g y ^ 3) ≤
      (cGN4D * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) * Real.sqrt (∑' y : SiteZ4, g y ^ 2) +
        3 * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) * M_inf) *
      (∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) := by
  let S := siteClosedCube K
  let N : ℕ := K + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  let w := interp4D R S g
  let dw := interp4DDeriv R S g
  have hw_cont : Continuous w := continuous_interp4D R S g
  have hdw_cont : ∀ l, Continuous (dw l) := continuous_interp4DDeriv R S g
  -- Summability of finitely supported discrete `L²` and gradient sums:
  have hsum_g2 : Summable (fun y : SiteZ4 => g y ^ 2) :=
    summable_of_ne_finset_zero (s := S) fun y hy => by rw [hsupp y hy]; norm_num
  have hsum_diff_l : ∀ l : Fin 4, Summable (fun y : SiteZ4 => (g (shiftSiteZ4 y l) - g y) ^ 2) := by
    intro l
    refine summable_of_ne_finset_zero (s := siteClosedCube (K + 1)) fun y hy => ?_
    have hyS : y ∉ S := fun hm => hy (by
      simp only [S, siteClosedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
      intro k; have hk := hm k; omega)
    have hshS : shiftSiteZ4 y l ∉ S := fun hm => hy (by
      simp only [S, siteClosedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
      intro k
      by_cases hkl : k = l
      · subst hkl
        have hk := hm k
        simp only [shiftSiteZ4, Function.update_self] at hk
        omega
      · have hk := hm k
        simp only [shiftSiteZ4, Function.update_of_ne hkl] at hk
        omega)
    rw [hsupp y hyS, hsupp (shiftSiteZ4 y l) hshS, sub_self, sq, zero_mul]
  have hsum_diff : Summable (fun y : SiteZ4 => ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) :=
    summable_sum fun i _ => hsum_diff_l i
  -- Step 1: Compact-cube 4D Gagliardo–Nirenberg on `[-N, N]⁴`:
  have hGN : boxInt4 (N : ℝ) (fun z => w z ^ 3) ≤
      cGN4D * Real.sqrt (boxInt4 (N : ℝ) (fun z => w z ^ 2)) *
        boxInt4 (N : ℝ) (fun z => ∑ l : Fin 4, dw l z ^ 2) :=
    gagliardo_nirenberg_L3_4d_compact hN_pos hw_cont (interp4D_nonneg R S hg_nn)
      (interp4D_bdry_zero R K g) hdw_cont (hasDerivAt_interp4D_axis R S g)
  -- Helper: Continuous Bernoulli weight functions on `Pt4`:
  have hcont_bw : ∀ b : Fin 4 → Bool, Continuous (fun u : Pt4 => bernWeight4 (fun k => R.s (u k)) b) :=
    fun b => continuous_finsetProd Finset.univ fun k _ => by
      unfold bernBit; cases b k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_const.sub (R.cont_s.comp (continuous_apply k))
      · simp only [↓reduceIte]; exact R.cont_s.comp (continuous_apply k)
  have hcont_bew : ∀ (l : Fin 4) (b : Fin 4 → Bool),
      Continuous (fun u : Pt4 => bernEraseWeight4 (fun k => R.s (u k)) l b) := by
    intro l b; unfold bernEraseWeight4
    by_cases hbl : b l = true
    · simp only [hbl, ↓reduceIte]; exact continuous_const
    · simp only [Bool.eq_false_iff.mpr hbl, Bool.false_eq_true, ↓reduceIte]
      exact continuous_finsetProd (Finset.univ.erase l) fun k _ => by
        unfold bernBit; cases b k
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_const.sub (R.cont_s.comp (continuous_apply k))
        · simp only [↓reduceIte]; exact R.cont_s.comp (continuous_apply k)
  -- Step 2: Upper bound `boxInt4 N (w²) ≤ ∑'_y g(y)²`:
  have hw2_le : boxInt4 (N : ℝ) (fun z => w z ^ 2) ≤ ∑' y : SiteZ4, g y ^ 2 := by
    rw [boxInt4_nat_eq_sum_unitCubeInt4 N (F := fun z => w z ^ 2) (hw_cont.pow 2)]
    have hcell : ∀ x : SiteZ4,
        unitCubeInt4 (fun u => w (latticeShiftPt4 x u) ^ 2) ≤
          (1 / 16 : ℝ) * ∑ b : Fin 4 → Bool, g (cornerSiteEquiv b x) ^ 2 := by
      intro x
      have hmono := unitCubeInt4_mono_on
        (F := fun u => w (latticeShiftPt4 x u) ^ 2)
        (G := fun u => ∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 2)
        ((hw_cont.comp (continuous_latticeShiftPt4 x)).pow 2)
        (continuous_finsetSum Finset.univ fun b _ => (hcont_bw b).mul continuous_const)
        (fun u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ hu₃ => by
          let u := vec4 u₀ u₁ u₂ u₃
          have hu : ∀ k, u k ∈ Icc (0 : ℝ) 1 := by intro k; fin_cases k <;> assumption
          change interp4D R S g (latticeShiftPt4 x u) ^ 2 ≤
            ∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 2
          rw [interp4D_latticeShift_eq R S hsupp x hu]
          exact convex_sq_sum_le
            (bernWeight4_nonneg fun k => R.bounds (u k))
            (sum_bernWeight4 _) (fun b => g (cornerSiteEquiv b x)))
      rw [unitCubeInt4_finset_sum Finset.univ
        (F := fun b u => bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 2)
        (fun b _ => (hcont_bw b).mul continuous_const)] at hmono
      have hrw : (∑ b : Fin 4 → Bool,
          unitCubeInt4 (fun u => bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 2)) =
          (1 / 16 : ℝ) * ∑ b : Fin 4 → Bool, g (cornerSiteEquiv b x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcm : (fun u : Pt4 => bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 2) =
            fun u : Pt4 => g (cornerSiteEquiv b x) ^ 2 * bernWeight4 (fun k => R.s (u k)) b := by
          funext u; ring
        rw [hcm, unitCubeInt4_const_mul, unitCubeInt4_bernWeight4 R b]; ring
      linarith
    calc ∑ x ∈ siteHalfOpenCube N, unitCubeInt4 (fun u => w (latticeShiftPt4 x u) ^ 2)
        ≤ ∑ x ∈ siteHalfOpenCube N, (1 / 16 : ℝ) * ∑ b : Fin 4 → Bool, g (cornerSiteEquiv b x) ^ 2 :=
          Finset.sum_le_sum fun x _ => hcell x
      _ = (1 / 16 : ℝ) * ∑ b : Fin 4 → Bool, ∑ x ∈ siteHalfOpenCube N, g (cornerSiteEquiv b x) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / 16 : ℝ) * ∑ _b : Fin 4 → Bool, ∑' y : SiteZ4, g y ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by norm_num)
          have hmap : (∑ x ∈ siteHalfOpenCube N, g (cornerSiteEquiv b x) ^ 2) =
              ∑ y ∈ (siteHalfOpenCube N).map (cornerSiteEquiv b).toEmbedding, g y ^ 2 := by
            rw [Finset.sum_map]; rfl
          rw [hmap]
          exact hsum_g2.sum_le_tsum _ fun y _ => sq_nonneg _
      _ = ∑' y : SiteZ4, g y ^ 2 := by simp
  -- Step 3: Upper bound `boxInt4 N (|∇w|²) ≤ (∫_0^1 R.ds²) * ∑'_y ∑_i (g(y + e_i) - g y)²`:
  have hgrad_le : boxInt4 (N : ℝ) (fun z => ∑ l : Fin 4, dw l z ^ 2) ≤
      (∫ t in (0 : ℝ)..1, R.ds t ^ 2) *
        ∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2 := by
    rw [boxInt4_finset_sum Finset.univ (F := fun l z => dw l z ^ 2) (fun l _ => (hdw_cont l).pow 2),
        Summable.tsum_finsetSum (fun i _ => hsum_diff_l i), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [boxInt4_nat_eq_sum_unitCubeInt4 N (F := fun z => dw l z ^ 2) ((hdw_cont l).pow 2)]
    have hcell_l : ∀ x : SiteZ4,
        unitCubeInt4 (fun u => dw l (latticeShiftPt4 x u) ^ 2) ≤
          (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) *
            ∑ b : Fin 4 → Bool,
              (if b l then 0 else (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) := by
      intro x
      let Gl (b : Fin 4 → Bool) (u : Pt4) : ℝ :=
        R.ds (u l) ^ 2 * bernEraseWeight4 (fun k => R.s (u k)) l b *
          (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2
      have hGl_cont : ∀ b, Continuous (Gl b) := fun b =>
        (((R.cont_ds.comp (continuous_apply l)).pow 2).mul (hcont_bew l b)).mul continuous_const
      have hmono := unitCubeInt4_mono_on
        (F := fun u => dw l (latticeShiftPt4 x u) ^ 2)
        (G := fun u => ∑ b : Fin 4 → Bool, Gl b u)
        (((hdw_cont l).comp (continuous_latticeShiftPt4 x)).pow 2)
        (continuous_finsetSum Finset.univ fun b _ => hGl_cont b)
        (fun u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ hu₃ => by
          let u := vec4 u₀ u₁ u₂ u₃
          have hu : ∀ k, u k ∈ Icc (0 : ℝ) 1 := by intro k; fin_cases k <;> assumption
          change interp4DDeriv R S g l (latticeShiftPt4 x u) ^ 2 ≤ ∑ b : Fin 4 → Bool, Gl b u
          rw [interp4DDeriv_latticeShift_eq R S hsupp l x hu, mul_pow]
          have hcs := convex_sq_sum_le
            (bernEraseWeight4_nonneg (fun k => R.bounds (u k)) l)
            (sum_bernEraseWeight4 _ l)
            (fun b => g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x))
          have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg (R.ds (u l)))
          rw [Finset.mul_sum] at hm
          refine le_trans hm (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
          dsimp only [Gl]; ring)
      rw [unitCubeInt4_finset_sum Finset.univ (F := Gl) (fun b _ => hGl_cont b)] at hmono
      refine le_trans hmono (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbl : b l = true
      · have hz : Gl b = fun _ => 0 := by
          funext u; dsimp only [Gl, bernEraseWeight4]; simp [hbl]
        rw [hz]; unfold unitCubeInt4; simp [hbl]
      · have hbf : b l = false := Bool.eq_false_iff.mpr hbl
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hcm : Gl b = fun u : Pt4 =>
            (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2 *
              (R.ds (u l) ^ 2 * bernEraseWeight4 (fun k => R.s (u k)) l b) := by
          funext u; dsimp only [Gl]; ring
        rw [hcm, unitCubeInt4_const_mul,
            unitCubeInt4_axis_mul_bernEraseWeight4 R (fun t => R.ds t ^ 2) l hbf]
        ring
    calc ∑ x ∈ siteHalfOpenCube N, unitCubeInt4 (fun u => dw l (latticeShiftPt4 x u) ^ 2)
        ≤ ∑ x ∈ siteHalfOpenCube N,
            (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) *
              ∑ b : Fin 4 → Bool,
                (if b l then 0
                 else (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) :=
          Finset.sum_le_sum fun x _ => hcell_l x
      _ = (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) *
            ∑ b : Fin 4 → Bool,
              (if b l then 0
               else ∑ x ∈ siteHalfOpenCube N,
                 (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          cases b l <;> simp
      _ ≤ (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) *
            ∑ b : Fin 4 → Bool,
              (if b l then 0 else ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_)
            (mul_nonneg (by norm_num) (integral_nonneg zero_le_one fun _ _ => sq_nonneg _))
          by_cases hbl : b l = true
          · simp [hbl]
          · simp only [Bool.eq_false_iff.mpr hbl, Bool.false_eq_true, ↓reduceIte]
            have hmap : (∑ x ∈ siteHalfOpenCube N,
                (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) =
                ∑ y ∈ (siteHalfOpenCube N).map (cornerSiteEquiv b).toEmbedding,
                  (g (shiftSiteZ4 y l) - g y) ^ 2 := by
              rw [Finset.sum_map]; rfl
            rw [hmap]
            exact (hsum_diff_l l).sum_le_tsum _ fun y _ => sq_nonneg _
      _ = (∫ t in (0 : ℝ)..1, R.ds t ^ 2) * ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2 := by
          have hcount : (∑ b : Fin 4 → Bool,
              if b l then (0 : ℝ) else ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2) =
              8 * ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2 := by
            have h8 : (∑ b : Fin 4 → Bool, if b l then (0 : ℝ) else 1) = 8 := by
              rw [← Equiv.sum_comp quadEquivBool4]
              fin_cases l <;> simp [Fintype.sum_prod_type, quadEquivBool4] <;> norm_num
            have hmul : (∑ b : Fin 4 → Bool,
                if b l then (0 : ℝ) else ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2) =
                (∑ b : Fin 4 → Bool, if b l then (0 : ℝ) else 1) *
                  ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              cases b l <;> simp
            rw [hmul, h8]
          rw [hcount]; ring
  -- Step 4: Cubic variance deficit `∑_{y ∈ S} g(y)³ - boxInt4 N (w³) ≤ 3 (∫ s(1-s)) M_inf ∑'_y ∑_i (Δ_i g)²`:
  have hM_nn : 0 ≤ M_inf := le_trans (hg_nn (fun _ => 0)) (hg_le (fun _ => 0))
  have hcube_sub_le : (∑ y ∈ S, g y ^ 3) - boxInt4 (N : ℝ) (fun z => w z ^ 3) ≤
      3 * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) * M_inf *
        ∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2 := by
    have hg3_le_cells : (∑ y ∈ S, g y ^ 3) ≤
        ∑ x ∈ siteHalfOpenCube N,
          unitCubeInt4 (fun u => ∑ b : Fin 4 → Bool,
            bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) := by
      have hcell3 : ∀ x : SiteZ4,
          unitCubeInt4 (fun u => ∑ b : Fin 4 → Bool,
            bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) =
          (1 / 16 : ℝ) * ∑ b : Fin 4 → Bool, g (cornerSiteEquiv b x) ^ 3 := by
        intro x
        rw [unitCubeInt4_finset_sum Finset.univ
            (F := fun b u => bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3)
            (fun b _ => (hcont_bw b).mul continuous_const),
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcm : (fun u : Pt4 => bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) =
            fun u : Pt4 => g (cornerSiteEquiv b x) ^ 3 * bernWeight4 (fun k => R.s (u k)) b := by
          funext u; ring
        rw [hcm, unitCubeInt4_const_mul, unitCubeInt4_bernWeight4 R b]; ring
      simp_rw [hcell3]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hb_ge : ∀ b : Fin 4 → Bool,
          (∑ y ∈ S, g y ^ 3) ≤ ∑ x ∈ siteHalfOpenCube N, g (cornerSiteEquiv b x) ^ 3 := by
        intro b
        have hmap : (∑ x ∈ siteHalfOpenCube N, g (cornerSiteEquiv b x) ^ 3) =
            ∑ y ∈ (siteHalfOpenCube N).map (cornerSiteEquiv b).toEmbedding, g y ^ 3 := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => pow_nonneg (hg_nn y) 3
        intro y hy
        rw [Finset.mem_map_equiv]
        simp only [S, siteClosedCube, siteHalfOpenCube, N, Fintype.mem_piFinset,
          Finset.mem_Icc, Finset.mem_Ico, cornerSiteEquiv, Equiv.coe_fn_symm_mk] at hy ⊢
        intro k
        have hk := hy k
        cases b k <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      calc (∑ y ∈ S, g y ^ 3)
          = (1 / 16 : ℝ) * ∑ _b : Fin 4 → Bool, (∑ y ∈ S, g y ^ 3) := by simp
        _ ≤ (1 / 16 : ℝ) * ∑ b : Fin 4 → Bool, ∑ x ∈ siteHalfOpenCube N, g (cornerSiteEquiv b x) ^ 3 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hb_ge b) (by norm_num)
    rw [boxInt4_nat_eq_sum_unitCubeInt4 N (F := fun z => w z ^ 3) (hw_cont.pow 3)]
    have hcell_def : ∀ x : SiteZ4,
        unitCubeInt4 (fun u => ∑ b : Fin 4 → Bool,
            bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) -
          unitCubeInt4 (fun u => w (latticeShiftPt4 x u) ^ 3) ≤
        3 * M_inf * (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) *
          ∑ l : Fin 4, ∑ b : Fin 4 → Bool,
            (if b l then 0
             else (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) := by
      intro x
      rw [← unitCubeInt4_sub
        (F := fun u => ∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3)
        (G := fun u => w (latticeShiftPt4 x u) ^ 3)
        (continuous_finsetSum Finset.univ fun b _ => (hcont_bw b).mul continuous_const)
        ((hw_cont.comp (continuous_latticeShiftPt4 x)).pow 3)]
      let Vl (l : Fin 4) (b : Fin 4 → Bool) (u : Pt4) : ℝ :=
        (3 * M_inf) * ((R.s (u l) * (1 - R.s (u l))) *
          bernEraseWeight4 (fun k => R.s (u k)) l b) *
          (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2
      have hVl_cont : ∀ l b, Continuous (Vl l b) := fun l b =>
        (continuous_const.mul
          (((R.cont_s.comp (continuous_apply l)).mul
            (continuous_const.sub (R.cont_s.comp (continuous_apply l)))).mul
            (hcont_bew l b))).mul continuous_const
      have hmono := unitCubeInt4_mono_on
        (F := fun u => (∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) -
          w (latticeShiftPt4 x u) ^ 3)
        (G := fun u => ∑ l : Fin 4, ∑ b : Fin 4 → Bool, Vl l b u)
        ((continuous_finsetSum Finset.univ fun b _ => (hcont_bw b).mul continuous_const).sub
          ((hw_cont.comp (continuous_latticeShiftPt4 x)).pow 3))
        (continuous_finsetSum Finset.univ fun l _ =>
          continuous_finsetSum Finset.univ fun b _ => hVl_cont l b)
        (fun u₀ hu₀ u₁ hu₁ u₂ hu₂ u₃ hu₃ => by
          let u := vec4 u₀ u₁ u₂ u₃
          have hu : ∀ k, u k ∈ Icc (0 : ℝ) 1 := by intro k; fin_cases k <;> assumption
          have hs_u : ∀ k, 0 ≤ R.s (u k) ∧ R.s (u k) ≤ 1 := fun k => R.bounds (u k)
          change (∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) -
            interp4D R S g (latticeShiftPt4 x u) ^ 3 ≤ ∑ l : Fin 4, ∑ b : Fin 4 → Bool, Vl l b u
          rw [interp4D_latticeShift_eq R S hsupp x hu]
          have hc1 := bernWeight4_cube_sub_mean_cube_le hs_u
            (fun b => hg_nn (cornerSiteEquiv b x)) (fun b => hg_le (cornerSiteEquiv b x))
          have hc2 := bernWeight4_var_le hs_u (fun b => g (cornerSiteEquiv b x))
          have hc12 : (∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x) ^ 3) -
              (∑ b : Fin 4 → Bool, bernWeight4 (fun k => R.s (u k)) b * g (cornerSiteEquiv b x)) ^ 3 ≤
              3 * M_inf * ∑ l : Fin 4, R.s (u l) * (1 - R.s (u l)) *
                ∑ b : Fin 4 → Bool,
                  (if b l then 0 else
                    (∏ k ∈ Finset.univ.erase l, bernBit (R.s (u k)) (b k)) *
                      (g (cornerSiteEquiv (Function.update b l true) x) - g (cornerSiteEquiv b x)) ^ 2) :=
            le_trans hc1 (mul_le_mul_of_nonneg_left hc2 (by positivity))
          refine le_trans hc12 (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbl : b l = true
          · dsimp only [Vl, bernEraseWeight4]; simp [hbl]
          · have hbf : b l = false := Bool.eq_false_iff.mpr hbl
            dsimp only [Vl, bernEraseWeight4]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, cornerSiteEquiv_update_true hbf x]
            ring)
      rw [unitCubeInt4_finset_sum Finset.univ
        (F := fun l u => ∑ b : Fin 4 → Bool, Vl l b u)
        (fun l _ => continuous_finsetSum Finset.univ fun b _ => hVl_cont l b)] at hmono
      refine le_trans hmono (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [unitCubeInt4_finset_sum Finset.univ (F := Vl l) (fun b _ => hVl_cont l b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbl : b l = true
      · have hz : Vl l b = fun _ => 0 := by
          funext u; dsimp only [Vl, bernEraseWeight4]; simp [hbl]
        rw [hz]; unfold unitCubeInt4; simp [hbl]
      · have hbf : b l = false := Bool.eq_false_iff.mpr hbl
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hcm : Vl l b = fun u : Pt4 =>
            (3 * M_inf * (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) *
              ((R.s (u l) * (1 - R.s (u l))) * bernEraseWeight4 (fun k => R.s (u k)) l b) := by
          funext u; dsimp only [Vl]; ring
        rw [hcm, unitCubeInt4_const_mul,
            unitCubeInt4_axis_mul_bernEraseWeight4 R (fun t => R.s t * (1 - R.s t)) l hbf]
        ring
    have hsum_cells := Finset.sum_le_sum fun x (_ : x ∈ siteHalfOpenCube N) => hcell_def x
    rw [Finset.sum_sub_distrib] at hsum_cells
    have hvar_nn : 0 ≤ ∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t) :=
      integral_nonneg zero_le_one fun t _ =>
        mul_nonneg (R.bounds t).1 (by linarith [(R.bounds t).2])
    have hrhs_le : (∑ x ∈ siteHalfOpenCube N,
        3 * M_inf * (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) *
          ∑ l : Fin 4, ∑ b : Fin 4 → Bool,
            (if b l then 0
             else (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2)) ≤
        3 * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) * M_inf *
          ∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2 := by
      rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun i _ => hsum_diff_l i),
          Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.sum_comm]
      have hl_le : (∑ b : Fin 4 → Bool, ∑ x ∈ siteHalfOpenCube N,
          (if b l then (0 : ℝ)
           else (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2)) ≤
          8 * ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2 := by
        have h8 : (∑ b : Fin 4 → Bool, if b l then (0 : ℝ) else 1) = 8 := by
          rw [← Equiv.sum_comp quadEquivBool4]
          fin_cases l <;> simp [Fintype.sum_prod_type, quadEquivBool4] <;> norm_num
        calc (∑ b : Fin 4 → Bool, ∑ x ∈ siteHalfOpenCube N,
                (if b l then (0 : ℝ)
                 else (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2))
            ≤ ∑ b : Fin 4 → Bool,
                (if b l then (0 : ℝ) else 1) * ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2 := by
              refine Finset.sum_le_sum fun b _ => ?_
              by_cases hbl : b l = true
              · simp [hbl]
              · simp only [Bool.eq_false_iff.mpr hbl, Bool.false_eq_true, ↓reduceIte, one_mul]
                have hmap : (∑ x ∈ siteHalfOpenCube N,
                    (g (shiftSiteZ4 (cornerSiteEquiv b x) l) - g (cornerSiteEquiv b x)) ^ 2) =
                    ∑ y ∈ (siteHalfOpenCube N).map (cornerSiteEquiv b).toEmbedding,
                      (g (shiftSiteZ4 y l) - g y) ^ 2 := by
                  rw [Finset.sum_map]; rfl
                rw [hmap]
                exact (hsum_diff_l l).sum_le_tsum _ fun y _ => sq_nonneg _
          _ = 8 * ∑' y : SiteZ4, (g (shiftSiteZ4 y l) - g y) ^ 2 := by
              rw [← Finset.sum_mul, h8]
      have hm := mul_le_mul_of_nonneg_left hl_le
        (mul_nonneg (by positivity : 0 ≤ 3 * M_inf * (1 / 8 : ℝ)) hvar_nn)
      linarith
    linarith
  -- Combine Step 1, Step 2, Step 3, and Step 4:
  have hGN_disc : boxInt4 (N : ℝ) (fun z => w z ^ 3) ≤
      cGN4D * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) * Real.sqrt (∑' y : SiteZ4, g y ^ 2) *
        (∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) := by
    have h1 : Real.sqrt (boxInt4 (N : ℝ) (fun z => w z ^ 2)) ≤
        Real.sqrt (∑' y : SiteZ4, g y ^ 2) := Real.sqrt_le_sqrt hw2_le
    have h2 : cGN4D * Real.sqrt (boxInt4 (N : ℝ) (fun z => w z ^ 2)) *
        boxInt4 (N : ℝ) (fun z => ∑ l : Fin 4, dw l z ^ 2) ≤
        (cGN4D * Real.sqrt (∑' y : SiteZ4, g y ^ 2)) *
          ((∫ t in (0 : ℝ)..1, R.ds t ^ 2) *
            ∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (le_of_lt cGN4D_pos)) hgrad_le
        (boxInt4_nonneg (le_of_lt hN_pos) fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (le_of_lt cGN4D_pos) (Real.sqrt_nonneg _))
    linarith
  linarith

/-! ### 5. Infinite-Volume `ℤ⁴` Discrete `L³` Gagliardo–Nirenberg and Profile Envelope -/

private theorem young_add_sq_le {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by
  have hmul : η * (((1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2) - (a + b) ^ 2) =
      (η * a - b) ^ 2 := by
    field_simp [ne_of_gt hη]
    ring
  have hnn : 0 ≤ η * (((1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2) - (a + b) ^ 2) := by
    rw [hmul]; exact sq_nonneg _
  have hsub : 0 ≤ ((1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2) - (a + b) ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hη
  linarith

private theorem tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds).inv_tendsto_atTop

/-- **Global Infinite-Volume Discrete `L³` Gagliardo–Nirenberg Inequality on `ℤ⁴` (`SymRamp1D`)**:
For every `SymRamp1D` profile `R` and every `f : SiteZ4 → ℝ` with `0 ≤ f ≤ M_inf`,
`f ∈ ℓ²(ℤ⁴)`, and `∇⁺f ∈ ℓ²(ℤ⁴)`, `f ∈ ℓ³(ℤ⁴)` and
`∑'_x f(x)³ ≤ (cGN4D * (∫_0^1 R.ds²) * √(∑'_x f(x)²) + 3 * (∫_0^1 R.s(1 - R.s)) * M_inf) * ∑'_x ∑_i (f(x + e_i) - f(x))²`. -/
theorem discrete_gagliardo_nirenberg_L3_Z4_symRamp (R : SymRamp1D)
    {f : SiteZ4 → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    {M_inf : ℝ} (hf_le : ∀ x, f x ≤ M_inf)
    (hsum_f2 : Summable (fun x : SiteZ4 => f x ^ 2))
    (hsum_df : Summable (fun x : SiteZ4 => ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2)) :
    Summable (fun x : SiteZ4 => f x ^ 3) ∧
      (∑' x : SiteZ4, f x ^ 3) ≤
        (cGN4D * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) * Real.sqrt (∑' x : SiteZ4, f x ^ 2) +
          3 * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) * M_inf) *
        (∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2) := by
  have hM_nn : 0 ≤ M_inf := le_trans (hf_nn (fun _ => 0)) (hf_le (fun _ => 0))
  have hsum_f3 : Summable (fun x : SiteZ4 => f x ^ 3) :=
    Summable.of_nonneg_of_le (fun x => pow_nonneg (hf_nn x) 3)
      (fun x => by
        calc f x ^ 3 = f x * f x ^ 2 := by ring
          _ ≤ M_inf * f x ^ 2 := mul_le_mul_of_nonneg_right (hf_le x) (sq_nonneg _))
      (hsum_f2.mul_left M_inf)
  refine ⟨hsum_f3, hsum_f3.tsum_le_of_sum_le fun F => ?_⟩
  let L2 : ℝ := ∑' x : SiteZ4, f x ^ 2
  let D2 : ℝ := ∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2
  let Ids : ℝ := ∫ t in (0 : ℝ)..1, R.ds t ^ 2
  let Ivar : ℝ := ∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)
  let CR : ℝ := cGN4D * Ids * Real.sqrt L2 + 3 * Ivar * M_inf
  have hL2_nn : 0 ≤ L2 := tsum_nonneg fun _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIds_nn : 0 ≤ Ids := integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hIvar_nn : 0 ≤ Ivar :=
    integral_nonneg zero_le_one fun t _ => mul_nonneg (R.bounds t).1 (by linarith [(R.bounds t).2])
  have hCR_nn : 0 ≤ CR := by dsimp [CR]; positivity
  let l1 (x : SiteZ4) : ℝ := ∑ i : Fin 4, |(x i : ℝ)|
  let B : ℕ := F.sup (fun x => ∑ i : Fin 4, (x i).natAbs)
  have hl1_F : ∀ x ∈ F, l1 x ≤ (B : ℝ) := by
    intro x hx
    have hnat : ∑ i : Fin 4, (x i).natAbs ≤ B :=
      Finset.le_sup (f := fun z : SiteZ4 => ∑ i : Fin 4, (z i).natAbs) hx
    have hcast : (∑ i : Fin 4, ((x i).natAbs : ℝ)) ≤ (B : ℝ) := by exact_mod_cast hnat
    refine le_trans (le_of_eq ?_) hcast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Int.natAbs_eq (x i) with h | h <;> rw [h] <;> push_cast <;> simp
  -- Step 1: For fixed `m : ℕ` (`η = ((m : ℝ) + 1)⁻¹`), pass `N → ∞`:
  have hstep_m : ∀ m : ℕ,
      (∑ x ∈ F, f x ^ 3) ≤ CR * (1 + ((m : ℝ) + 1)⁻¹) * D2 := by
    intro m
    let η : ℝ := ((m : ℝ) + 1)⁻¹
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hinv_η : 1 / η = (m : ℝ) + 1 := by
      dsimp [η]; rw [one_div, inv_inv]
    have hN_bound : ∀ {N : ℕ}, B ≤ N →
        (1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) ^ 3 * (∑ x ∈ F, f x ^ 3) ≤
          CR * ((1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (((N : ℝ) + 1)⁻¹) ^ 2) := by
      intro N hBN
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      let τ (x : SiteZ4) : ℝ := max 0 (1 - l1 x / ((N : ℝ) + 1))
      let g (x : SiteZ4) : ℝ := τ x * f x
      have hτ_nn : ∀ x, 0 ≤ τ x := fun _ => le_max_left 0 _
      have hτ_le1 : ∀ x, τ x ≤ 1 := fun x => by
        dsimp [τ]
        refine max_le (by norm_num) ?_
        have hl1_nn : 0 ≤ l1 x := Finset.sum_nonneg fun i _ => abs_nonneg _
        have hdiv_nn : 0 ≤ l1 x / ((N : ℝ) + 1) := div_nonneg hl1_nn (le_of_lt hN1_pos)
        linarith
      have hg_nn : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hτ_nn x) (hf_nn x)
      have hg_le : ∀ x, g x ≤ M_inf := fun x =>
        calc τ x * f x ≤ 1 * f x := mul_le_mul_of_nonneg_right (hτ_le1 x) (hf_nn x)
          _ = f x := one_mul _
          _ ≤ M_inf := hf_le x
      have hsupp : ∀ x ∉ siteClosedCube (N + 1), g x = 0 := by
        intro x hx
        simp only [siteClosedCube, Fintype.mem_piFinset, Finset.mem_Icc,
          not_forall, not_and_or, not_le] at hx
        rcases hx with ⟨i₀, hi₀⟩
        have habs : (N : ℝ) + 1 < |(x i₀ : ℝ)| := by
          rcases hi₀ with hlt | hgt
          · have hle : x i₀ ≤ -((N + 1 : ℕ) : ℤ) - 1 := by omega
            have hr : (x i₀ : ℝ) ≤ -((N : ℝ) + 1) - 1 := by push_cast at hle ⊢; exact_mod_cast hle
            rw [abs_of_neg (by linarith)]; linarith
          · have hge : ((N + 1 : ℕ) : ℤ) + 1 ≤ x i₀ := by omega
            have hr : ((N : ℝ) + 1) + 1 ≤ (x i₀ : ℝ) := by push_cast at hge ⊢; exact_mod_cast hge
            rw [abs_of_pos (by linarith)]; linarith
        have hl1_gt : (N : ℝ) + 1 < l1 x := by
          have hsub : |(x i₀ : ℝ)| ≤ l1 x :=
            Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ i₀)
          linarith
        have hdiv : 1 < l1 x / ((N : ℝ) + 1) := (one_lt_div hN1_pos).mpr hl1_gt
        have hτ0 : τ x = 0 := max_eq_left (by linarith)
        dsimp [g]; rw [hτ0, zero_mul]
      have hτ_lip : ∀ (x : SiteZ4) (i : Fin 4),
          |τ (shiftSiteZ4 x i) - τ x| ≤ ((N : ℝ) + 1)⁻¹ := by
        intro x i
        have hl1_diff : |l1 (shiftSiteZ4 x i) - l1 x| ≤ 1 := by
          have hdiff_eq : l1 (shiftSiteZ4 x i) - l1 x = |((x i : ℝ) + 1)| - |(x i : ℝ)| := by
            dsimp [l1]
            rw [← Finset.sum_sub_distrib,
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            have her : ∑ j ∈ Finset.univ.erase i, (|(shiftSiteZ4 x i j : ℝ)| - |(x j : ℝ)|) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                simp [shiftSiteZ4, Function.update_of_ne (Finset.mem_erase.mp hj).1]
            rw [her, add_zero]; simp [shiftSiteZ4]
          rw [hdiff_eq]
          simpa using abs_abs_sub_abs_le_abs_sub ((x i : ℝ) + 1) (x i : ℝ)
        have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          rw [abs_le]
          refine ⟨?_, ?_⟩ <;> cases le_total 0 a <;> cases le_total 0 b <;>
            simp only [max_eq_left, max_eq_right, *] <;>
            linarith [le_abs_self (a - b), neg_le_abs (a - b)]
        refine le_trans (hmax_lip _ _) ?_
        have hq : (1 - l1 (shiftSiteZ4 x i) / ((N : ℝ) + 1)) - (1 - l1 x / ((N : ℝ) + 1)) =
            -(l1 (shiftSiteZ4 x i) - l1 x) / ((N : ℝ) + 1) := by ring
        rw [hq, abs_div, abs_neg, abs_of_pos hN1_pos, ← one_div]
        exact div_le_div_of_nonneg_right hl1_diff (le_of_lt hN1_pos)
      -- Apply compact-support theorem on `siteClosedCube (N + 1)`:
      have hfin := finSupp_gagliardo_nirenberg_L3_Z4_symRamp R (N + 1) hg_nn hg_le hsupp
      -- Bound `∑'_y g(y)² ≤ L2`:
      have hsum_g2 : Summable (fun y : SiteZ4 => g y ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun y => by
            dsimp [g]; rw [mul_pow]
            calc τ y ^ 2 * f y ^ 2 ≤ 1 ^ 2 * f y ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hτ_nn y) (hτ_le1 y) 2) (sq_nonneg _)
              _ = f y ^ 2 := by ring)
          hsum_f2
      have hg2_le : (∑' y : SiteZ4, g y ^ 2) ≤ L2 :=
        hsum_g2.tsum_le_tsum (fun y => by
          dsimp [g]; rw [mul_pow]
          calc τ y ^ 2 * f y ^ 2 ≤ 1 ^ 2 * f y ^ 2 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hτ_nn y) (hτ_le1 y) 2) (sq_nonneg _)
            _ = f y ^ 2 := by ring) hsum_f2
      -- Pointwise gradient bound on `g`:
      have hpt_dg : ∀ y : SiteZ4,
          (∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) ≤
            (1 + η) * (∑ i : Fin 4, (f (shiftSiteZ4 y i) - f y) ^ 2) +
              (4 * (1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2) * f y ^ 2 := by
        intro y
        have hi : ∀ i : Fin 4,
            (g (shiftSiteZ4 y i) - g y) ^ 2 ≤
              (1 + η) * (f (shiftSiteZ4 y i) - f y) ^ 2 +
                ((1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2) * f y ^ 2 := by
          intro i
          have hdecomp : g (shiftSiteZ4 y i) - g y =
              (τ (shiftSiteZ4 y i) * (f (shiftSiteZ4 y i) - f y)) +
                ((τ (shiftSiteZ4 y i) - τ y) * f y) := by
            dsimp [g]; ring
          rw [hdecomp]
          have hyng := young_add_sq_le hη_pos
            (τ (shiftSiteZ4 y i) * (f (shiftSiteZ4 y i) - f y))
            ((τ (shiftSiteZ4 y i) - τ y) * f y)
          rw [hinv_η] at hyng
          have h1 : (τ (shiftSiteZ4 y i) * (f (shiftSiteZ4 y i) - f y)) ^ 2 ≤
              (f (shiftSiteZ4 y i) - f y) ^ 2 := by
            rw [mul_pow]
            calc τ (shiftSiteZ4 y i) ^ 2 * (f (shiftSiteZ4 y i) - f y) ^ 2
                ≤ 1 ^ 2 * (f (shiftSiteZ4 y i) - f y) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (hτ_nn _) (hτ_le1 _) 2) (sq_nonneg _)
              _ = (f (shiftSiteZ4 y i) - f y) ^ 2 := by ring
          have h2 : ((τ (shiftSiteZ4 y i) - τ y) * f y) ^ 2 ≤
              (((N : ℝ) + 1)⁻¹) ^ 2 * f y ^ 2 := by
            rw [mul_pow, ← sq_abs (τ (shiftSiteZ4 y i) - τ y)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hτ_lip y i) 2) (sq_nonneg _)
          have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + η)
          have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + ((m : ℝ) + 1))
          linarith
        calc (∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2)
            ≤ ∑ i : Fin 4, ((1 + η) * (f (shiftSiteZ4 y i) - f y) ^ 2 +
                ((1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2) * f y ^ 2) :=
              Finset.sum_le_sum fun i _ => hi i
          _ = (1 + η) * (∑ i : Fin 4, (f (shiftSiteZ4 y i) - f y) ^ 2) +
                (4 * (1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2) * f y ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
      have hsum_rhs : Summable (fun y : SiteZ4 =>
          (1 + η) * (∑ i : Fin 4, (f (shiftSiteZ4 y i) - f y) ^ 2) +
            (4 * (1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2) * f y ^ 2) :=
        (hsum_df.mul_left (1 + η)).add
          (hsum_f2.mul_left (4 * (1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2))
      have hsum_dg : Summable (fun y : SiteZ4 => ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hpt_dg hsum_rhs
      have hdg_le : (∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) ≤
          (1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (((N : ℝ) + 1)⁻¹) ^ 2 := by
        calc (∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2)
            ≤ ∑' y : SiteZ4, ((1 + η) * (∑ i : Fin 4, (f (shiftSiteZ4 y i) - f y) ^ 2) +
                (4 * (1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2) * f y ^ 2) :=
              hsum_dg.tsum_le_tsum hpt_dg hsum_rhs
          _ = (1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (((N : ℝ) + 1)⁻¹) ^ 2 := by
              rw [(hsum_df.mul_left (1 + η)).tsum_add
                  (hsum_f2.mul_left (4 * (1 + ((m : ℝ) + 1)) * (((N : ℝ) + 1)⁻¹) ^ 2)),
                  tsum_mul_left, tsum_mul_left]
              dsimp only [D2, L2]; ring
      -- Lower bound `∑_{y ∈ siteClosedCube (N + 1)} g(y)³` on `F`:
      have hBN_real : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
      have h1m_nn : 0 ≤ 1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹ := by
        have hle1 : (B : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
          (div_le_one hN1_pos).mpr (by linarith)
        rw [← div_eq_mul_inv]; linarith
      have hF_sub : F ⊆ siteClosedCube (N + 1) := by
        intro x hx
        simp only [siteClosedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hi_le : |(x i : ℝ)| ≤ (B : ℝ) :=
          le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (x j : ℝ)) (Finset.mem_univ i))
            (hl1_F x hx)
        constructor
        · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [(abs_le.mp hi_le).1]
        · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [(abs_le.mp hi_le).2]
      have hF_g3 : (1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) ^ 3 * (∑ x ∈ F, f x ^ 3) ≤
          ∑ y ∈ siteClosedCube (N + 1), g y ^ 3 := by
        calc (1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) ^ 3 * (∑ x ∈ F, f x ^ 3)
            = ∑ x ∈ F, ((1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) * f x) ^ 3 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ x ∈ F, g x ^ 3 := Finset.sum_le_sum fun x hx => by
              refine pow_le_pow_left₀ (mul_nonneg h1m_nn (hf_nn x)) ?_ 3
              dsimp [g, τ]
              refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right 0 _)) (hf_nn x)
              rw [← div_eq_mul_inv]
              linarith [div_le_div_of_nonneg_right (hl1_F x hx) (le_of_lt hN1_pos)]
          _ ≤ ∑ y ∈ siteClosedCube (N + 1), g y ^ 3 :=
              Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun y _ _ => pow_nonneg (hg_nn y) 3
      -- Combine with `hfin`:
      have hCR_g_le : cGN4D * Ids * Real.sqrt (∑' y : SiteZ4, g y ^ 2) + 3 * Ivar * M_inf ≤ CR := by
        dsimp only [CR]
        have hsq := Real.sqrt_le_sqrt hg2_le
        linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (le_of_lt cGN4D_pos) hIds_nn)]
      calc (1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) ^ 3 * (∑ x ∈ F, f x ^ 3)
          ≤ ∑ y ∈ siteClosedCube (N + 1), g y ^ 3 := hF_g3
        _ ≤ (cGN4D * Ids * Real.sqrt (∑' y : SiteZ4, g y ^ 2) + 3 * Ivar * M_inf) *
              (∑' y : SiteZ4, ∑ i : Fin 4, (g (shiftSiteZ4 y i) - g y) ^ 2) := hfin
        _ ≤ CR * ((1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (((N : ℝ) + 1)⁻¹) ^ 2) :=
            mul_le_mul hCR_g_le hdg_le
              (tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hCR_nn
    have hlim_l : Tendsto
        (fun N : ℕ => (1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) ^ 3 * (∑ x ∈ F, f x ^ 3))
        atTop (𝓝 (∑ x ∈ F, f x ^ 3)) := by
      have h1 : Tendsto (fun N : ℕ => (1 - (B : ℝ) * ((N : ℝ) + 1)⁻¹) ^ 3) atTop (𝓝 ((1 - (B : ℝ) * 0) ^ 3)) :=
        (tendsto_const_nhds.sub (tendsto_inv_nat_add_one.const_mul (B : ℝ))).pow 3
      simpa using h1.mul_const (∑ x ∈ F, f x ^ 3)
    have hlim_r : Tendsto
        (fun N : ℕ => CR * ((1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (((N : ℝ) + 1)⁻¹) ^ 2))
        atTop (𝓝 (CR * (1 + η) * D2)) := by
      have h1 : Tendsto
          (fun N : ℕ => CR * ((1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (((N : ℝ) + 1)⁻¹) ^ 2))
          atTop (𝓝 (CR * ((1 + η) * D2 + 4 * (1 + ((m : ℝ) + 1)) * L2 * (0 : ℝ) ^ 2))) :=
        ((tendsto_const_nhds.add
          ((tendsto_inv_nat_add_one.pow 2).const_mul (4 * (1 + ((m : ℝ) + 1)) * L2))).const_mul CR)
      simpa [mul_assoc] using h1
    exact le_of_tendsto_of_tendsto hlim_l hlim_r (by
      filter_upwards [eventually_ge_atTop B] with N hBN
      exact hN_bound hBN)
  -- Step 2: Pass `m → ∞` (`((m : ℝ) + 1)⁻¹ → 0`):
  have hlim_m : Tendsto (fun m : ℕ => CR * (1 + ((m : ℝ) + 1)⁻¹) * D2) atTop (𝓝 (CR * D2)) := by
    have h1 : Tendsto (fun m : ℕ => CR * (1 + ((m : ℝ) + 1)⁻¹) * D2) atTop
        (𝓝 (CR * (1 + 0) * D2)) :=
      (((tendsto_const_nhds.add tendsto_inv_nat_add_one).const_mul CR).mul_const D2)
    simpa using h1
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_m (Eventually.of_forall hstep_m)

/-- **Width-`α` Polynomial `C¹` Cubic Hermite Discrete `L³` Gagliardo–Nirenberg on `ℤ⁴`**:
For every `α ∈ (0, 1]` and `0 ≤ f ≤ M_inf` with `f, ∇⁺f ∈ ℓ²(ℤ⁴)`,
`∑'_x f(x)³ ≤ ((6 * cGN4D / (5 * α)) * √(∑'_x f(x)²) + (27 * α / 70) * M_inf) * ∑'_x ∑_i (f(x + e_i) - f(x))²`. -/
theorem discrete_gagliardo_nirenberg_L3_Z4_hermite {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : SiteZ4 → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    {M_inf : ℝ} (hf_le : ∀ x, f x ≤ M_inf)
    (hsum_f2 : Summable (fun x : SiteZ4 => f x ^ 2))
    (hsum_df : Summable (fun x : SiteZ4 => ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2)) :
    Summable (fun x : SiteZ4 => f x ^ 3) ∧
      (∑' x : SiteZ4, f x ^ 3) ≤
        (((6 * cGN4D) / (5 * α)) * Real.sqrt (∑' x : SiteZ4, f x ^ 2) +
          ((27 * α) / 70) * M_inf) *
        (∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2) := by
  let Rα := hermiteUnit.rescale hα0 hα1
  obtain ⟨hsum3, hle⟩ := discrete_gagliardo_nirenberg_L3_Z4_symRamp Rα hf_nn hf_le hsum_f2 hsum_df
  refine ⟨hsum3, le_trans hle (le_of_eq ?_)⟩
  dsimp only [Rα]
  rw [hermiteUnit.int_ds_sq_rescale hα0 hα1, int_hermiteUnit_ds_sq,
      hermiteUnit.int_var_rescale hα0 hα1, int_hermiteUnit_var]
  field_simp [ne_of_gt hα0]
  ring

/-- **Sharp Width-`α` Discrete `L³` Gagliardo–Nirenberg Inequality on `ℤ⁴` (`ε → 0⁺` `S`-Ramp)**:
For every `α ∈ (0, 1]` and `0 ≤ f ≤ M_inf` with `f, ∇⁺f ∈ ℓ²(ℤ⁴)`,
`∑'_x f(x)³ ≤ ((cGN4D / α) * √(∑'_x f(x)²) + (α / 2) * M_inf) * ∑'_x ∑_i (f(x + e_i) - f(x))²`. -/
theorem discrete_gagliardo_nirenberg_L3_Z4 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : SiteZ4 → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    {M_inf : ℝ} (hf_le : ∀ x, f x ≤ M_inf)
    (hsum_f2 : Summable (fun x : SiteZ4 => f x ^ 2))
    (hsum_df : Summable (fun x : SiteZ4 => ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2)) :
    Summable (fun x : SiteZ4 => f x ^ 3) ∧
      (∑' x : SiteZ4, f x ^ 3) ≤
        ((cGN4D / α) * Real.sqrt (∑' x : SiteZ4, f x ^ 2) + (α / 2) * M_inf) *
        (∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2) := by
  have hM_nn : 0 ≤ M_inf := le_trans (hf_nn (fun _ => 0)) (hf_le (fun _ => 0))
  have hsum3 : Summable (fun x : SiteZ4 => f x ^ 3) :=
    (discrete_gagliardo_nirenberg_L3_Z4_hermite hα0 hα1 hf_nn hf_le hsum_f2 hsum_df).1
  refine ⟨hsum3, ?_⟩
  let L2 : ℝ := ∑' x : SiteZ4, f x ^ 2
  let D2 : ℝ := ∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2
  have hD2_nn : 0 ≤ D2 := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : ∀ m : ℕ,
      (∑' x : SiteZ4, f x ^ 3) ≤
        ((cGN4D / α) * (1 / (1 - (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹)) * Real.sqrt L2 +
          3 * α * (1 / 6 + (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹) * M_inf) * D2 := by
    intro m
    let ε : ℝ := (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹
    have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε < 1 / 2 := by
      have hinv1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      dsimp [ε]; linarith
    let R := (quadCapUnit hε0 hε1).rescale hα0 hα1
    have hgn := (discrete_gagliardo_nirenberg_L3_Z4_symRamp R hf_nn hf_le hsum_f2 hsum_df).2
    have hds : (∫ t in (0 : ℝ)..1, R.ds t ^ 2) ≤ (1 / α) * (1 / (1 - ε)) := by
      dsimp only [R]
      rw [(quadCapUnit hε0 hε1).int_ds_sq_rescale hα0 hα1]
      exact mul_le_mul_of_nonneg_left (int_quadCapUnit_ds_sq_le hε0 hε1) (by positivity)
    have hvar : (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) ≤ α * (1 / 6 + ε) := by
      dsimp only [R]
      rw [(quadCapUnit hε0 hε1).int_var_rescale hα0 hα1]
      exact mul_le_mul_of_nonneg_left (int_quadCapUnit_var_le hε0 hε1) (le_of_lt hα0)
    refine le_trans hgn ?_
    refine mul_le_mul_of_nonneg_right ?_ hD2_nn
    have h1 : cGN4D * (∫ t in (0 : ℝ)..1, R.ds t ^ 2) * Real.sqrt L2 ≤
        (cGN4D / α) * (1 / (1 - ε)) * Real.sqrt L2 := by
      have hm1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hds (le_of_lt cGN4D_pos)) (Real.sqrt_nonneg L2)
      refine le_trans hm1 (le_of_eq ?_); ring
    have h2 : 3 * (∫ t in (0 : ℝ)..1, R.s t * (1 - R.s t)) * M_inf ≤
        3 * α * (1 / 6 + ε) * M_inf := by
      have hm2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvar (by norm_num : (0 : ℝ) ≤ 3)) hM_nn
      refine le_trans hm2 (le_of_eq ?_); ring
    dsimp only [L2, ε] at h1 h2 ⊢
    linarith
  have hε_lim : Tendsto (fun m : ℕ => (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_nat_add_one.const_mul (1 / 4 : ℝ)
  have hlim : Tendsto
      (fun m : ℕ => ((cGN4D / α) * (1 / (1 - (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹)) * Real.sqrt L2 +
        3 * α * (1 / 6 + (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹) * M_inf) * D2)
      atTop (𝓝 (((cGN4D / α) * Real.sqrt L2 + (α / 2) * M_inf) * D2)) := by
    have h1 : Tendsto
        (fun m : ℕ => ((cGN4D / α) * (1 / (1 - (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹)) * Real.sqrt L2 +
          3 * α * (1 / 6 + (1 / 4 : ℝ) * ((m : ℝ) + 1)⁻¹) * M_inf) * D2)
        atTop (𝓝 (((cGN4D / α) * (1 / (1 - 0)) * Real.sqrt L2 +
          3 * α * (1 / 6 + 0) * M_inf) * D2)) :=
      (((((tendsto_const_nhds.div (tendsto_const_nhds.sub hε_lim) (by norm_num)).const_mul
          (cGN4D / α)).mul_const (Real.sqrt L2)).add
        (((tendsto_const_nhds.add hε_lim).const_mul (3 * α)).mul_const M_inf)).mul_const D2)
    have hrew : (((cGN4D / α) * (1 / (1 - 0)) * Real.sqrt L2 +
        3 * α * (1 / 6 + 0) * M_inf) * D2) =
        ((cGN4D / α) * Real.sqrt L2 + (α / 2) * M_inf) * D2 := by ring
    rw [← hrew]; exact h1
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hm)

/-- **Closed-Form Optimized Profile Envelope `C_{3, ℤ⁴}(μ)` on `ℤ⁴`**:
Minimizing `(cGN4D / α) √(∑ f²) + (α / 2) M_inf` over `α ∈ (0, 1]` yields:
`∑'_x f(x)³ ≤ max (√(2 * cGN4D * √(∑'_x f(x)²) * M_inf)) (cGN4D * √(∑'_x f(x)²) + M_inf / 2) * ∑'_x ∑_i (f(x + e_i) - f(x))²`. -/
theorem discrete_gagliardo_nirenberg_L3_Z4_envelope
    {f : SiteZ4 → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    {M_inf : ℝ} (hf_le : ∀ x, f x ≤ M_inf)
    (hsum_f2 : Summable (fun x : SiteZ4 => f x ^ 2))
    (hsum_df : Summable (fun x : SiteZ4 => ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2)) :
    (∑' x : SiteZ4, f x ^ 3) ≤
      max (Real.sqrt (2 * cGN4D * Real.sqrt (∑' x : SiteZ4, f x ^ 2) * M_inf))
        (cGN4D * Real.sqrt (∑' x : SiteZ4, f x ^ 2) + M_inf / 2) *
      (∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2) := by
  let L2 : ℝ := ∑' x : SiteZ4, f x ^ 2
  let D2 : ℝ := ∑' x : SiteZ4, ∑ i : Fin 4, (f (shiftSiteZ4 x i) - f x) ^ 2
  have hM_nn : 0 ≤ M_inf := le_trans (hf_nn (fun _ => 0)) (hf_le (fun _ => 0))
  have hL2_nn : 0 ≤ L2 := tsum_nonneg fun _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hM0 : M_inf = 0
  · have hf0 : ∀ x, f x = 0 := fun x => le_antisymm (hM0 ▸ hf_le x) (hf_nn x)
    simp [hf0]
  have hM_pos : 0 < M_inf := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  by_cases hL0 : L2 = 0
  · have hgn1 := (discrete_gagliardo_nirenberg_L3_Z4 zero_lt_one le_rfl
      hf_nn hf_le hsum_f2 hsum_df).2
    refine le_trans hgn1 (mul_le_mul_of_nonneg_right ?_ hD2_nn)
    refine le_trans ?_ (le_max_right _ _)
    change (cGN4D / 1) * Real.sqrt L2 + (1 / 2 : ℝ) * M_inf ≤ cGN4D * Real.sqrt L2 + M_inf / 2
    linarith
  have hL_pos : 0 < L2 := lt_of_le_of_ne hL2_nn (Ne.symm hL0)
  by_cases hregime : 2 * cGN4D * Real.sqrt L2 ≤ M_inf
  · let α : ℝ := Real.sqrt ((2 * cGN4D * Real.sqrt L2) / M_inf)
    have hα0 : 0 < α := by
      dsimp [α]; exact Real.sqrt_pos.mpr (div_pos (by positivity) hM_pos)
    have hα1 : α ≤ 1 := by
      dsimp [α]; rw [Real.sqrt_le_one]; exact (div_le_one hM_pos).mpr hregime
    have hgn := (discrete_gagliardo_nirenberg_L3_Z4 hα0 hα1 hf_nn hf_le hsum_f2 hsum_df).2
    refine le_trans hgn (mul_le_mul_of_nonneg_right ?_ hD2_nn)
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    change (cGN4D / α) * Real.sqrt L2 + (α / 2) * M_inf =
      Real.sqrt (2 * cGN4D * Real.sqrt L2 * M_inf)
    have hα_sq : α ^ 2 = (2 * cGN4D * Real.sqrt L2) / M_inf :=
      Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hM_pos))
    have hval : ((cGN4D / α) * Real.sqrt L2 + (α / 2) * M_inf) ^ 2 =
        2 * cGN4D * Real.sqrt L2 * M_inf := by
      have h1 : (cGN4D / α) * Real.sqrt L2 = (α / 2) * M_inf := by
        rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hα0)]
        calc cGN4D * Real.sqrt L2
            = (1 / 2 : ℝ) * (((2 * cGN4D * Real.sqrt L2) / M_inf) * M_inf) := by
              rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)]; ring
          _ = (1 / 2 : ℝ) * (α ^ 2 * M_inf) := by rw [hα_sq]
          _ = α / 2 * M_inf * α := by ring
      rw [h1]
      calc ((α / 2) * M_inf + (α / 2) * M_inf) ^ 2
          = α ^ 2 * M_inf ^ 2 := by ring
        _ = ((2 * cGN4D * Real.sqrt L2) / M_inf) * M_inf ^ 2 := by rw [hα_sq]
        _ = 2 * cGN4D * Real.sqrt L2 * M_inf := by
            rw [sq, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hM_pos)]
    rw [← hval, Real.sqrt_sq (by positivity)]
  · have hgn1 := (discrete_gagliardo_nirenberg_L3_Z4 zero_lt_one le_rfl
      hf_nn hf_le hsum_f2 hsum_df).2
    refine le_trans hgn1 (mul_le_mul_of_nonneg_right ?_ hD2_nn)
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    change (cGN4D / 1) * Real.sqrt L2 + (1 / 2 : ℝ) * M_inf = cGN4D * Real.sqrt L2 + M_inf / 2
    ring

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
