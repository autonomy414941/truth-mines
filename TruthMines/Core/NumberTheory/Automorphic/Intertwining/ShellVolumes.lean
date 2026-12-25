/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-!
# Finite-place shells for the simple-root integral

The shell of order `-k`, for positive `k`, has additive mass
`q^k (1 - q⁻¹)`. The remaining cell is the integer ring, of mass one.
The proof uses the existing self-dual Haar, local integer ring and Tate module.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open MeasureTheory MeasureTheory.Measure Metric
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal Pointwise

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "q" => v.asIdeal.absNorm

@[simp] theorem unitAdditiveHaar_closedBall_one :
    unitAdditiveHaar v (closedBall 0 1) = 1 := by
  have h := unitAdditiveHaar_integers v
  change unitAdditiveHaar v (Local.integers Fv : Set Fv) = 1 at h
  simpa only [Local.coe_integers] using h

theorem unitAdditiveHaar_openBall_one :
    unitAdditiveHaar v (ball 0 1) = (q : ℝ≥0∞)⁻¹ := by
  have hq : (q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have he : unitAdditiveHaar v (closedBall 0 1) =
      (q : ℝ≥0∞) * unitAdditiveHaar v (ball 0 1) := by
    simp only [unitAdditiveHaar, Measure.smul_apply, smul_eq_mul]
    rw [Place.dx_fin_closedBall_one, mul_left_comm]
  rw [unitAdditiveHaar_closedBall_one] at he
  calc
    _ = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * unitAdditiveHaar v (ball 0 1)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hq (by simp), one_mul]
    _ = _ := by rw [← he, mul_one]

theorem unitAdditiveHaar_sphere_one :
    unitAdditiveHaar v (sphere 0 1) = 1 - (q : ℝ≥0∞)⁻¹ := by
  have he : sphere (0 : Fv) 1 = closedBall 0 1 \ ball 0 1 := by
    ext x
    simp only [mem_sphere, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt]
    exact ⟨fun he => ⟨he.le,he.ge⟩, fun h => h.1.antisymm h.2⟩
  have hf : unitAdditiveHaar v (ball 0 1) ≠ ∞ := by
    rw [unitAdditiveHaar_openBall_one]
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne')
  rw [he, measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet hf,
    unitAdditiveHaar_closedBall_one, unitAdditiveHaar_openBall_one]

theorem unitAdditiveHaar_sphere_step_pow (k : ℕ) :
    unitAdditiveHaar v (sphere 0 (v.step ^ k)) =
      ENNReal.ofReal ((q : ℝ) ^ k) * (1 - (q : ℝ≥0∞)⁻¹) := by
  let a := v.uniformizer ^ (-(k : ℤ))
  have ha : ‖(a : Fv)‖ = v.step ^ k := by
    rw [v.norm_eq]
    change v.step ^ (-v.ord (v.uniformizer ^ (-(k : ℤ)))) = _
    rw [v.ord_zpow, v.ord_uniformizer, mul_one, neg_neg, zpow_natCast]
  have he : sphere (0 : Fv) (v.step ^ k) = a • sphere 0 1 := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem_sphere, dist_zero_right, mem_sphere,
      dist_zero_right]
    change ‖x‖ = v.step ^ k ↔ ‖((a⁻¹ : Fvˣ) : Fv) * x‖ = 1
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha, ← div_eq_inv_mul,
      div_eq_iff (pow_ne_zero _ v.step_pos.ne'), one_mul]
  rw [he, unitAdditiveHaar_smul_set, unitAdditiveHaar_sphere_one,
    moduleCharacter_uniformizer_zpow, neg_neg, zpow_natCast]

/-- The integral cell followed by the shells of negative order. -/
def simpleRootCell : ℕ → Set Fv
  | 0 => closedBall 0 1
  | k + 1 => sphere 0 (v.step ^ (k + 1))

theorem simpleRootCell_norm_succ (k : ℕ) {x : Fv}
    (hx : x ∈ simpleRootCell v (k+1)) : ‖x‖ = v.step ^ (k+1) := by
  simpa only [simpleRootCell, mem_sphere, dist_zero_right] using hx

theorem simpleRootCell_one_lt_norm (k : ℕ) {x : Fv}
    (hx : x ∈ simpleRootCell v (k+1)) : 1 < ‖x‖ := by
  rw [simpleRootCell_norm_succ v k hx]
  have hmono : StrictMono (fun j : ℕ => v.step ^ j) := pow_right_strictMono₀ v.one_lt_step
  simpa only [pow_zero] using hmono (Nat.zero_lt_succ k)

theorem simpleRootCell_ne_zero (k : ℕ) {x : Fv}
    (hx : x ∈ simpleRootCell v (k+1)) : x ≠ 0 := by
  rintro rfl
  exact (not_lt_of_ge zero_le_one) ((norm_zero (E := Fv)) ▸ simpleRootCell_one_lt_norm v k hx)

theorem simpleRootCell_ord_mk0 (k : ℕ) {x : Fv} (hx : x ∈ simpleRootCell v (k+1))
    (hn : x ≠ 0) : v.ord (Units.mk0 x hn) = -((k+1 : ℕ) : ℤ) := by
  rw [v.ord_eq_iff, neg_neg, zpow_natCast]
  exact simpleRootCell_norm_succ v k hx

theorem simpleRootCell_measurable (k : ℕ) : MeasurableSet (simpleRootCell v k) := by
  cases k <;> simp only [simpleRootCell]
  · exact measurableSet_closedBall
  · exact isClosed_sphere.measurableSet

theorem simpleRootCell_finite (k : ℕ) : unitAdditiveHaar v (simpleRootCell v k) ≠ ∞ := by
  cases k with
  | zero => simp [simpleRootCell]
  | succ k =>
    rw [simpleRootCell, unitAdditiveHaar_sphere_step_pow]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((tsub_le_self : 1 - (q : ℝ≥0∞)⁻¹ ≤ 1).trans_lt (by simp))).ne

theorem simpleRootCell_pairwise : Pairwise (Function.onFun Disjoint (simpleRootCell v)) := by
  have hmono : StrictMono (fun k : ℕ => v.step ^ k) := pow_right_strictMono₀ v.one_lt_step
  intro k l h
  refine Set.disjoint_left.mpr fun x hk hl => h ?_
  rcases k with _ | k <;> rcases l with _ | l
  · rfl
  · have hs : 1 < v.step ^ (l+1) := by simpa only [pow_zero] using hmono (Nat.zero_lt_succ l)
    simp only [simpleRootCell, mem_closedBall, mem_sphere, dist_zero_right] at hk hl
    exact ((hl ▸ hk).not_gt hs).elim
  · have hs : 1 < v.step ^ (k+1) := by simpa only [pow_zero] using hmono (Nat.zero_lt_succ k)
    simp only [simpleRootCell, mem_closedBall, mem_sphere, dist_zero_right] at hk hl
    exact ((hk ▸ hl).not_gt hs).elim
  · simp only [simpleRootCell, mem_sphere, dist_zero_right] at hk hl
    exact hmono.injective (hk.symm.trans hl)

theorem simpleRootCell_iUnion : (⋃ k, simpleRootCell v k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨0,by simpa only [simpleRootCell,mem_closedBall,dist_zero_right]⟩
  · have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨z,hz⟩ := v.norm_eq_step hx₀
    have hmono := zpow_right_strictMono₀ v.one_lt_step
    have hz₀ : 0 < z := by
      apply hmono.lt_iff_lt.mp
      simpa only [zpow_zero,← hz] using lt_of_not_ge hx
    have he := Int.toNat_of_nonneg hz₀.le
    refine ⟨z.toNat,?_⟩
    cases h : z.toNat with
    | zero => simp [h] at he; omega
    | succ k =>
      simp only [simpleRootCell,mem_sphere,dist_zero_right]
      have hk : ((k + 1 : ℕ) : ℤ) = z := by rwa [h] at he
      rw [← zpow_natCast, hk]
      exact hz

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
