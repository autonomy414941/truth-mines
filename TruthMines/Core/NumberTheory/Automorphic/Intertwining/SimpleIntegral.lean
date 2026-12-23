/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleValues
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Absolute convergence and the rank-one Gindikin–Karpelevich integral

The normalized Haar contribution of the integral cell is one. In each subsequent
shell the power of the residue cardinality in the Haar mass cancels its inverse
power in the true spherical vector, leaving a convergent geometric series.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open MeasureTheory MeasureTheory.Measure Metric
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {i j : Fin n}
variable (v : FinPlace K) (α : Fin n → ℂˣ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "q" => v.asIdeal.absNorm
local notation "μ" => unitAdditiveHaar v
local notation "r" => ((α i : ℂ) / (α j : ℂ))

/-- The split rank-one Gindikin–Karpelevich factor. Its denominator is nonzero
in the absolutely convergent chamber. -/
def gindikinKarpelevichFactor (z : ℂ) : ℂ :=
  (1 - (q : ℂ)⁻¹ * z) / (1 - z)

private def cellValue (k : ℕ) : ℂ :=
  (q : ℂ) ^ (-(k : ℤ)) * r ^ k

private theorem cellValue_eq (h : IsSimpleRoot i j) (k : ℕ) {x : Fv}
    (hx : x ∈ simpleRootCell v k) :
    simpleIntertwiningKernel v α h 1 x = cellValue (i := i) (j := j) v α k := by
  cases k with
  | zero =>
    simp only [simpleRootCell, mem_closedBall, dist_zero_right] at hx
    rw [simpleIntertwiningKernel_integral v α h x hx]
    simp [cellValue]
  | succ k =>
    simp only [simpleRootCell, mem_sphere, dist_zero_right] at hx
    have hmono : StrictMono (fun k : ℕ => v.step ^ k) := pow_right_strictMono₀ v.one_lt_step
    have hlarge : 1 < ‖x‖ := by
      rw [hx]
      simpa only [pow_zero] using hmono (Nat.zero_lt_succ k)
    have hn : x ≠ 0 := by rintro rfl; exact (not_lt_of_ge zero_le_one) (norm_zero (E := Fv) ▸ hlarge)
    let a := Units.mk0 x hn
    have ha : v.ord a = -((k+1 : ℕ) : ℤ) := by
      rw [v.ord_eq_iff, neg_neg, zpow_natCast]
      exact hx
    change simpleIntertwiningKernel v α h 1 a = _
    rw [simpleIntertwiningKernel_nonintegral v α h a hlarge, ha, neg_neg, zpow_natCast]
    rfl

/-- The exact real Haar mass of a nonintegral root shell. -/
theorem simpleRootCell_real_succ (k : ℕ) :
    Measure.real μ (simpleRootCell v (k+1)) =
      (q : ℝ) ^ (k+1) * (1 - (q : ℝ)⁻¹) := by
  have hq : (q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  rw [measureReal_def, simpleRootCell, unitAdditiveHaar_sphere_step_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sub_of_le
    (ENNReal.inv_le_one.mpr (by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le))
      (by simp), ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem simpleIntertwiningKernel_norm_setIntegral_succ
    (h : IsSimpleRoot i j) (k : ℕ) :
    (∫ x in simpleRootCell v (k+1), ‖simpleIntertwiningKernel v α h 1 x‖ ∂μ) =
      (1 - (q : ℝ)⁻¹) * ‖r‖ ^ (k+1) := by
  rw [setIntegral_congr_fun (simpleRootCell_measurable v _) (g :=
      fun _ => ‖cellValue (i := i) (j := j) v α (k+1)‖)
      (fun x hx => congrArg norm (cellValue_eq v α h _ hx)), setIntegral_const,
    simpleRootCell_real_succ, smul_eq_mul, cellValue, norm_mul, norm_zpow,
    Complex.norm_natCast, norm_pow, zpow_neg, zpow_natCast]
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  field_simp

theorem simpleIntertwiningKernel_integrable_one (h : IsSimpleRoot i j) (hr : ‖r‖ < 1) :
    Integrable (simpleIntertwiningKernel v α h 1) μ := by
  rw [← integrableOn_univ, ← simpleRootCell_iUnion v]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro k
    exact (integrableOn_congr_fun (fun x hx => cellValue_eq v α h k hx)
      (simpleRootCell_measurable v k)).mpr (integrableOn_const (simpleRootCell_finite v k))
  · apply (summable_nat_add_iff 1).mp
    simp only [simpleIntertwiningKernel_norm_setIntegral_succ v α h]
    exact ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg r) hr)).mul_left _

private theorem simpleIntertwiningKernel_setIntegral_one (h : IsSimpleRoot i j) (k : ℕ) :
    (∫ x in simpleRootCell v k, simpleIntertwiningKernel v α h 1 x ∂μ) =
      if k = 0 then 1 else (1 - (q : ℂ)⁻¹) * r ^ k := by
  rw [setIntegral_congr_fun (simpleRootCell_measurable v _) (g :=
      fun _ => cellValue (i := i) (j := j) v α k) (fun x hx => cellValue_eq v α h _ hx),
    setIntegral_const]
  cases k with
  | zero => simp [simpleRootCell,measureReal_def,cellValue]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), simpleRootCell_real_succ v, Complex.real_smul, cellValue,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_natCast, zpow_neg, zpow_natCast]
    have hq : (q : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
    field_simp

theorem simpleIntertwiningKernel_integral_one (h : IsSimpleRoot i j) (hr : ‖r‖ < 1) :
    (∫ x, simpleIntertwiningKernel v α h 1 x ∂μ) = gindikinKarpelevichFactor v r := by
  let b := fun k : ℕ => ∫ x in simpleRootCell v k, simpleIntertwiningKernel v α h 1 x ∂μ
  have hI := simpleIntertwiningKernel_integrable_one v α h hr
  have hIU : IntegrableOn (simpleIntertwiningKernel v α h 1) (⋃ k, simpleRootCell v k) μ := by
    rw [simpleRootCell_iUnion v, integrableOn_univ]
    exact hI
  have hh := hasSum_integral_iUnion (simpleRootCell_measurable v) (simpleRootCell_pairwise v) hIU
  rw [simpleRootCell_iUnion v, setIntegral_univ] at hh
  have hb := hh.summable
  rw [← hh.tsum_eq, hb.tsum_eq_zero_add]
  simp only [simpleIntertwiningKernel_setIntegral_one v α h, ite_true, Nat.succ_ne_zero,
    ite_false]
  have hne : 1 - r ≠ 0 := by
    intro hh
    have hh' := (sub_eq_zero.mp hh).symm
    simp [hh'] at hr
  calc
    _ = 1 + ((1 - (q : ℂ)⁻¹) * r) * (∑' k : ℕ, r ^ k) := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [pow_succ]
      ring
    _ = _ := by
      rw [tsum_geometric_of_norm_lt_one hr, gindikinKarpelevichFactor]
      have hq : (q : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
      generalize ((α i : ℂ) / (α j : ℂ)) = z at hne ⊢
      field_simp [hne,hq]
      ring

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
