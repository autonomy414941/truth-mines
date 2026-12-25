/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The actual additive mass of a finite-place row at a prescribed minimum order. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric NumberField
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

private theorem residueNorm_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))

/-- One coordinate lies in the `e`th power of the uniformizer lattice. -/
def coordinateBall (e : ℕ) : Set Fv :=
  (v.uniformizer ^ (e : ℤ)) • (Place.subring (Place.fin v) : Set Fv)

theorem coordinateBall_eq_closedBall (e : ℕ) :
    coordinateBall v e = closedBall 0 (v.step ^ (-(e : ℤ))) := by
  change ((v.uniformizer ^ (e : ℤ) : Fvˣ) : Fv) •
    (Local.integers Fv : Set Fv) = _
  rw [Local.coe_integers, smul_unitClosedBall, v.norm_eq, v.ord_zpow,
    v.ord_uniformizer, mul_one]

/-- Unit additive Haar assigns the uniformizer lattice its standard mass. -/
theorem coordinateBall_mass (e : ℕ) :
    unitAdditiveHaar v (coordinateBall v e) =
      ((v.asIdeal.absNorm : ℝ≥0∞)⁻¹) ^ e := by
  rw [coordinateBall, unitAdditiveHaar_smul_set, unitAdditiveHaar_integers, mul_one,
    moduleCharacter_uniformizer_zpow, zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos (residueNorm_pos v) e),
    ENNReal.ofReal_pow (residueNorm_pos v).le, ENNReal.ofReal_natCast, ENNReal.inv_pow]

/-- Product of normalized local additive Haar measures on an actual matrix row. -/
def rowMeasure (n : ℕ) : Measure (Fin n → Fv) :=
  Measure.pi (fun _ => unitAdditiveHaar v)

/-- A row all of whose coordinates lie in the same uniformizer lattice. -/
def rowBall (n e : ℕ) : Set (Fin n → Fv) :=
  Set.pi Set.univ (fun _ => coordinateBall v e)

theorem rowBall_measurable (n e : ℕ) : MeasurableSet (rowBall v n e) := by
  apply MeasurableSet.pi (Set.countable_univ)
  intro i hi
  rw [coordinateBall_eq_closedBall]
  exact measurableSet_closedBall

theorem rowBall_next_subset (n e : ℕ) : rowBall v n (e + 1) ⊆ rowBall v n e := by
  have hle : v.step ^ (-((e + 1 : ℕ) : ℤ)) ≤ v.step ^ (-(e : ℤ)) :=
    (zpow_right_mono₀ v.one_lt_step.le) (by omega)
  intro x hx i hi
  have hr := hx i hi
  rw [coordinateBall_eq_closedBall] at hr ⊢
  exact closedBall_subset_closedBall hle hr

theorem rowBall_mass (n e : ℕ) :
    rowMeasure v n (rowBall v n e) =
      ((v.asIdeal.absNorm : ℝ≥0∞)⁻¹) ^ (e * n) := by
  simp [rowMeasure, rowBall, coordinateBall_mass, pow_mul]

/-- The exact minimum-order stratum in the integral row. -/
def rowShell (n e : ℕ) : Set (Fin n → Fv) :=
  rowBall v n e \ rowBall v n (e + 1)

theorem rowShell_mass (n e : ℕ) :
    rowMeasure v n (rowShell v n e) =
      ((v.asIdeal.absNorm : ℝ≥0∞)⁻¹) ^ (e * n) -
        ((v.asIdeal.absNorm : ℝ≥0∞)⁻¹) ^ ((e + 1) * n) := by
  have hq : (v.asIdeal.absNorm : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  rw [rowShell, measure_sdiff (rowBall_next_subset v n e)
    (rowBall_measurable v n (e+1)).nullMeasurableSet,
    rowBall_mass, rowBall_mass]
  rw [rowBall_mass]
  exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hq)

theorem rowShell_measurable (n e : ℕ) : MeasurableSet (rowShell v n e) :=
  (rowBall_measurable v n e).diff (rowBall_measurable v n (e + 1))

theorem rowBall_subset_zero (n e : ℕ) : rowBall v n e ⊆ rowBall v n 0 := by
  induction e with
  | zero => exact Set.Subset.rfl
  | succ e ih => exact (rowBall_next_subset v n e).trans ih

theorem rowShell_subset_zero (n e : ℕ) : rowShell v n e ⊆ rowBall v n 0 :=
  Set.sdiff_subset.trans (rowBall_subset_zero v n e)

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
