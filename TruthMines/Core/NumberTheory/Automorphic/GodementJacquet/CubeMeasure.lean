/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowShell

/-! Product disintegration on the integral matrix lattice. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The entry law of Haar on the integral matrix lattice. -/
def integerEntryProbability : Measure Fv :=
  (unitAdditiveHaar v).restrict (Place.subring (Place.fin v) : Set Fv)

instance integerEntryProbability_isProbability : IsProbabilityMeasure (integerEntryProbability v) :=
  ⟨by simp [integerEntryProbability]⟩

/-- Additive Haar restricted to its integral row cube, of mass one. -/
def rowUnitProbability (n : ℕ) : Measure (Fin n → Fv) :=
  (rowMeasure v n).restrict (rowBall v n 0)

instance rowUnitProbability_isProbability (n : ℕ) : IsProbabilityMeasure (rowUnitProbability v n) :=
  ⟨by simp [rowUnitProbability, rowBall_mass]⟩

theorem rowUnitProbability_eq_pi (n : ℕ) :
    rowUnitProbability v n = Measure.pi (fun _ : Fin n => integerEntryProbability v) := by
  unfold rowUnitProbability rowMeasure rowBall
  rw [Measure.restrict_pi_pi]
  simp [integerEntryProbability, coordinateBall]

/-- Additive Haar restricted to its integral matrix cube, of mass one. -/
def matrixUnitProbability (n : ℕ) : Measure (Matrix (Fin n) (Fin n) Fv) :=
  Measure.pi (fun _ : Fin n => rowUnitProbability v n)

theorem matrixUnitProbability_eq_restrict (n : ℕ) :
    matrixUnitProbability v n = (matrixMeasure v n).restrict (matrixUnitCube v n) := by
  unfold matrixUnitProbability matrixMeasure matrixUnitCube rowUnitProbability
  exact (Measure.restrict_pi_pi _ _).symm

instance matrixUnitProbability_isProbability (n : ℕ) :
    IsProbabilityMeasure (matrixUnitProbability v n) :=
  ⟨by simp [matrixUnitProbability_eq_restrict, matrixUnitCube_mass]⟩

theorem measurePreserving_rowUnitProbability_right (k : finitePlaceIntegralSubgroup n v) :
    MeasurePreserving (rowRightEquiv v k.val) (rowUnitProbability v n) (rowUnitProbability v n) := by
  let e := (rowRightEquiv v k.val).toContinuousLinearEquiv
  have hm := e.continuous.measurable
  have hp : e ⁻¹' rowBall v n 0 = rowBall v n 0 :=
    Set.ext (fun x => rowRight_mem_rowBall_iff v k x 0)
  have hscale : determinantInverseModule v k.val.val = 1 := by
    change ENNReal.ofReal (((Place.fin v).moduleCharacter
      ((Matrix.GeneralLinearGroup.det k.val : Fvˣ) : Fv))⁻¹) = 1
    rw [finitePlace_moduleCharacter_eq_zpow,
      determinant_order_eq_zero_of_integral v k.val k.property]
    simp
  refine ⟨hm, ?_⟩
  change ((rowMeasure v n).restrict (rowBall v n 0)).map e =
    (rowMeasure v n).restrict (rowBall v n 0)
  rw [← hp, ← Measure.restrict_map hm (rowBall_measurable v n 0), hp]
  change ((rowMeasure v n).map (rowRightEquiv v k.val)).restrict (rowBall v n 0) =
    (rowMeasure v n).restrict (rowBall v n 0)
  rw [map_rowMeasure_right v k.val, hscale, one_smul]

/-- Split a matrix, in its true product law, into the last row and the other
rows. This is the Tonelli disintegration before choosing any pivot. -/
theorem measurePreserving_matrixUnitProbability_split (n : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → Fv) (Fin.last n))
      (matrixUnitProbability v (n + 1))
      ((rowUnitProbability v (n + 1)).prod
        (Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1)))) :=
  measurePreserving_piFinSuccAbove (fun _ => rowUnitProbability v (n + 1)) (Fin.last n)

/-- Forgetting the last entry of a row drops an independent variable of mass
one, leaving exactly the existing lower-rank row law. -/
theorem measurePreserving_rowUnitProbability_truncate (n : ℕ) :
    MeasurePreserving (fun r : Fin (n + 1) → Fv => fun i : Fin n => r i.castSucc)
      (rowUnitProbability v (n + 1)) (rowUnitProbability v n) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fv) (Fin.last n)
  have he : MeasurePreserving e (rowUnitProbability v (n + 1))
      ((integerEntryProbability v).prod (rowUnitProbability v n)) := by
    simpa only [rowUnitProbability_eq_pi] using
      measurePreserving_piFinSuccAbove (fun _ => integerEntryProbability v) (Fin.last n)
  have hs : MeasurePreserving Prod.snd
      ((integerEntryProbability v).prod (rowUnitProbability v n)) (rowUnitProbability v n) :=
    measurePreserving_snd
  convert hs.comp he using 1
  funext r i
  change r i.castSucc = r ((Fin.last n).succAbove i)
  rw [Fin.succAbove_last]

theorem rowUnitProbability_shell_mass (n e : ℕ) :
    rowUnitProbability v n (rowShell v n e) =
      ((v.asIdeal.absNorm : ℝ≥0∞)⁻¹) ^ (e * n) -
        ((v.asIdeal.absNorm : ℝ≥0∞)⁻¹) ^ ((e + 1) * n) := by
  have hsubset : ∀ j, rowBall v n j ⊆ rowBall v n 0 := by
    intro j
    induction j with
    | zero => exact Set.Subset.rfl
    | succ j ih => exact (rowBall_next_subset v n j).trans ih
  have hmeas : MeasurableSet (rowShell v n e) :=
    (rowBall_measurable v n e).diff (rowBall_measurable v n (e + 1))
  have hs : rowShell v n e ⊆ rowBall v n 0 := Set.sdiff_subset.trans (hsubset e)
  rw [rowUnitProbability, Measure.restrict_apply hmeas, inter_eq_self_of_subset_left hs, rowShell_mass]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
