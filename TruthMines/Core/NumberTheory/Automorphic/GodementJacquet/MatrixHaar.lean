/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowHaar
public import Mathlib.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The determinant change of variables for additive Haar on the actual matrix space. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField TopologicalSpace
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Mv" => Matrix (Fin n) (Fin n) Fv

/-- Independent normalized additive Haar on all matrix entries. -/
def matrixMeasure (n : ℕ) : Measure (Matrix (Fin n) (Fin n) Fv) :=
  Measure.pi (fun _ : Fin n => rowMeasure v n)

instance matrixMeasure_isAddHaar (n : ℕ) : IsAddHaarMeasure (matrixMeasure v n) := by
  change IsAddHaarMeasure (Measure.pi (fun _ : Fin n => rowMeasure v n) :
    Measure (Fin n → Fin n → Fv))
  infer_instance

/-- The actual integer-matrix lattice, including singular integral matrices. -/
def matrixUnitCube (n : ℕ) : Set (Matrix (Fin n) (Fin n) Fv) :=
  Set.pi Set.univ (fun _ : Fin n => rowBall v n 0)

theorem mem_matrixUnitCube_iff (A : Mv) :
    A ∈ matrixUnitCube v n ↔ A ∈ (Place.fin v).subring.matrix := by
  change (∀ i ∈ (Set.univ : Set (Fin n)), A i ∈ rowBall v n 0) ↔
    ∀ i j, A i j ∈ (Place.subring (Place.fin v) : Set Fv)
  simp [rowBall_zero_mem_iff]

theorem matrixUnitCube_measurable (n : ℕ) : MeasurableSet (matrixUnitCube v n) :=
  MeasurableSet.univ_pi (fun _ => rowBall_measurable v n 0)

theorem matrixUnitCube_mass (n : ℕ) : matrixMeasure v n (matrixUnitCube v n) = 1 := by
  change (Measure.pi (fun _ : Fin n => rowMeasure v n))
    (Set.pi (Set.univ : Set (Fin n)) (fun _ => rowBall v n 0)) = 1
  rw [Measure.pi_pi]
  simp [rowBall_mass]

private def matrixIntegerCompact (n : ℕ) : PositiveCompacts (Matrix (Fin n) (Fin n) Fv) := by
  have hc : IsCompact (rowBall v n 0) := by
    apply isCompact_univ_pi
    intro i
    simpa [coordinateBall] using (Place.fin v).isCompact_subring (by simp)
  have ho : IsOpen (rowBall v n 0) := by
    apply isOpen_set_pi (Set.finite_univ)
    intro i hi
    simpa [coordinateBall] using (Place.fin v).isOpen_subring
  refine ⟨⟨matrixUnitCube v n, isCompact_univ_pi (fun _ => hc)⟩, ?_⟩
  change (interior (matrixUnitCube v n)).Nonempty
  have hOpen : IsOpen (matrixUnitCube v n) :=
    isOpen_set_pi (Set.finite_univ) (fun _ _ => ho)
  rw [hOpen.interior_eq]
  exact ⟨0, (mem_matrixUnitCube_iff v _).2 ((Place.fin v).subring.matrix.zero_mem)⟩

private theorem matrixHaar_eq_smul (μ : Measure Mv) [IsAddHaarMeasure μ] :
    μ = μ (matrixUnitCube v n) • matrixMeasure v n := by
  have : SecondCountableTopology Mv :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Fv))
  have : SigmaCompactSpace Mv :=
    inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → Fv))
  have h := addHaarMeasure_unique μ (matrixIntegerCompact v n)
  have h' := addHaarMeasure_unique (matrixMeasure v n) (matrixIntegerCompact v n)
  have hc : matrixMeasure v n (matrixIntegerCompact v n : Set Mv) = 1 := matrixUnitCube_mass v n
  rw [hc, one_smul] at h'
  exact h.trans (congrArg (μ (matrixUnitCube v n) • ·) h'.symm)

/-- Right multiplication by a general-linear element on all matrices,
not merely on the invertible locus. -/
def matrixRightEquiv (g : Gv) : Mv ≃ₗ[Fv] Mv where
  toLinearMap := LinearMap.mulRight Fv g.val
  invFun A := A * g⁻¹.val
  left_inv A := by
    change (A * g.val) * g⁻¹.val = A
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  right_inv A := by
    change (A * g⁻¹.val) * g.val = A
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

@[simp] theorem matrixRightEquiv_apply (g : Gv) (A : Mv) :
    matrixRightEquiv v g A = A * g.val := rfl

/-- Applying the row Jacobian to all independent rows gives the true
power of the Tate determinant module on the full matrix space. -/
theorem map_matrixMeasure_right (g : Gv) :
    (matrixMeasure v n).map (matrixRightEquiv v g) =
      determinantInverseModule v g.val ^ n • matrixMeasure v n := by
  let e := (matrixRightEquiv v g).toContinuousLinearEquiv
  let r := (rowRightEquiv v g).toContinuousLinearEquiv
  have : IsAddHaarMeasure ((matrixMeasure v n).map e) :=
    e.isAddHaarMeasure_map (matrixMeasure v n)
  have hpre : e ⁻¹' matrixUnitCube v n =
      Set.pi Set.univ (fun _ : Fin n => r ⁻¹' rowBall v n 0) := by
    ext A
    change (∀ i ∈ (Set.univ : Set (Fin n)), e A i ∈ rowBall v n 0) ↔
      (∀ i ∈ (Set.univ : Set (Fin n)), r (A i) ∈ rowBall v n 0)
    rfl
  have hrow : rowMeasure v n (r ⁻¹' rowBall v n 0) = determinantInverseModule v g.val := by
    rw [← Measure.map_apply r.continuous.measurable (rowBall_measurable v n 0)]
    change ((rowMeasure v n).map (rowRightEquiv v g)) (rowBall v n 0) = _
    rw [map_rowMeasure_right v g, Measure.smul_apply, smul_eq_mul, rowBall_mass]
    simp
  change (matrixMeasure v n).map e = _
  conv_lhs => rw [matrixHaar_eq_smul v ((matrixMeasure v n).map e)]
  rw [Measure.map_apply e.continuous.measurable (matrixUnitCube_measurable v n), hpre]
  congr 1
  change (Measure.pi (fun _ : Fin n => rowMeasure v n))
    (Set.pi Set.univ (fun _ : Fin n => r ⁻¹' rowBall v n 0)) = _
  rw [Measure.pi_pi]
  simp [hrow]

/-- Transposition preserves the same additive measure; no separate row and
column measure presentations are needed. -/
theorem map_matrixMeasure_transpose :
    (matrixMeasure v n).map (fun A : Mv => Aᵀ) = matrixMeasure v n := by
  let e := (Matrix.transposeLinearEquiv (Fin n) (Fin n) Fv Fv).toContinuousLinearEquiv
  have : IsAddHaarMeasure ((matrixMeasure v n).map e) :=
    e.isAddHaarMeasure_map (matrixMeasure v n)
  have hpre : e ⁻¹' matrixUnitCube v n = matrixUnitCube v n := by
    ext A
    change Aᵀ ∈ matrixUnitCube v n ↔ A ∈ matrixUnitCube v n
    rw [mem_matrixUnitCube_iff, mem_matrixUnitCube_iff]
    exact ⟨fun h i j => h j i, fun h i j => h j i⟩
  change (matrixMeasure v n).map e = _
  conv_lhs => rw [matrixHaar_eq_smul v ((matrixMeasure v n).map e)]
  rw [Measure.map_apply e.continuous.measurable (matrixUnitCube_measurable v n), hpre,
    matrixUnitCube_mass, one_smul]

/-- The same determinant multiplier under left matrix multiplication. -/
theorem map_matrixMeasure_left (g : Gv) :
    (matrixMeasure v n).map (fun A : Mv => g.val * A) =
      determinantInverseModule v g.val ^ n • matrixMeasure v n := by
  let gt : Gv := Matrix.GeneralLinearGroup.mkOfDetNeZero g.valᵀ (by simpa using g.det_ne_zero)
  let t : Mv → Mv := fun A => Aᵀ
  have ht : Measurable t :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) Fv Fv).toContinuousLinearEquiv.continuous.measurable
  let r : Mv → Mv := matrixRightEquiv v gt
  have hr : Measurable r := (matrixRightEquiv v gt).toContinuousLinearEquiv.continuous.measurable
  have hrep : (fun A : Mv => g.val * A) = t ∘ (r ∘ t) := by
    funext A
    change g.val * A = (Aᵀ * g.valᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [hrep, ← Measure.map_map ht (hr.comp ht), ← Measure.map_map hr ht]
  have hT : (matrixMeasure v n).map t = matrixMeasure v n := map_matrixMeasure_transpose v
  rw [hT]
  change ((matrixMeasure v n).map (matrixRightEquiv v gt)).map t = _
  rw [map_matrixMeasure_right v gt, Measure.map_smul _ ht.aemeasurable, hT]
  change determinantInverseModule v g.valᵀ ^ n • matrixMeasure v n = _
  simp [determinantInverseModule]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
