/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.CubeMeasure
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.TrailingBlock
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.MatrixKernel

/-! Characterizing the additive hyperspecial matrix volume without a quotient model. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Mv" => Matrix (Fin n) (Fin n) Fv
local notation "Kv" => finitePlaceIntegralSubgroup n v

theorem determinant_mem_subring_of_matrixUnitCube (A : Mv) (h : A ∈ matrixUnitCube v n) :
    A.det ∈ (Place.fin v).subring := by
  let f : Local.integers Fv →+* Fv := (Local.integers Fv).toSubring.subtype
  let B := Minuscule.integerMatrix v A ((mem_matrixUnitCube_iff v A).1 h)
  have hD : f B.det = A.det := (RingHom.map_det f B).trans rfl
  rw [← hD]
  exact B.det.property

/-- The determinant order of an invertible integral matrix is nonnegative. -/
theorem determinant_order_nonneg_of_matrixUnitCube (g : Gv) (h : g.val ∈ matrixUnitCube v n) :
    0 ≤ v.ord g.det :=
  (v.ord_nonneg_iff g.det).2 (Local.mem_integers.1 (determinant_mem_subring_of_matrixUnitCube v g.val h))

/-- Integral entries and unit determinant suffice for membership in the
actual embedded integral group. Invertibility is constructed in the
existing valuation ring, not postulated in a matrix proxy. -/
theorem mem_integralGroup_iff_cube_order (g : Gv) :
    g ∈ Kv ↔ g.val ∈ matrixUnitCube v n ∧ v.ord g.det = 0 := by
  constructor
  · intro h
    exact ⟨(mem_matrixUnitCube_iff v g.val).2 (Minuscule.hasIntegralEntries_of_integralGroup v ⟨g,h⟩),
      determinant_order_eq_zero_of_integral v g h⟩
  · rintro ⟨h, hd⟩
    let f : Local.integers Fv →+* Fv := (Local.integers Fv).toSubring.subtype
    let B := Minuscule.integerMatrix v g.val ((mem_matrixUnitCube_iff v g.val).1 h)
    have hD : f B.det = g.val.det := (RingHom.map_det f B).trans rfl
    have hI : ((g.det⁻¹ : Fvˣ) : Fv) ∈ Local.integers Fv := Local.mem_integers.2
      ((v.ord_nonneg_iff g.det⁻¹).1 (by rw [v.ord_inv, hd]; simp))
    let b : Local.integers Fv := ⟨(g.det⁻¹ : Fvˣ), hI⟩
    have hb : B.det * b = 1 := by
      apply Subtype.ext
      change f B.det * ((g.det⁻¹ : Fvˣ) : Fv) = 1
      rw [hD]
      exact congrArg (fun z : Fvˣ => (z : Fv)) (mul_inv_cancel g.det)
    let d : (Local.integers Fv)ˣ := ⟨B.det, b, hb, by rw [mul_comm, hb]⟩
    let k := Matrix.GeneralLinearGroup.mk'' B ⟨d, rfl⟩
    exact ⟨k, Units.ext rfl⟩

/-- The actual entries of an integral trailing block, separated into the
smaller cube, the upper-right column, and its last entry. -/
theorem trailingBlock_mem_matrixUnitCube_iff (A : Mv) (b : Fin n → Fv) (a : Fv) :
    trailingBlock A b a ∈ matrixUnitCube v (n + 1) ↔
      A ∈ matrixUnitCube v n ∧ b ∈ rowBall v n 0 ∧ a ∈ (Place.fin v).subring := by
  rw [mem_matrixUnitCube_iff, mem_matrixUnitCube_iff, rowBall_zero_mem_iff]
  constructor
  · intro h
    exact ⟨fun i j => by simpa using h i.castSucc j.castSucc,
      fun i => by simpa using h i.castSucc (Fin.last n),
      by simpa using h (Fin.last n) (Fin.last n)⟩
  · rintro ⟨hA, hb, ha⟩ i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa using ha
      | cast j => simp
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using hb i
      | cast j => simpa using hA i j

/-- The integer group lies in the mass-one additive cube. -/
theorem image_integralGroup_subset_matrixUnitCube :
    (fun g : Gv => g.val) '' (Kv : Set Gv) ⊆ matrixUnitCube v n := by
  rintro _ ⟨g, hg, rfl⟩
  exact ((mem_integralGroup_iff_cube_order v g).1 hg).1

theorem integralGroupMatrixMass_eq_cubeProbability :
    integralGroupMatrixMass v n =
      matrixUnitProbability v n ((fun g : Gv => g.val) '' (Kv : Set Gv)) := by
  rw [matrixUnitProbability_eq_restrict, Measure.restrict_apply
    ((matrixVal_isOpenEmbedding v n).measurableEmbedding.measurableSet_image'
      (finitePlaceIntegralSubgroup_isOpen n v).measurableSet),
    inter_eq_self_of_subset_left (image_integralGroup_subset_matrixUnitCube v)]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
