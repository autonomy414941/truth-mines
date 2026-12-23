/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
import TruthMines.Core.NumberTheory.Arith.Local.Basic

/-! # The determinant of a finite-place integral matrix unit -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The determinant of a finite-place integral matrix unit has order zero. -/
theorem GodementJacquet.determinant_order_eq_zero_of_integral (g : FinitePlaceGL n v)
    (hg : g ∈ finitePlaceIntegralSubgroup n v) : v.ord (Matrix.GeneralLinearGroup.det g) = 0 := by
  obtain ⟨k, rfl⟩ := hg
  let f := (Place.fin v).subring.subtype
  let a : Fvˣ := Units.map f.toMonoidHom (Matrix.GeneralLinearGroup.det k)
  have hd : (Matrix.GeneralLinearGroup.map f k).val.det = (a : Fv) := by
    change (k.val.map f).det = f k.val.det
    exact (RingHom.map_det f k.val).symm
  have h₁ : 0 ≤ v.ord a := (v.ord_nonneg_iff a).2
    (Local.norm_coe_le_one (Matrix.GeneralLinearGroup.det k).val)
  have h₂ : 0 ≤ v.ord a⁻¹ := (v.ord_nonneg_iff a⁻¹).2
    (Local.norm_coe_le_one ((Matrix.GeneralLinearGroup.det k)⁻¹).val)
  have hzero : v.ord a = 0 := by rw [v.ord_inv] at h₂; omega
  have he : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f k) = a := Units.ext hd
  change v.ord (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f k)) = 0
  rw [he, hzero]

/-- Equivalently, the determinant of such a matrix has norm one. -/
theorem finitePlaceIntegralSubgroup_norm_det {g : FinitePlaceGL n v}
    (hg : g ∈ finitePlaceIntegralSubgroup n v) : ‖g.val.det‖ = 1 := by
  change ‖((Matrix.GeneralLinearGroup.det g : Fvˣ) : Fv)‖ = 1
  rw [v.norm_eq, GodementJacquet.determinant_order_eq_zero_of_integral v g hg, neg_zero, zpow_zero]


/-- Every entry of an integral matrix unit is bounded by one. The subring
criterion in Minuscule/IntegralMatrix is its equivalent integral formulation. -/
theorem finitePlaceIntegralEntryNorm {g : FinitePlaceGL n v} (hg : g ∈ finitePlaceIntegralSubgroup n v) (i j : Fin n) :
    ‖g.val i j‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ := hg
  change ‖((k.val i j : (Place.fin v).subring) : Fv)‖ ≤ 1
  exact Local.mem_integers.mp (k.val i j).property

/-- An integral-entry matrix whose determinant is a unit belongs to
the embedded integer general linear group. -/
theorem mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one (g : FinitePlaceGL n v)
    (hentry : ∀ i j, ‖g.val i j‖ ≤ 1) (hdet : ‖g.val.det‖ = 1) :
    g ∈ finitePlaceIntegralSubgroup n v := by
  let O := (Place.fin v).subring
  let A : Matrix (Fin n) (Fin n) O := fun i j => ⟨g.val i j, Local.mem_integers.mpr (hentry i j)⟩
  have hA : A.map O.subtype = g.val := rfl
  have hdetA : O.subtype A.det = g.val.det := by
    rw [RingHom.map_det]
    change (A.map O.subtype).det = _
    rw [hA]
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (Local.isUnit_iff_norm.2 (by
    change ‖O.subtype A.det‖ = 1
    rwa [hdetA]))
  obtain ⟨a, ha⟩ := hunit
  refine ⟨a, Units.ext ?_⟩
  change a.val.map O.subtype = _
  rwa [ha]


/-- The determinant's Tate module, not the norm used to define the
topology of the completed field. -/
noncomputable abbrev finitePlaceDetModule (g : FinitePlaceGL n v) : ℝ :=
  (Place.fin v).moduleCharacter g.val.det

theorem finitePlaceDetModule_pos (g : FinitePlaceGL n v) : 0 < finitePlaceDetModule v g :=
  (Place.fin v).moduleCharacter_pos (Matrix.GeneralLinearGroup.det g)

theorem finitePlaceDetModule_mul (g h : FinitePlaceGL n v) :
    finitePlaceDetModule v (g * h) = finitePlaceDetModule v g * finitePlaceDetModule v h := by
  simp only [finitePlaceDetModule, Units.val_mul, Matrix.det_mul, map_mul]

theorem finitePlaceDetModule_eq_norm_pow_deg (g : FinitePlaceGL n v) :
    finitePlaceDetModule v g = ‖g.val.det‖ ^ v.deg := by
  rw [finitePlaceDetModule, Place.moduleCharacter_def, Place.deg_fin]

theorem finitePlaceDetModule_eq_one_of_integral {g : FinitePlaceGL n v}
    (hg : g ∈ finitePlaceIntegralSubgroup n v) : finitePlaceDetModule v g = 1 := by
  rw [finitePlaceDetModule_eq_norm_pow_deg, finitePlaceIntegralSubgroup_norm_det v hg, one_pow]

end TruthMines.Core.NumberTheory.Automorphic
