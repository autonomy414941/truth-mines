/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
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
theorem finitePlaceIntegralSubgroup_det_ord_zero (g : FinitePlaceGL n v)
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
  rw [v.norm_eq, finitePlaceIntegralSubgroup_det_ord_zero v g hg, neg_zero, zpow_zero]

end TruthMines.Core.NumberTheory.Automorphic
