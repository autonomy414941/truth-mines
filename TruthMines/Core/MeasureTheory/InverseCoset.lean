/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.Group.Quotient

/-! # The inverse-coset projection for actual left quotients -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.InverseCoset

variable {G : Type*} [Group G] (H : Subgroup G)

/-- Realize the left quotient using inversion into Mathlib's right cosets. -/
abbrev inverseCoset (x : G) : G ⧸ H := QuotientGroup.mk x⁻¹

theorem inverseCoset_mul (x g : G) :
    inverseCoset H (x * g) = g⁻¹ • inverseCoset H x := by
  simp only [inverseCoset, mul_inv_rev]
  rfl

@[simp] theorem inverseCoset_out_inv (q : G ⧸ H) : inverseCoset H q.out⁻¹ = q := by
  simp [inverseCoset]

theorem inverseCoset_surj : Function.Surjective (inverseCoset H) :=
  fun q => ⟨q.out⁻¹, inverseCoset_out_inv H q⟩

theorem inverseCoset_eq_iff (g h : G) :
    inverseCoset H g = inverseCoset H h ↔ ∃ u : H, h = (u : G) * g := by
  rw [inverseCoset, inverseCoset, QuotientGroup.eq, inv_inv]
  constructor
  · intro hu
    refine ⟨⟨(g * h⁻¹)⁻¹, H.inv_mem hu⟩, ?_⟩
    simp [mul_inv_rev, mul_assoc]
  · rintro ⟨u, rfl⟩
    simp [mul_inv_rev]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_inverseCoset : Continuous (inverseCoset H) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem isOpenMap_inverseCoset :
    IsOpenMap (inverseCoset H : G → G ⧸ H) :=
  (QuotientGroup.isOpenMap_coe (N := H)).comp (Homeomorph.inv G).isOpenMap

end TruthMines.Core.MeasureTheory.InverseCoset
