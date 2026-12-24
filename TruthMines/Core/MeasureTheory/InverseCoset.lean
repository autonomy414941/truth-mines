/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.MeasureTheory.Group.Arithmetic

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

theorem inverseCoset_subgroup_mul (u : H) (g : G) :
    inverseCoset H ((u : G) * g) = inverseCoset H g :=
  ((inverseCoset_eq_iff H g ((u : G) * g)).2 ⟨u, rfl⟩).symm

/-- Descend a function invariant under left multiplication by the subgroup. -/
def descend {E : Type*} (f : G → E) (hf : ∀ (u : H) g, f ((u : G) * g) = f g) :
    G ⧸ H → E :=
  Quotient.lift (fun x : G => f x⁻¹) (by
    intro x y hxy
    let h : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
    have hy : y = x * (h : G) := by simp [h]
    rw [hy, mul_inv_rev]
    exact (hf h⁻¹ x⁻¹).symm)

@[simp] theorem descend_inverseCoset {E : Type*} (f : G → E)
    (hf : ∀ (u : H) g, f ((u : G) * g) = f g) (g : G) :
    descend H f hf (inverseCoset H g) = f g := by
  change f (g⁻¹)⁻¹ = f g
  rw [inv_inv]

theorem measurable_inverseCoset [MeasurableSpace G] [MeasurableInv G] :
    Measurable (inverseCoset H : G → G ⧸ H) :=
  QuotientGroup.measurable_coe.comp measurable_inv

theorem measurable_descend [MeasurableSpace G] [MeasurableInv G] {E : Type*}
    [MeasurableSpace E] {f : G → E} (hf : Measurable f)
    (hi : ∀ (u : H) g, f ((u : G) * g) = f g) : Measurable (descend H f hi) :=
  QuotientGroup.measurable_from_quotient.mpr (hf.comp measurable_inv)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_inverseCoset : Continuous (inverseCoset H) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem isOpenMap_inverseCoset :
    IsOpenMap (inverseCoset H : G → G ⧸ H) :=
  (QuotientGroup.isOpenMap_coe (N := H)).comp (Homeomorph.inv G).isOpenMap

open Set Topology

variable [LocallyCompactSpace G]

/-- A compact subset of a locally compact left quotient has a compact lift. -/
theorem exists_compact_lift {C : Set (G ⧸ H)} (hc : IsCompact C) :
    ∃ L : Set G, IsCompact L ∧ C ⊆ inverseCoset H '' L := by
  have hex (q : G ⧸ H) : ∃ K : Set G, IsCompact K ∧ q.out⁻¹ ∈ interior K := by
    obtain ⟨K,hK,hq⟩ := exists_compact_mem_nhds q.out⁻¹
    exact ⟨K,hK,mem_interior_iff_mem_nhds.mpr hq⟩
  choose K hK hq using hex
  let U (q : G ⧸ H) := inverseCoset H '' interior (K q)
  have hU (q : G ⧸ H) : IsOpen (U q) := isOpenMap_inverseCoset H _ isOpen_interior
  have hcover : C ⊆ ⋃ q, U q := by
    intro q _
    exact mem_iUnion.mpr ⟨q,q.out⁻¹,hq q,inverseCoset_out_inv H q⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hU hcover
  refine ⟨⋃ q ∈ t, K q,t.finite_toSet.isCompact_biUnion (fun q _ => hK q),?_⟩
  intro q hq'
  obtain ⟨r,hr,hqr⟩ := mem_iUnion₂.mp (ht hq')
  obtain ⟨x,hx,rfl⟩ := hqr
  exact ⟨x,mem_iUnion₂.mpr ⟨r,hr,interior_subset hx⟩,rfl⟩

end TruthMines.Core.MeasureTheory.InverseCoset
