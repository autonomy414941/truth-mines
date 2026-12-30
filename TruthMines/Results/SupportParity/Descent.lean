module

public import TruthMines.Results.SupportParity.Statement
import TruthMines.Results.SupportParity.Forms
import TruthMines.Results.SupportParity.Factor

/-! Pure descent, exceptional detection and the two rank inequalities. -/

public section

namespace TruthMines.Results.SupportParity

open LinearMap Module

variable {w c : ℕ} {X Z T D Y B S : Type*}
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
variable [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
variable [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
variable [AddCommGroup S] [Module ℝ S]

namespace Square

variable {G : Gysin w c X Z T D} (E : Square G Y B S)

theorem lift_injective : Function.Injective E.lift := by
  intro x y h
  apply G.push_injective
  rw [← E.push_lift, ← E.push_lift, h]

theorem edge_kernel : E.edge.ker = E.lift.range := by
  apply Submodule.ext
  intro y
  rw [LinearMap.mem_ker]
  change E.base.range.mkQ (E.restrict y) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, E.descent]

theorem primitive_kernel (P : Projection G) (hc : Odd c) :
    E.edge.ker ≤ (E.imageMap P).ker := by
  rw [E.edge_kernel]
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker]
  change P.proj (E.direct (E.lift z)) = 0
  rw [E.push_lift, G.odd_project P hc]

theorem split_factor (P : Projection G) (hc : Odd c) :
    ∃! f : E.edge.range →ₗ[ℝ] (E.imageMap P).range,
      f.comp E.edge.rangeRestrict = (E.imageMap P).rangeRestrict ∧
      ∃ s : (E.imageMap P).range →ₗ[ℝ] E.edge.range, f.comp s = LinearMap.id :=
  factor_unique E.edge (E.imageMap P) (E.primitive_kernel P hc)

theorem detect_section (P : Projection G) (hc : Odd c)
    (s : (E.imageMap P).range →ₗ[ℝ] Y)
    (hs : (E.imageMap P).rangeRestrict.comp s = LinearMap.id) :
    Function.Injective (E.edge.comp s) :=
  section_injective E.edge (E.imageMap P) (E.primitive_kernel P hc) s hs

theorem resolution_bound (P : Projection G) (hc : Odd c) [Module.Finite ℝ Y] :
    finrank ℝ (E.imageMap P).range + finrank ℝ Z ≤ finrank ℝ Y := by
  have hk := Submodule.finrank_mono (E.primitive_kernel P hc)
  rw [E.edge_kernel, LinearMap.finrank_range_of_inj E.lift_injective] at hk
  exact (Nat.add_le_add_left hk _).trans_eq
    (E.imageMap P).finrank_range_add_finrank_ker

theorem exceptional_bound (P : Projection G) (hc : Odd c) [Module.Finite ℝ B] :
    finrank ℝ (E.imageMap P).range + finrank ℝ E.base.range ≤ finrank ℝ B := by
  obtain ⟨s, hs⟩ := (E.imageMap P).rangeRestrict.exists_rightInverse_of_surjective
    (E.imageMap P).range_rangeRestrict
  have h := LinearMap.finrank_le_finrank_of_injective (E.detect_section P hc s hs)
  exact (Nat.add_le_add_right h _).trans_eq E.base.range.finrank_quotient_add_finrank

end Square


end TruthMines.Results.SupportParity
