module

public import TruthMines.Results.ComplexityRankCorners.Statement

/-!
# Corners of C⋆-algebras

Helper lemmas and the inclusion star homomorphism for corners `p A p`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A] {p : A}

namespace Corner

variable {hp : IsStarProjection p}

theorem val_injective : Function.Injective (val hp) := Subtype.val_injective

theorem mem_iff {a : A} : a ∈ Set.range (val hp) ↔ p * a = a ∧ a * p = a := by
  rw [← Subsemigroup.mem_corner_iff hp.isIdempotentElem]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩

theorem range_val : Set.range (val hp) = {a | ∃ b, a = p * b * p} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := x.2
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨⟨p * b * p, b, rfl⟩, rfl⟩

theorem val_mul_left (x : Corner hp) : p * x.val = x.val := (mem_iff.1 ⟨x, rfl⟩).1
theorem val_mul_right (x : Corner hp) : x.val * p = x.val := (mem_iff.1 ⟨x, rfl⟩).2

theorem isometry_val : Isometry (val hp) := AddMonoidHomClass.isometry_of_norm (valHom hp) fun _ => rfl

variable (hp) in
/-- The inclusion of the corner as a star homomorphism. -/
def incl : Corner hp →⋆ₙₐ[ℂ] A where
  toFun := val hp
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem incl_injective : Function.Injective (incl hp) := val_injective

theorem mem_range_incl (a : A) : incl hp 1 * a * incl hp 1 ∈ Set.range (incl hp) := by
  change p * a * p ∈ Set.range (val hp)
  rw [range_val]
  exact ⟨a, rfl⟩

end Corner

end TruthMines.Results.ComplexityRankCorners
