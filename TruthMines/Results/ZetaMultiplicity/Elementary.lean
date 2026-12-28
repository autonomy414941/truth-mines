module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveSubgroups
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.FieldSimp

/-! # Elementary matrices and generation of SL₂ -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F] {H : Subgroup SL(2,F)} (hD : dihedral F ≤ H)

theorem det_entries (g : SL(2,F)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (det_fin_two g.val).symm.trans g.property

theorem upper_of_zero {g : SL(2,F)} (h : g 1 0 = 0) : ∃ a : Fˣ, g = upper a (g 0 1) := by
  have he := det_entries g
  rw [h, mul_zero, sub_zero] at he
  let a : Fˣ := ⟨g 0 0, g 1 1, he, (mul_comm ..).trans he⟩
  refine ⟨a, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h

theorem J_mem : J F ∈ dihedral F := by
  refine .inr ⟨1, ?_⟩
  apply Subtype.ext
  simp [J, form, anti]

include hD

theorem diag_mem (a : Fˣ) : upper a 0 ∈ H := hD (.inl ⟨a, rfl⟩)

private theorem full_of_translations (ht : ∀ b : F, upper 1 b ∈ H) : H = ⊤ := by
  have hu (a : Fˣ) (b : F) : upper a b ∈ H := by
    have hh := H.mul_mem (ht (b * a)) (diag_mem hD a)
    simpa [upper_mul, mul_assoc] using hh
  have hz (g : SL(2,F)) (h : g 1 0 = 0) : g ∈ H := by
    obtain ⟨a, he⟩ := upper_of_zero h
    exact he.symm ▸ hu a (g 0 1)
  apply top_unique
  intro g _
  by_cases hc : g 1 0 = 0
  · exact hz g hc
  let t := -(g 0 0) / g 1 0
  have hh : (J F * upper 1 t * g) 1 0 = 0 := by
    change ((J F).val * (upper 1 t).val * g.val) 1 0 = 0
    simp [J, form, upper, Matrix.mul_apply, Fin.sum_univ_two, t]
    field_simp
    ring
  exact (H.mul_mem_cancel_left (H.mul_mem (hD J_mem) (ht t))).mp (hz _ hh)

end TruthMines.ZetaMultiplicity.Odd
