module

public import TruthMines.Results.ZetaMultiplicity.Tetrahedron
public import TruthMines.Results.ZetaMultiplicity.ToralPieces

/-! # The three subgroups of order two and four subgroups of order three -/

@[expose] public noncomputable section

open Finset Subgroup Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F] {x y r : PSL(2,F)}

theorem Frame.toral (h : Frame x y r) (hy : y ∈ T F) {w : PSL(2,F)}
    (hw : w ∈ T F) (hr : IsConj r w) :
    ToralPieces (tetra x y r) 7 := by
  let e : (Fin 3 ⊕ Fin 4) ≃ Fin 7 := finSumFinEquiv
  let C : (Fin 3 ⊕ Fin 4) → Subgroup PSL(2,F) :=
    Sum.elim (fun _ => zpowers y) (fun _ => zpowers w)
  refine ⟨C ∘ e.symm, ?_, ?_⟩
  · intro i
    change C (e.symm i) ≤ T F
    rcases e.symm i with i | i
    · exact zpowers_le.mpr hy
    · exact zpowers_le.mpr hw
  intro g
  have hh : IsConj x y := ⟨toUnits r, h.first⟩
  have hy2 : orderOf y = 2 := orderOf_eq_prime (by rw [sq, h.rotate.1])
    (fun he => h.nontrivial (isConj_one_left.mp (he ▸ hh)))
  have hw3 : orderOf w = 3 := by
    apply orderOf_eq_prime
    · have he := hr.pow 3
      rwa [h.cube, isConj_one_right] at he
    · intro he
      have h1 := isConj_one_left.mp (he ▸ hr)
      have := h.order
      simp [h1] at this
  have h₂ := sum_transporters g (zpowers y)
  have h₃ := sum_transporters g (zpowers w)
  rw [cyclic_sum hy2 (transporters g), Fin.sum_univ_two] at h₂
  rw [cyclic_sum hw3 (transporters g), Fin.sum_univ_three] at h₃
  change transporters g (y^0) + transporters g (y^1) = _ at h₂
  change transporters g (w^0) + transporters g (w^1) + transporters g (w^2) = _ at h₃
  rw [pow_one, pow_zero] at h₂
  rw [pow_one, pow_zero, ← transporters_conj g hr, ← transporters_conj g (hr.pow 2)] at h₃
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, C, Sum.elim_inl, Sum.elim_inr,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h.class_sum.1, h.class_sum.2, ← h₂, ← h₃, transporters_one]
  ring

end TruthMines.ZetaMultiplicity.Odd
