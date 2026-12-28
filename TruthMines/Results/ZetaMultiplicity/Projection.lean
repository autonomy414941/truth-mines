module

public import TruthMines.Results.ZetaMultiplicity.Klein
import Mathlib.GroupTheory.Index

/-! # The projective quotient on subgroups containing both signs -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

theorem proj_ker {x : SL(2, F)} : x ∈ (proj F).ker ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    change x ∈ (QuotientGroup.mk' (Subgroup.center SL(2,F))).ker at h
    rw [QuotientGroup.ker_mk', SpecialLinearGroup.mem_center_iff] at h
    obtain ⟨r, hr, he⟩ := h
    rw [Fintype.card_fin] at hr
    rcases eq_or_eq_neg_of_sq_eq_sq r 1 (by rwa [one_pow]) with rfl | rfl
    · exact .inl (Subtype.ext (by rw [← he]; simp))
    · exact .inr (Subtype.ext (by rw [← he, map_neg, map_one]; rfl))
  · rintro (rfl | rfl)
    · exact (proj F).ker.one_mem
    · exact proj_neg_one

theorem proj_card_double (hq : (-1 : F) ≠ 1)
    (H : Subgroup SL(2,F)) (hn : -1 ∈ H) :
    2 * Nat.card (H.map (proj F)) = Nat.card H := by
  have hne : (-1 : SL(2, F)) ≠ 1 := by
    intro he
    have := congrArg (fun x : SL(2, F) => x 0 0) he
    exact hq (by simpa using this)
  have hk : (proj F).ker ≤ H := by
    intro x hx
    rcases proj_ker.mp hx with rfl | rfl
    · exact H.one_mem
    · exact hn
  let e : Bool ≃ (proj F).ker := Equiv.ofBijective
    (fun b => if b then ⟨1, (proj F).ker.one_mem⟩ else ⟨-1, proj_neg_one⟩) (by
      constructor
      · intro a b h
        replace h := congrArg Subtype.val h
        cases a <;> cases b <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim
      · rintro ⟨x, hx⟩
        rcases proj_ker.mp hx with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩)
  have he := Subgroup.card_ker_mul_card_of_surjective ((proj F).subgroupMap_surjective H)
  rwa [Subgroup.ker_subgroupMap, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv,
    ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool] at he

end TruthMines.ZetaMultiplicity.Odd
