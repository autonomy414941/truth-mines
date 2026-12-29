module

public import TruthMines.Results.ZetaMultiplicity.Cosets

/-!
# Permutation characters of image subgroups

One may average the transporter counts over a subgroup upstairs,
even if it does not contain the kernel. We count the same sum twice
by translating through the image.
-/

@[expose] public noncomputable section

open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G Γ : Type*} [Group G] [Group Γ]

theorem sum_transporters_map [Finite G] (π : Γ →* G) (x : G)
    (H : Subgroup Γ) [Fintype H] :
    ∑ y : H, transporters x (π y) = Nat.card H * fixed x (H.map π) := by
  let : Fintype (H.map π) := Fintype.ofFinite _
  let f (z : H.map π) := transporters x z.val
  let p := π.subgroupMap H
  have ha (u : H) : ∑ v : H.map π, f (p u * v) = Nat.card (H.map π) * fixed x (H.map π) :=
    (Equiv.sum_comp (Equiv.mulLeft (p u)) f).trans (sum_transporters x (H.map π))
  have hb (v : H.map π) : ∑ u : H, f (p u * v) = ∑ y : H, transporters x (π y) := by
    obtain ⟨w, rfl⟩ := π.subgroupMap_surjective H v
    change ∑ u : H, f (p u * p w) = ∑ u : H, f (p u)
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight w) (f ∘ p)
  have he := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u v => f (p u * v))
  simp only [ha, hb, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(H.map π)))
  exact he.symm.trans (mul_left_comm _ _ _)

end TruthMines.ZetaMultiplicity
