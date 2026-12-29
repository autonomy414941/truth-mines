module

public import TruthMines.Results.ZetaMultiplicity.Cosets
public import TruthMines.Results.ZetaMultiplicity.SplitTorus

/-! # The regular, Borel, split torus and dihedral permutation characters -/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type*} [Field F] [CharP F 2] [Fintype F]

/-- A relation in the rational representation ring, expressed in fixed-point counts. -/
theorem fixed_relation (x : SL(2, F)) :
    fixed x ⊥ + Fintype.card F * fixed x (borel F) =
      2 * fixed x (dihedral F) + Fintype.card Fˣ * fixed x (torus F) := by
  have hs : ∀ (H : Subgroup SL(2, F)) [Fintype H],
      (∑ y : H, (transporters x y : ℤ)) = Nat.card H * (fixed x H : ℤ) := by
    intro H inst
    exact_mod_cast sum_transporters x H
  have hb : (transporters x 1 : ℤ) = fixed x ⊥ := by
    have h : ((default : (⊥ : Subgroup SL(2, F))) : SL(2, F)) = 1 :=
      (default : (⊥ : Subgroup SL(2, F))).property
    simpa [h] using hs ⊥
  have he := class_sum (fun y => (transporters x y : ℤ))
    (fun {_ _} h => congrArg Nat.cast (transporters_conj x h))
  rw [hs, hs, hs, hb, card_borel, card_torus, card_dihedral] at he
  push_cast at he
  have h : (Fintype.card Fˣ : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply_fun (Nat.cast : ℕ → ℤ) using Nat.cast_injective
  push_cast
  apply mul_left_cancel₀ h
  convert he using 1 <;> ring

end TruthMines.ZetaMultiplicity.Split
