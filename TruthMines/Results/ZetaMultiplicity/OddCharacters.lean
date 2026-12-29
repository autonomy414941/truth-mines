module

public import TruthMines.Results.ZetaMultiplicity.MappedCosets
public import TruthMines.Results.ZetaMultiplicity.ProjectiveDihedral
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.LinearCombination

/-!
# Two permutation-character identities for PSL₂

Translations remove the distinct-eigenvalue terms from the Borel.
For the second identity we use that all elements in the nontrivial
Weyl coset are conjugate to the three involutions in a four group.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F % 4 = 3)
  (f : SL(2,F) → ℤ) (hf : ∀ {g h}, IsConj g h → f g = f h)

include hq hf in
private theorem borel_sum (hn : ∀ g, f (-g) = f g) :
    (∑ g : borel F, f g) - Fintype.card F * ∑ g : torus F, f g =
      2 * ((∑ g : translations F, f g) - Fintype.card F * f 1) := by
  have h : (-1 : Fˣ) ≠ 1 := fun e => signs_ne hq (congrArg Units.val e)
  have he : ∑ b : F, f (upper (-1) b) = ∑ b : F, f (upper 1 b) := by
    refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun b => ?_)
    change f (upper (-1) b) = f (upper 1 (-b))
    rw [← hn (upper 1 (-b)), ← upper_neg, neg_neg]
  rw [← Equiv.sum_comp borelEquiv, ← Equiv.sum_comp translationsEquiv,
    ← Equiv.sum_comp torusEquiv, Fintype.sum_prod_type]
  change (∑ a : Fˣ, ∑ b : F, f (upper a b)) - Fintype.card F * ∑ a : Fˣ, f (upper a 0) =
    2 * ((∑ b : F, f (upper 1 b)) - Fintype.card F * f 1)
  rw [mul_sum, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ (1 : Fˣ)),
    sum_eq_single_of_mem (-1) (mem_erase.mpr ⟨h, mem_univ _⟩)]
  · rw [he, upper_one, upper_neg_one, hn]
    ring
  · intro a ha hne
    simp [fun b => hf (conj_upper a (mem_erase.mp ha).1 hne b)]

include hq hf in
private theorem dihedral_sum :
    (∑ g : dihedral F, f g) = (∑ g : torus F, f g) + Fintype.card Fˣ * f (J F) := by
  have hh (a : Fˣ) : IsConj (J F) (anti a) := by
    have h : (0 : F)^2 + (a : F) * (-↑a⁻¹) = -1 := by simp
    have he : form 0 (a : F) (-↑a⁻¹) h = anti a := by
      apply Subtype.ext
      simp [anti, form]
    rw [← he]
    exact form_conj hq h
  rw [← Equiv.sum_comp dihedralEquiv, ← Equiv.sum_comp torusEquiv, Fintype.sum_sum_type]
  change (∑ a : Fˣ, f (upper a 0)) + (∑ a : Fˣ, f (anti a)) = (∑ a : Fˣ, f (upper a 0)) + _
  simp [fun a => (hf (hh a)).symm]

private theorem sum_lift (x : PSL(2,F)) (H : Subgroup SL(2,F)) [Fintype H] :
    ∑ y : H, (transporters x (proj F y) : ℤ) =
      Nat.card H * (fixed x (H.map (proj F)) : ℤ) := by
  exact_mod_cast sum_transporters_map (proj F) x H

include hq in
theorem borel_relation (x : PSL(2,F)) :
    2 * fixed x ⊥ + Fintype.card Fˣ * fixed x (B F) =
      2 * fixed x (U F) + Fintype.card Fˣ * fixed x (T F) := by
  have he := borel_sum hq (fun y => (transporters x (proj F y) : ℤ))
    (fun {_ _} h => congrArg Nat.cast (transporters_conj x ((proj F).map_isConj h)))
    (fun y => by rw [proj_neg])
  rw [sum_lift, sum_lift, sum_lift, map_one, transporters_one, card_borel,
    card_torus, card_translations] at he
  push_cast at he
  apply_fun (Nat.cast : ℕ → ℤ) using Nat.cast_injective
  push_cast
  apply mul_left_cancel₀ (show (Fintype.card F : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  unfold U B T
  linear_combination he

include hq in
theorem dihedral_relation :
    ∃ V : Subgroup PSL(2,F), ∀ x : PSL(2,F),
      6 * fixed x (D F) + fixed x ⊥ = 3 * fixed x (T F) + 4 * fixed x V := by
  obtain ⟨V, hv⟩ := klein hq
  refine ⟨V, fun x => ?_⟩
  have he := dihedral_sum hq (fun y => (transporters x (proj F y) : ℤ))
    (fun {_ _} h => congrArg Nat.cast (transporters_conj x ((proj F).map_isConj h)))
  rw [sum_lift, sum_lift, card_dihedral, card_torus] at he
  push_cast at he
  have h : 2 * fixed x (D F) = fixed x (T F) + transporters x (proj F (J F)) := by
    apply_fun (Nat.cast : ℕ → ℤ) using Nat.cast_injective
    push_cast
    apply mul_left_cancel₀ (show (Fintype.card Fˣ : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    unfold D T
    linear_combination he
  specialize hv x
  rw [transporters_one] at hv
  omega

end TruthMines.ZetaMultiplicity.Odd
