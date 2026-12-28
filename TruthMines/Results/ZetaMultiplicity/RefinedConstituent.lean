module

public import TruthMines.Results.ZetaMultiplicity.RefinedOrders
public import TruthMines.Results.ZetaMultiplicity.ToralLoss
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicities of constituents at the refined threshold

Condition on an irreducible representation instead of a zero.
The exceptional term is now a difference of dimensions of invariants.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

namespace Odd

variable {F : Type} [Field F] [Fintype F] [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    {C H : Subgroup PSL(2,F)} {k n : ℕ}

theorem twice_mult (hc : C ≤ T F) (h₂ : 2 * Nat.card C = Nat.card (T F))
    (hq : Fintype.card F % 4 = 1) (i : Irr ℂ PSL(2,F)) :
    2 * (Nat.card (T F) : ℤ) ∣ ((cosetRep (⊥ : Subgroup PSL(2,F))).mult i : ℤ) -
      (cosetRep (U F)).mult i - Nat.card (T F) * (((cosetRep (affine C)).mult i : ℤ) -
        (cosetRep (affine (T F))).mult i) := by
  obtain ⟨V, W, h⟩ := torus_parity hq hc
  have h₁ := mult_identity C (U F) ⊥ (affine C) (Nat.card C) 1 1 (Nat.card C)
    (fun x => by simpa only [one_mul] using affine_relation hc x) i
  have h₂' := mult_identity (T F) (U F) ⊥ (affine (T F)) (Nat.card (T F)) 1 1
    (Nat.card (T F)) (fun x => by simpa only [one_mul] using affine_relation (le_refl (T F)) x) i
  have h₃ := mult_identity V (T F) W C 2 1 2 1 (fun g => by simpa only [one_mul] using h g) i
  simp only [one_mul] at h₁ h₂' h₃
  apply double_divisibility (i := (cosetRep C).mult i) (j := (cosetRep (T F)).mult i)
    (v := (cosetRep V).mult i) (w := (cosetRep W).mult i) (c := Nat.card C)
  · exact_mod_cast h₂
  · exact_mod_cast h₁
  · exact_mod_cast h₂'
  · exact_mod_cast h₃

omit [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)] in
theorem affine_index (hc : C ≤ T F) :
    Nat.card C * (affine C).index = (U F).index := by
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F))
  rw [← mul_assoc, mul_comm _ (Nat.card C), ← affine_card hc, Subgroup.card_mul_index,
    ← card_translations_image, Subgroup.card_mul_index]

theorem ToralPieces.refined_repeated (h : ToralPieces H k) (hk : 1 ≤ k)
    (hq : Fintype.card F % 4 = 1) (ht : Nat.card H * n < 2 * Nat.card (T F))
    (hgap : k * (2 * Nat.card (T F)) - Nat.card H * n + (2 * Nat.card (T F) - Nat.card H * n) <
        (2 * Nat.card (T F) - Nat.card H * n) * Fintype.card F) :
    ∃ i : Irr ℂ PSL(2,F), n + 1 ≤ (cosetRep H).mult i := by
  obtain ⟨C, hc, h₂⟩ := half_torus hq
  let t := Nat.card (T F)
  let d := 2*t - Nat.card H*n
  let b := k*(2*t) - Nat.card H*n
  have he : affine C ≤ affine (T F) := sup_le_sup_right hc _
  by_contra! hne
  have hh : (((cosetRep (⊥ : Subgroup PSL(2,F))).copies d).prod
      ((cosetRep (affine (T F))).copies (d*t))).mult ≤
      (((cosetRep (U F)).copies b).prod ((cosetRep (affine C)).copies (d*t))).mult := by
    intro i
    simp only [mult_prod, mult_copies]
    have hd := twice_mult hc h₂ hq i
    rw [sub_right_comm, ← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_mul] at hd
    have hu := (sub_le_self _ (mul_nonneg (Int.natCast_nonneg t)
      (sub_nonneg.mpr (Int.ofNat_le.mpr (coset_antitone he i))))).trans (h.constituent i)
    have hm := pointwise_loss hk ht (Int.natCast_nonneg _) hd (s := (0 : ℂ))
      (l := fun _ => ((cosetRep H).mult i : ℤ)) hu
    have hz : ¬ (↑(n+1 : ℕ) : ℤ) ≤ (cosetRep H).mult i := by exact_mod_cast not_le.mpr (hne i)
    simp only [large, ite_eq_right hz, mul_zero] at hm
    zify
    dsimp [t, d, b]
    linear_combination hm
  have ha := dim_le_of_mult_le _ _ hh
  simp only [dim_prod, dim_copies, cosetRep, dim_perm, Subgroup.index_bot] at ha
  have hc' : t * (affine C).index = 2 * (U F).index := by
    rw [← affine_index hc, ← mul_assoc, h₂]
  rw [mul_assoc d t, show t * (affine (T F)).index = _ from affine_index (le_refl (T F)),
    mul_assoc d t, hc', ← (U F).card_mul_index, card_translations_image,
    ← mul_assoc, ← mul_assoc d 2] at ha
  have hlt : (b + d) * (U F).index < d * Fintype.card F * (U F).index :=
    Nat.mul_lt_mul_of_pos_right hgap (Nat.pos_of_ne_zero (U F).index_ne_zero_of_finite)
  rw [add_mul] at hlt
  rw [mul_comm d 2, mul_assoc 2] at ha
  omega

theorem Tetrahedral.refined_repeated (h : Tetrahedral H) (hq : Fintype.card F % 12 = 1) :
    ∃ i : Irr ℂ PSL(2,F), Fintype.card F / 12 ≤ (cosetRep H).mult i := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  let n := Fintype.card F / 12 - 1
  have hn : n + 1 = Fintype.card F / 12 := by dsimp [n]; omega
  have hd : 2 * Nat.card (T F) - Nat.card H * n = 12 := by rw [h.card]; omega
  rw [← hn]
  apply h.pieces.refined_repeated (by decide) (by omega) (by omega)
  rw [hd, h.card]
  omega

end Odd
end TruthMines.ZetaMultiplicity
