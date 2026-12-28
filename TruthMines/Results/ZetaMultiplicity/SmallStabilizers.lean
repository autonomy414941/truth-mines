module

public import TruthMines.Results.ZetaMultiplicity.InvolutionModel
public import TruthMines.Results.ZetaMultiplicity.EvenFrobenius
public import TruthMines.Results.ZetaMultiplicity.RankTwo
import Mathlib.Tactic.FieldSimp

/-! # The normalized multiplicity bound in characteristic two -/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]

section
variable (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [CharP F 2] in
private theorem normalized (n : ℕ) :
    (n : ℝ) * ((1 - 1 / (Nat.card (Odd.translations F) : ℝ)) / Nat.card (torus F)) +
      1 / Nat.card SL(2,F) =
      (n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F) := by
  rw [card_torus, Odd.card_translations, card_field F]
  have hu : (0 : ℝ) < Fintype.card Fˣ := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  ring

include hρ

theorem fixed_certificate (H : Subgroup SL(2,F)) (n : ℕ) :
    1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) ≤
      certifiedDensity (subfield ρ H) (n+1) := by
  rw [← normalized]
  exact involutions.fixed_loss frobenius ρ hρ H n

end

variable {H : Subgroup SL(2,F)} {n : ℕ}

omit [CharP F 2] in
theorem fixed_gap (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    n * (Fintype.card Fˣ * (Fintype.card F+1)) + 1 < H.index := by
  let B := Fintype.card Fˣ * (Fintype.card F+1)
  have he : Nat.card SL(2,F) = Fintype.card F * B := by
    rw [card_SL₂, ← Fintype.card_units, mul_assoc]
  have hl : Nat.card H < B := by
    have hu : 0 < Fintype.card Fˣ := Fintype.card_pos
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn)
      (h.trans_le (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hu)))
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.card H)
  rw [H.card_mul_index, he]
  calc
    _ = n * Nat.card H * B + Nat.card H := by unfold B; ring
    _ < n * Nat.card H * B + B := Nat.add_lt_add_left hl _
    _ = (n * Nat.card H + 1) * B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

omit [CharP F 2] in
theorem fixed_positive (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    0 < 1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) := by
  have he := Nat.mul_lt_mul_of_pos_left (fixed_gap hn h) (Nat.card_pos (α := H))
  rw [H.card_mul_index] at he
  have hg : (0 : ℝ) < Nat.card SL(2,F) := by exact_mod_cast Nat.card_pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : (Nat.card SL(2,F) : ℝ) =
      Fintype.card F * ((Fintype.card Fˣ : ℝ) * (Fintype.card F+1)) := by
    rw [card_SL₂, ← Fintype.card_units, mul_assoc]; push_cast; rfl
  have hd : (Nat.card SL(2,F) : ℝ) / Fintype.card F =
      (Fintype.card Fˣ : ℝ) * (Fintype.card F+1) := by
    rw [hs, mul_div_cancel_left₀ _ hq.ne']
  rw [sub_pos]
  apply (mul_lt_mul_iff_left₀ hg).mp
  rw [one_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hg.ne', div_mul_eq_mul_div,
    mul_div_assoc, hd]
  exact_mod_cast he

theorem fixed_positive_certificate (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    0 < certifiedDensity (subfield ρ H) (n+1) :=
  (fixed_positive hn h).trans_le (fixed_certificate ρ hρ H n)

end TruthMines.ZetaMultiplicity.Split
