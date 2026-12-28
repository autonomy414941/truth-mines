module

public import TruthMines.Results.ZetaMultiplicity.OddComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A uniform threshold for PSL₂ in odd characteristic

For q at least seven, a positive proportion of the zero mass lies
at zeros of multiplicity at least q−1. For q congruent to one modulo
four, the stronger lower bound 1−2/q holds.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

private theorem main_term {q m t : ℝ} (ht : 0 < t) (hm : 0 < m) (hq : 2*t+1=q) :
    t*(2*(m/(2*t)) - m/q - 3*(m/(t*q)))/(2*m) = (q-5)/(4*q) := by
  subst q
  field_simp
  ring

include hρ

theorem complement_certificate (hq : Fintype.card F % 4 = 3) :
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      certifiedDensity M (Fintype.card F - 1) := by
  let t := Nat.card (T F)
  let m := Module.finrank ℚ M
  have ht : 2*t+1 = Fintype.card F := card_T (by omega)
  have hd : Nat.card (D F) = 2*t := by rw [card_D hq, Fintype.card_units]; omega
  have hb : Nat.card (B F) = t * Fintype.card F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [card_B hq, Fintype.card_units, show Fintype.card F - 1 = 2*t by omega, mul_assoc]
  have hu := HasMass.fixedField ρ hρ
  have hw : HasMass (fun s => if Fintype.card F % 8 = 7 then multiplicity (subfield ρ (D F)) s
      else multiplicity (subfield ρ (T F)) s - multiplicity (subfield ρ (D F)) s)
      ((m : ℝ) / (2*t)) := by
    have hh := hu (D F)
    rw [hd, Nat.cast_mul, Nat.cast_ofNat] at hh
    by_cases h : Fintype.card F % 8 = 7
    · simpa only [ite_eq_left h] using hh
    · simp only [ite_eq_right h]
      convert (hu (T F)).sub hh using 1
      change (m : ℝ)/(2*t) = m / (t : ℝ) - (m : ℝ)/(2*t)
      have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.card_pos (α := T F)
      field_simp
      ring
  have hl := ((((hw.mul 2).sub (hu (U F))).sub ((hu (B F)).mul 3)).mul t).certify
    (subfield ρ ⊥) (by decide : 0 < 2) (n := Fintype.card F - 1)
    (fun s => by push_cast; exact complement_bound ρ hρ hq s)
  have he := subfield_degree ρ hρ ⊥
  rw [Subgroup.card_bot, one_mul] at he
  rw [he, certified_bot ρ hρ, card_translations_image, hb, Nat.cast_mul] at hl
  push_cast at hl
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.card_pos (α := T F)
  have hm : (0 : ℝ) < m := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := M)
  exact le_trans (le_of_eq (main_term ht' hm (by exact_mod_cast ht)).symm) hl

/-- All odd q, with no restriction on the fixed field of the action. -/
theorem certificate_odd (hq : Fintype.card F % 2 = 1) :
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      certifiedDensity M (Fintype.card F - 1) := by
  rcases show Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 by omega with h|h
  · refine le_trans ?_ (regular_certificate h ρ hρ)
    have ht : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
    field_simp
    linarith
  · exact complement_certificate ρ hρ h

end TruthMines.ZetaMultiplicity.Odd
