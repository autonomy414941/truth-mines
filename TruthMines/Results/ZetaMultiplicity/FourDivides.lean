module

public import TruthMines.Results.ZetaMultiplicity.FixedAction
public import TruthMines.Results.ZetaMultiplicity.OddCharacters
public import TruthMines.Results.ZetaMultiplicity.HeightCount
import Mathlib.Tactic.LinearCombination

/-!
# An integral restriction on the zeta orders of three subfields

For q congruent to seven modulo eight the order at a zero of the
dihedral fixed field, doubled, is congruent modulo four to the sum
of the orders for the translation and Borel fixed fields. In
particular, a simple zero requires at least two units in that sum.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem residue {n : ℕ} (hn : n % 8 = 6) {a b c d m v : ℤ}
    (h₁ : 2*m + n*b = 2*a + n*c) (h₂ : 6*d + m = 3*c + 4*v) :
    4 ∣ 2*d - a - b := by
  let k := (↑(n / 8) : ℤ)
  have he : (n : ℤ) = 8*k + 6 := by omega
  rw [he] at h₁
  have hh : 6*(2*d - a - b) = 8*(v - a - k*(c-b)) := by linear_combination 2*h₂ - h₁
  omega

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

/-- An order congruence valid on the entire complex plane, even at the pole. -/
theorem four_divides (s : ℂ) :
    4 ∣ 2 * zetaOrder (subfield ρ (D F)) s - zetaOrder (subfield ρ (U F)) s -
      zetaOrder (subfield ρ (B F)) s := by
  have h : Fintype.card F % 4 = 3 := by omega
  obtain ⟨V, hV⟩ := dihedral_relation h
  have h₁ := order_identity ρ hρ ⊥ (B F) (U F) (T F) 2 (Fintype.card Fˣ) 2
    (Fintype.card Fˣ) (borel_relation h) s
  have h₂ := order_identity ρ hρ (D F) ⊥ (T F) V 6 1 3 4
    (fun g => by simpa only [one_mul] using hV g) s
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂
  exact residue (by rw [Fintype.card_units]; omega) h₁ h₂

theorem pointwise (s : ℂ) :
    2 * multiplicity (subfield ρ (D F)) s - multiplicity (subfield ρ (U F)) s -
      multiplicity (subfield ρ (B F)) s ≤ 2 * large 2 (multiplicity (subfield ρ (D F))) s := by
  have he : 4 ∣ 2 * multiplicity (subfield ρ (D F)) s - multiplicity (subfield ρ (U F)) s -
      multiplicity (subfield ρ (B F)) s := by
    by_cases hz : 0 < s.re ∧ s.re < 1
    · simpa only [multiplicity, ite_eq_left hz] using four_divides ρ hρ hq s
    · simp [multiplicity, hz]
  have ha := multiplicity_nonneg (subfield ρ (U F)) s
  have hb := multiplicity_nonneg (subfield ρ (B F)) s
  unfold large
  split <;> omega

end TruthMines.ZetaMultiplicity.Odd
