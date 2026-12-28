module

public import TruthMines.Results.ZetaMultiplicity.ToralLoss
public import TruthMines.Results.ZetaMultiplicity.RefinedOrders
public import TruthMines.Results.ZetaMultiplicity.Certified
import Mathlib.Tactic.FieldSimp

/-!
# Doubling the toral threshold

The quadratic exception has total mass 1/q of the regular zero count
after multiplication by the torus order. Removing it doubles the
modulus governing the remaining loss of multiplicity.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem leading {q t c d b m : ℝ} (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hm : 0 < m) (he : 2*c = t) :
    (d*(m - t*(m/(c*q) - m/(t*q))) - b*(m/q))/(d*m) = 1 - (b+d)/(d*q) := by
  rw [← he]
  field_simp
  ring

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  {H : Subgroup PSL(2,F)} {k n : ℕ}

theorem ToralPieces.refined (h : ToralPieces H k) (hk : 1 ≤ k)
    (hq : Fintype.card F % 4 = 1) (ht : Nat.card H * n < 2 * Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    let d := 2 * Nat.card (T F) - Nat.card H * n
    let b := k * (2 * Nat.card (T F)) - Nat.card H * n
    1 - ((b : ℝ) + d) / (d * (Fintype.card F : ℝ)) ≤
      certifiedDensity (subfield ρ H) (n+1) := by
  intro d b
  let t := Nat.card (T F)
  obtain ⟨C, hc, h₂⟩ := half_torus hq
  have hd : 0 < d := Nat.sub_pos_of_lt ht
  have hu := HasMass.fixedField ρ hρ
  have hm := (((hu ⊥).sub (((hu (affine C)).sub (hu (affine (T F)))).mul t)).mul d).sub
    ((hu (U F)).mul b)
  have hh := hm.certify (subfield ρ H) (Nat.mul_pos hd Nat.card_pos) (n := n+1) (fun s => by
    rw [Nat.cast_mul]
    apply pointwise_loss hk ht (multiplicity_nonneg _ _)
    · rw [Nat.cast_mul, Nat.cast_ofNat, sub_right_comm]
      exact twice_torus hc h₂ ρ hρ hq s
    · exact (sub_le_self _ (mul_nonneg (Int.natCast_nonneg _)
        (sub_nonneg.mpr (affine_quadratic hc h₂ ρ hρ s)))).trans (h.orders ρ hρ s))
  rw [Subgroup.card_bot, Nat.cast_one, div_one, affine_card hc, affine_card (le_refl _),
    card_translations_image, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    mul_assoc (d : ℝ), ← Nat.cast_mul (Nat.card H), subfield_degree ρ hρ H] at hh
  have hq' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hc' : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hm' : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  exact le_trans (le_of_eq (leading hq' hc' (by exact_mod_cast hd) hm'
    (by exact_mod_cast h₂ : (2 : ℝ) * Nat.card C = (t : ℝ))).symm) hh

end TruthMines.ZetaMultiplicity.Odd
