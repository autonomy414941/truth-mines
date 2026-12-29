module

public import TruthMines.Results.ZetaMultiplicity.FourDivides
public import TruthMines.Results.ZetaMultiplicity.Certified
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Multiple zeros of the zeta function of a dihedral fixed field

Let a projective special linear group PSL₂(q) act faithfully on a number
field, where q is seven modulo eight. In the fixed field of the split
torus normalizer the weighted lower density of multiple nontrivial
zeros is at least (q−1)/(2q).
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private lemma leading {q a b d m : ℝ} (hq : 1 < q) (hm : 0 < m)
    (ha : q * a = m) (hb : (q - 1) * q * b = 2 * m) (hd : (q - 1) * d = m) :
    (2 * d - a - b) / (2 * d) = (q - 1) / (2 * q) := by
  have hp : 0 < q := by linarith
  have ht : 0 < q - 1 := by linarith
  have ha' : a = m / q := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hb' : b = 2 * m / ((q-1)*q) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hd' : d = m / (q-1) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [ha', hb', hd']
  field_simp
  ring

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

theorem dihedral_certificate :
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      certifiedDensity (subfield ρ (D F)) 2 := by
  have h : Fintype.card F % 4 = 3 := by omega
  have ha := subfield_degree ρ hρ (U F)
  have hb := congrArg (2 * ·) (subfield_degree ρ hρ (B F))
  have hd := subfield_degree ρ hρ (D F)
  rw [card_translations_image] at ha
  rw [← mul_assoc, card_B h] at hb
  rw [card_D h] at hd
  have heq : (Fintype.card F : ℝ) - 1 = Fintype.card Fˣ := by
    rw [Split.card_field]; push_cast; ring
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hq' : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hc := ((((HasMass.zeta (subfield ρ (D F))).mul 2).sub (HasMass.zeta
    (subfield ρ (U F)))).sub (HasMass.zeta (subfield ρ (B F)))).certify
      (subfield ρ (D F)) (n := 2) (k := 2) (by decide)
      (by intro s; push_cast; exact pointwise ρ hρ hq s)
  push_cast at hc
  rwa [leading hq' hm (by exact_mod_cast ha) (by rw [heq]; exact_mod_cast hb)
    (by rw [heq]; exact_mod_cast hd)] at hc

end TruthMines.ZetaMultiplicity.Odd
