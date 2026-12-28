module

public import TruthMines.Results.ZetaMultiplicity.Certified
public import TruthMines.Results.ZetaMultiplicity.Counting
public import TruthMines.Results.ZetaMultiplicity.InvolutionOrders
import Mathlib.Tactic.FieldSimp

/-! # The relative order and the loss in a fixed field -/

@[expose] public noncomputable section

namespace TruthMines.ZetaMultiplicity.Involutions

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {U C : Subgroup G} (h : Involutions U) (hc : FrobeniusPair C U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

def relative (ρ : G →* Gal(M/ℚ)) (U C : Subgroup G) (s : ℂ) : ℤ :=
  (multiplicity M s - multiplicity (subfield ρ U) s) / Nat.card C

include hc hρ

theorem relative_mul (s : ℂ) :
    (Nat.card C : ℤ)*relative ρ U C s = multiplicity M s - multiplicity (subfield ρ U) s := by
  apply Int.mul_ediv_cancel'
  rw [← subfield_bot_multiplicity ρ]
  exact hc.divides ρ hρ s

theorem relative_nonneg (s : ℂ) : 0 ≤ relative ρ U C s := by
  have he := fixed_le_top ρ hρ U s
  rw [subfield_bot_multiplicity] at he
  apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < Nat.card C by exact_mod_cast Nat.card_pos)
  rw [relative_mul hc ρ hρ]
  exact sub_nonneg.mpr he

theorem relative_mass : HasMass (relative ρ U C)
    (((Module.finrank ℚ M : ℝ) - Module.finrank ℚ M / (Nat.card U : ℝ)) / Nat.card C) := by
  have ht : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  apply HasMass.of_mul (k := Nat.card C) Nat.card_pos
  simp_rw [relative_mul hc ρ hρ, mul_div_cancel₀ _ ht.ne']
  exact (HasMass.zeta M).sub (HasMass.fixedField ρ hρ U)

include h

theorem relative_zero {s : ℂ} (he : relative ρ U C s = 0) (H : Subgroup G) :
    multiplicity (subfield ρ H) s = multiplicity M s := by
  have hh := relative_mul hc ρ hρ s
  rw [he, mul_zero, eq_comm, sub_eq_zero] at hh
  rw [← subfield_bot_multiplicity ρ] at hh ⊢
  exact h.propagate ρ hρ hh.symm H

theorem fixed_loss (H : Subgroup G) (n : ℕ) :
    1 - Nat.card H * ((n : ℝ) * ((1 - 1 / (Nat.card U : ℝ)) / Nat.card C) + 1 / Nat.card G)
      ≤ certifiedDensity (subfield ρ H) (n+1) := by
  have he := ((relative_mass hc ρ hρ).mul n).add (HasMass.fixedField ρ hρ ⊤)
  have hh := ((HasMass.fixedField ρ hρ H).sub he).certify (subfield ρ H) (k := 1)
    Nat.one_pos (n := n+1) (by
      intro z
      have ha := relative_nonneg hc ρ hρ z
      have hb := multiplicity_nonneg (subfield ρ ⊤) z
      have hu := mul_nonneg (Int.natCast_nonneg n) ha
      rw [large, Nat.cast_one, one_mul]
      split
      · omega
      by_cases hz : relative ρ U C z = 0
      · rw [h.relative_zero hc ρ hρ hz, h.relative_zero hc ρ hρ hz]
        omega
      have hd := mul_le_mul_of_nonneg_left (show 1 ≤ relative ρ U C z by omega)
        (Int.natCast_nonneg n)
      omega)
  have ht : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hu : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
  have hg : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hd : (Module.finrank ℚ (subfield ρ H) : ℝ) = Module.finrank ℚ M / (Nat.card H : ℝ) := by
    rw [eq_div_iff hH.ne', mul_comm, ← Nat.cast_mul, subfield_degree ρ hρ]
  rw [hd, Subgroup.card_top, Nat.cast_one, one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp

end TruthMines.ZetaMultiplicity.Involutions
