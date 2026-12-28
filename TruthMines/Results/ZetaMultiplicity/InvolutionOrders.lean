module

public import TruthMines.Results.ZetaMultiplicity.Involutions
public import TruthMines.Results.ZetaMultiplicity.Rigidity
public import TruthMines.Results.ZetaMultiplicity.QuadraticOrders
public import TruthMines.Results.ZetaMultiplicity.FrobeniusOrders
import Mathlib.Tactic.LinearCombination

/-! # Propagating equality of orders via involutions -/

@[expose] public noncomputable section

namespace TruthMines.ZetaMultiplicity.Involutions

private theorem squeeze {m c d t : ℤ} (ht : 0 < t) (hd : d ≤ c) (hc : c ≤ m)
    (he : 2*t*d + m = t*c + (t+1)*m) : d = m := by
  apply le_antisymm (hd.trans hc)
  apply le_of_mul_le_mul_left _ ht
  have hh := mul_le_mul_of_nonneg_left hd ht.le
  linear_combination hh - he

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {U C : Subgroup G} (h : Involutions U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hρ

theorem propagate {s : ℂ} (ha : multiplicity (subfield ρ U) s = multiplicity (subfield ρ ⊥) s)
    (H : Subgroup G) : multiplicity (subfield ρ H) s = multiplicity (subfield ρ ⊥) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let : Fintype G := Fintype.ofFinite _
    apply order_rigidity ρ hρ s _ H
    intro g
    by_cases hg : g = 1
    · exact ⟨⊥, hg, rfl⟩
    obtain ⟨A, D, hgD, had, hcard, he⟩ := h.cover hg
    refine ⟨D, hgD, ?_⟩
    have hu : 0 < (↑(Nat.card U-1) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt h.nontrivial
    apply squeeze hu (quadratic_fixed ρ hρ had hcard s) (fixed_le_top ρ hρ A s)
    have ht := order_identity ρ hρ D ⊥ A U (2*(Nat.card U-1)) 1 (Nat.card U-1) (Nat.card U) he s
    have hq : (↑(Nat.card U-1) : ℤ) + 1 = Nat.card U := by have := h.nontrivial; omega
    rw [hq]
    simp only [multiplicity, ite_eq_left hs] at ha ⊢
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, ha] using ht
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity.Involutions

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    (ρ : G →* Gal(M/ℚ))

omit [Finite G] in
theorem subfield_bot_order : zetaOrder (subfield ρ ⊥) = zetaOrder M := by
  apply zetaOrder_congr
  rw [subfield, Subgroup.map_bot, IntermediateField.fixedField_bot]
  exact (IntermediateField.topEquiv : (⊤ : IntermediateField ℚ M) ≃ₐ[ℚ] M).toRingEquiv

omit [Finite G] in
theorem subfield_bot_multiplicity : multiplicity (subfield ρ ⊥) = multiplicity M := by
  unfold multiplicity
  rw [subfield_bot_order]

end TruthMines.ZetaMultiplicity
