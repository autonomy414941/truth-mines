module

public import TruthMines.Results.ZetaMultiplicity.FixedAction
public import TruthMines.Results.ZetaMultiplicity.Orders
import all TruthMines.Results.ZetaMultiplicity.FixedAction
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-! # Monotonicity of zeta orders in a quadratic extension -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

theorem quadratic_fixed {G : Type} [Group G] [Finite G] (ρ : G →* Gal(M/ℚ))
    (hρ : Function.Injective ρ) {I J : Subgroup G} (hle : I ≤ J)
    (hc : 2 * Nat.card I = Nat.card J) (s : ℂ) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ I) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, h⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := h I
    obtain ⟨E, iE, eE, hE, zE⟩ := h J
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono hle
    have h' : (GKrel E L).index = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := E))
      rw [index_degree e, ← index_degree eL, ← index_degree eE, hL, hE,
        Subgroup.index_comap_of_surjective _ hπ, Subgroup.index_comap_of_surjective _ hπ]
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := I))
      rw [← mul_assoc, Subgroup.card_mul_index, ← mul_assoc (Nat.card I) 2,
        mul_comm _ 2, hc, ← mul_assoc, Subgroup.card_mul_index]
    simp only [multiplicity, ite_eq_left hs, ← zL, ← zE]
    exact quadratic e h' (fun he => by simpa [he] using hs.2)
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity
