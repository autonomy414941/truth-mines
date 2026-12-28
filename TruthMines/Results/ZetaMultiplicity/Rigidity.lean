module

public import TruthMines.Results.ZetaMultiplicity.Saturation
import all TruthMines.Results.ZetaMultiplicity.FixedAction
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-!
# Rigidity from a cover by subgroups

If every element is in some subgroup whose fixed field already
attains the full zeta order, then every fixed field attains it.
Containment in the union is essential. Generation alone would not
justify the step for a virtual character.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

open Heilbronn

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]

theorem order_rigidity (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (s : ℂ)
    (h : ∀ g : G, ∃ H : Subgroup G, g ∈ H ∧
      multiplicity (subfield ρ H) s = multiplicity (subfield ρ ⊥) s) (I : Subgroup G) :
    multiplicity (subfield ρ I) s = multiplicity (subfield ρ ⊥) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := he ⊥
    have hk : GKrel K L = π.ker := hL
    let := normal π hk
    have hc : ∀ x : GK K, theta K L s x = (zetaOrder L s : qbar) := by
      intro x
      obtain ⟨H, hg, hz⟩ := h (π x)
      obtain ⟨E, iE, eE, hE, zE⟩ := he H
      have e : E ≤ L := by
        apply (GKrel_le_iff eL).mp
        rw [hL, hE]
        exact Subgroup.comap_mono bot_le
      obtain ⟨f, hf, hker⟩ := quotient_ker π hπ (L := L) hL eE hE
      let := normal f hker
      have hx : x ∈ GKrel K E := by rw [hE]; exact hg
      let y : GK E := ⟨x.val, hx⟩
      change theta K L s (inclusion_GK eE y) = _
      rw [restriction eE e]
      simp only [multiplicity, ite_eq_left hs, ← zE, ← zL] at hz
      exact saturated e f hf hker (fun h => by simpa [h] using hs.2) hz y
    obtain ⟨E, iE, eE, hE, zE⟩ := he I
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono bot_le
    obtain ⟨f, _, hker⟩ := quotient_ker π hπ (L := L) hL eE hE
    let := normal f hker
    simp only [multiplicity, ite_eq_left hs, ← zE, ← zL]
    exact order_eq (fun x => by rw [← restriction eE e]; exact hc _)
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity
