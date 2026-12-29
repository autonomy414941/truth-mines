module

public import TruthMines.Results.ZetaMultiplicity.CharacterWeights
public import TruthMines.Results.ZetaMultiplicity.MassAlgebra
import Mathlib.Tactic.FieldSimp

/-!
# Counting zeros detected by a set of linear characters

Let H be a subgroup of automorphisms of a number field M. A finite
set of linear characters of H closed under replacing a character
by another generator of the same cyclic group has total leading
coefficient equal to its size times [M:ℚ]/|H|. This follows by
orthogonality and inversion over the subgroups of the character group.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G H X M : Type} [Group G] [Group H] [Group X] [Field M] [NumberField M]

variable [Fintype H] [Fintype X] [Finite G] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (v : ℂ → G → qbar) (hv : ∀ s, Local ρ s (v s))

include hρ hv in
theorem character_mass (i : H →* G) (hi : Function.Injective i)
    (φ : X →* Dual H) (S : Finset X)
    (hs : ∀ x ∈ S, ∀ y, Subgroup.zpowers y = Subgroup.zpowers x → y ∈ S) :
    HasMass (fun s => ∑ x ∈ S, weight (v s ∘ i) (φ x))
      ((S.card : ℝ) * (Module.finrank ℚ M / (Nat.card H : ℝ))) := by
  apply HasMass.of_subgroups (fun x s => weight (v s ∘ i) (φ x)) _ S hs
  intro D
  let ψ := φ.comp D.subtype
  have h := (HasMass.fixedField ρ hρ ((common ψ).map i)).mul (Nat.card D * Nat.card (common ψ))
  apply HasMass.of_mul (Nat.card_pos (α := H))
  rw [show (fun s => (Nat.card H : ℤ) * ∑ x : D, weight (v s ∘ i) (φ x)) = _
    from funext (fun s => (hv s).weight_sum hi ψ)]
  convert h using 1
  rw [Subgroup.card_map_of_injective hi, Nat.cast_mul]
  have hc : (0 : ℝ) < Nat.card (common ψ) := by exact_mod_cast Nat.card_pos
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  field_simp

end TruthMines.ZetaMultiplicity.Heilbronn
