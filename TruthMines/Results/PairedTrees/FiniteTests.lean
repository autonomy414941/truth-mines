module

public import TruthMines.Results.PairedTrees.Collision
public import TruthMines.Results.PairedTrees.Obstruction
public import TruthMines.Results.PairedTrees.Profiles

/-! A uniform finite obstruction to the simultaneous-component
construction of characteristic-zero zero divisors. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable {B : Type} {S : T → Type} [Fintype B] [∀ t, Fintype (S t)]
variable (a : Model A P) (b : Model B S)

/-- The finite list is independent of the complex coefficients. It has
one entry per pair of root types and one per pair of ports of a generator.
Even a rule allowed to see the entire tree cannot balance all of them. -/
theorem finite_tests (ha : a.WordDecay) (hb : b.WordDecay) :
    ∃ F : Tests A B P S → Profile A B,
      (∀ k, ComponentSum a b atom (F k)) ∧
      ∀ α : A → ℂ, ∀ β : B → ℂ, α ≠ 0 → β ≠ 0 → ∃ k, test α β (F k) ≠ 0 := by
  choose c hc using complete_ports a b atom ha.decay hb.decay
  let C : Blocks P S (Profile A B) := fun s => Matrix.of (c s)
  refine ⟨suite a b C, suite_allowed a b C hc, ?_⟩
  intro α β hα hβ
  by_contra! h
  obtain ⟨hs, he⟩ := flow_of_balance a b C α β h
  exact no_flow a b ha.decay hb.decay α β hα hβ _ hs he

end TruthMines.Results.PairedTrees
