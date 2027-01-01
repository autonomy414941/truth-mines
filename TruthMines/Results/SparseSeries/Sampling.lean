module

public import TruthMines.Results.SparseSeries.Estimates
public import TruthMines.Results.MahlerPeriods.LogErrorsField
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ProductField

/-!
# A field admitting simultaneous sampling

A number qualifies if its representation needs only a bounded
density of positions for a list of logarithmic size. The list may
change completely with the horizon.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)
open scoped Classical Topology

def Admits (z : ℂ) : Prop :=
  ∃ (P : ℕ → Finset ℕ) (d : ℕ → ℕ) (R : ℝ), 0 ≤ R ∧
    (∀ᶠ t : ℕ in atTop, (#(P t) : ℝ) ≤ R * t) ∧
    ∀ [Sampling] {T : ℕ → ℕ} {M : ℝ}, Window P d T M → z ∈ actionField

def windowField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | Admits z}

theorem Admits.mem {z : ℂ} (h : Admits z) : z ∈ windowField :=
  IntermediateField.subset_adjoin qbar {z | Admits z} h

theorem windowField_of_all {A : IntermediateField qbar ℂ} (h : ∀ [Sampling], A ≤ actionField) :
    A ≤ windowField := by
  intro z hz
  apply Admits.mem
  exact ⟨fun _ => ∅, id, 0, le_rfl, Eventually.of_forall (by simp), by intros; exact h hz⟩

private theorem finite_actions (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ {z | Admits z}) :
    ∃ _ : Sampling, ∀ z ∈ s, z ∈ actionField := by
  have hh (i : s) : Admits (i : ℂ) := hs i.property
  unfold Admits at hh
  choose P d R hR hP h using hh
  obtain ⟨σ,T,M,hw⟩ := common_windows P d R hR hP
  exact ⟨σ, fun z hz => h ⟨z,hz⟩ (hw ⟨z,hz⟩)⟩

theorem disjoint_of_le {A E : IntermediateField qbar ℂ} (h : A ≤ windowField)
    (hE : ProductField E) : A.acl.LinearDisjoint E.acl := by
  apply hE.actions_disjoint
  intro I _ x hx
  exact sampling_adjoin (@actionField) finite_actions x (fun i => h (hx i))

end TruthMines.SparseSeries
