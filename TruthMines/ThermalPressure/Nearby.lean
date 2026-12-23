module

public import TruthMines.ThermalPressure.Iterate

/-!
# A bound on the overlap of expanded plaquette supports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

private def meet (s t : Finset (Edge L)) : Prop := ∃ e ∈ s, e ∈ t

private theorem shell_swap {s t : Finset (Edge L)} (h : meet (shell s) t) :
    meet s (shell t) := by
  obtain ⟨e,he,he'⟩ := h
  rcases Finset.mem_union.mp he with h|h
  · exact ⟨e,h,Finset.mem_union_left _ he'⟩
  obtain ⟨f,hf,hf'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,hi,hi'⟩ := (mem_touched _ _).mp hf
  have ht : f ∈ touched t := (mem_touched _ _).mpr ⟨e,he',hf'⟩
  exact ⟨i,hi,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,ht,hi'⟩)⟩

private theorem iterate_swap (n : ℕ) {s t : Finset (Edge L)}
    (h : meet ((shell^[n]) s) t) : meet s ((shell^[n]) t) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply]
    exact ih (shell_swap h)

private theorem iterate_grows (n : ℕ) (s : Finset (Edge L)) :
    s ⊆ (shell^[n]) s := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans Finset.subset_union_left

private theorem iterate_card (n : ℕ) (s : Finset (Edge L)) :
    ((shell^[n]) s).card ≤ s.card * 321^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact (shell_card _).trans (Nat.mul_le_mul_right _ ih)

/-- All faces whose enlarged supports can meet the given one. -/
def nearby (k : ℕ) (f : Face L) : Finset (Face L) :=
  touched (region k (region k (sides f)))

def neighbors (k : ℕ) : ℕ := 4 * 321^(k+1) * 321^(k+1) * 80

theorem nearby_card (k : ℕ) (f : Face L) : (nearby k f).card ≤ neighbors k := by
  apply (touched_card _).trans
  apply Nat.mul_le_mul_right
  apply (iterate_card (k+1) _).trans
  apply Nat.mul_le_mul_right
  exact (iterate_card (k+1) _).trans (Nat.mul_le_mul_right _ (sides_card f))

theorem nearby_self (k : ℕ) (f : Face L) : f ∈ nearby k f := by
  have h : first f ∈ sides f := by simp [sides]
  exact (mem_touched _ _).mpr ⟨first f, iterate_grows (k+1) _ (iterate_grows (k+1) _ h), h⟩

theorem nearby_disjoint (k : ℕ) {f g : Face L} (h : g ∉ nearby k f) :
    Disjoint (region k (sides f)) (region k (sides g)) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have h0 : meet (region k (sides g)) (region k (sides f)) := ⟨e,he',he⟩
  obtain ⟨i,hi,hi'⟩ := iterate_swap (k+1) h0
  exact h ((mem_touched _ _).mpr ⟨i, hi', hi⟩)

end TruthMines.ThermalPressure
