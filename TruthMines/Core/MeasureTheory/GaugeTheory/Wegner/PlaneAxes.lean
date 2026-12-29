module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Coordinate planes of the four-dimensional lattice

The coordinate-plane index and its finite-set description are
independent of a lattice size, gauge group, or measure.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

/-- The six positively oriented coordinate planes. -/
abbrev PlaneAxes := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The unordered axes of a positively oriented coordinate plane. -/
def planeAxesSet (p : PlaneAxes) : Finset (Fin 4) := {p.1.1,p.1.2}

theorem card_planeAxesSet (p : PlaneAxes) : (planeAxesSet p).card = 2 := by
  simp [planeAxesSet,ne_of_lt p.2]

theorem planeAxesSet_injective : Function.Injective planeAxesSet := by
  intro p q h
  have h1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 := by
    have hm : p.1.1 ∈ planeAxesSet q := by rw [← h]; simp [planeAxesSet]
    simpa [planeAxesSet] using hm
  have h2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 := by
    have hm : p.1.2 ∈ planeAxesSet q := by rw [← h]; simp [planeAxesSet]
    simpa [planeAxesSet] using hm
  apply Subtype.ext
  apply Prod.ext
  · rcases h1 with h1|h1
    · exact h1
    · rcases h2 with h2|h2
      · omega
      · omega
  · rcases h2 with h2|h2
    · rcases h1 with h1|h1 <;> omega
    · exact h2

theorem exists_planeAxesSet {I : Finset (Fin 4)} (hI : I.card=2) :
    ∃ p : PlaneAxes, planeAxesSet p=I := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hI
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨⟨(i,j),h⟩,rfl⟩
  · exact ⟨⟨(j,i),h⟩,by ext k; simp [planeAxesSet,or_comm]⟩

theorem card_planeAxes : Fintype.card PlaneAxes = 6 := by decide

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
