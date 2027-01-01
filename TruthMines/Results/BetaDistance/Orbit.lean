module

public import TruthMines.Results.BetaDistance.Matching
public import TruthMines.Results.BetaDistance.Descent

/-!
# A repeated orbit state with the same label

The choice of label can depend on the entire sequence. Its range
must be finite.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

theorem orbit_pair {K : IntermediateField ℚ ℂ} [NumberField K]
    {α : K} {f : ℤ → K} {d : ℕ → ℤ} {y : ℕ → ℂ}
    {E : IntermediateField qbar ℂ} (hE : ProductField E)
    (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite)
    (hy : ∀ i, y i = algebraMap K ℂ (f (d i)) + algebraMap K ℂ α * y (i+1))
    (hb : ∃ D : ℝ, ∀ i, ‖y i‖ ≤ D) (hz : IsAlgebraic E (y 0))
    {F : Type} [Fintype F] (a : ℕ → F) {B : ℕ} {C : ℝ}
    (h : ¬ ∀ᶠ N in atTop, ∀ w, PrefixBound w N B → C * log N < (distance d w N : ℝ)) :
    ∃ i j, i < j ∧ a i = a j ∧ y i = y j := by
  obtain ⟨s,⟨H⟩⟩ := sample h
  have he := sum_orbit hα hd hy hb
  have hm := H.definedOver hd ha hα (f := f) hE (he.symm ▸ hz)
  let Z : K := ⟨_,hm⟩
  have hZ : series α f d = algebraMap K ℂ Z := rfl
  have hr := orbit_map ha hy (hZ.symm.trans he)
  obtain ⟨L,hL⟩ := H.matches hd a
  obtain ⟨i,j,hij,he,hr'⟩ := HasPrefixes.matching (R := fun i j => a i = a j)
    ha hα hd (H.prefixes hd ha (contracting_pow hα) f) hZ hL
  exact ⟨i,j,hij,he,by rw [← hr i,← hr j,hr']⟩

end TruthMines.BetaDistance
