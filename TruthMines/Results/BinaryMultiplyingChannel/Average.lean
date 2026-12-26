module

public import TruthMines.Core.InformationTheory.UniformAverage

/-!
# Finite uniform averages for binary multiplying channel coding

Reuses `avg`, `ind`, linearity/product identities, and weak-law concentration `typical` from
`TruthMines.Core.InformationTheory.UniformAverage`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset TruthMines.Core.InformationTheory.UniformAverage

variable {α : Type} [Fintype α]

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, sum_div]
  rw [sum_comm]

theorem avg_ind_eq (p : α → Prop) [DecidablePred p] :
    avg (fun a ↦ ind (p a)) = (#{a | p a} : ℝ) / Fintype.card α := by
  unfold avg
  congr 1
  rw [← sum_boole]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [h]

end TruthMines.BMC
