module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count the mass meeting a specified set of sites by a union bound, with no bound on the other layer's degree. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open Finset

variable {α σ : Type} [Fintype α] [DecidableEq σ]

public theorem intersecting (G : Tests α σ) {η : ℝ} (h : ∀ s, G.load s ≤ η)
    (S : Finset σ) : ∑ i, (if Disjoint (G.sites i) S then 0 else G.p i) ≤ S.card * η := by
  calc
    _ ≤ ∑ i, ∑ s ∈ S, if s ∈ G.sites i then G.p i else 0 := by
      refine sum_le_sum fun i _ => ?_
      have hp (s : σ) : 0 ≤ if s ∈ G.sites i then G.p i else 0 := by
        split
        · exact G.prob _
        · exact le_rfl
      split
      · exact sum_nonneg fun s _ => hp s
      · rename_i hdis
        obtain ⟨s,hs,hs'⟩ := not_disjoint_iff.mp hdis
        simpa [hs] using single_le_sum (f := fun t =>
          if t ∈ G.sites i then G.p i else 0) (fun t _ => hp t) hs'
    _ = ∑ s ∈ S, G.load s := sum_comm
    _ ≤ ∑ _s ∈ S, η := sum_le_sum fun s _ => h s
    _ = _ := by simp

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
