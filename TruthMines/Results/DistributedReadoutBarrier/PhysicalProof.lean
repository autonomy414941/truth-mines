module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Physical
public import TruthMines.Results.DistributedReadoutBarrier.CrossProof
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationVariational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Minimize over all four physical Hamiltonians, then sum the comparison over all encoding branches. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

open Layer Finset

public theorem mixed_witness_verified : Claim.mixed_witness := by
  intro α _ _ A B L a ε δ hA hB hw hl hδ hd
  classical
  let eig := fun p : Fin 2 × Fin 2 × α => (hl p.1 p.2.1).1.eigenvalues p.2.2
  obtain ⟨⟨i,j,r⟩, _, hmin⟩ := exists_min_image univ eig univ_nonempty
  let β := eig (i,j,r)
  have hlow (b c : Fin 2) (w : α → ℂ) :
      (β-ε) * vectorNormSq w ≤ energy (A b + B c) w := by
    have he : β * vectorNormSq w ≤ energy (L b c) w :=
      eigenvalue_lower_energy (hl b c).1 (fun l => hmin (b,c,l) (mem_univ _)) w
    linarith only [he, (hl b c).2 w]
  obtain ⟨n,u,v,hm,ha⟩ := hw
  let cost := 2 * Real.sqrt (δ / Real.sqrt 2)
  have htotal : ∑ l, ((β-ε-cost) * (vectorNormSq (u l) + vectorNormSq (v l))) ≤
      ∑ l, four A B (u l) (v l) :=
    sum_le_sum fun l _ => cross_layer_verified _ A B _ _ hδ hA hB hlow hd (u l) (v l)
  rw [← mul_sum, hm] at htotal
  have hβ : β ≤ a+ε+cost := by linarith only [htotal, ha]
  refine ⟨i, j, ⇑((hl i j).1.eigenvectorBasis r), vectorNormSq_eigenvectorBasis (hl i j).1 r, ?_⟩
  exact le_trans (le_of_eq ((hl i j).1.eigenvalues_eq r).symm) hβ

end
end TruthMines.Results.DistributedReadoutBarrier
