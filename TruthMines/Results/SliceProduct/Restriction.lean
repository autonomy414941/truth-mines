module

public import TruthMines.Results.SliceProduct.Statement
public import TruthMines.Results.SliceProduct.Saturation

/-! Exact slice rank after restricting scalars and applying any nonzero
linear functional to the value. No separability or trace assumption. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
noncomputable section

variable {K L S I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]
  [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem expense_base (K : Type) [Field K] [Algebra K L] (V : Box S I L) :
    expense (fun k => (V k).restrictScalars K) = finrank K L * cost V := by
  unfold expense cost
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hd : finrank K ((V i).restrictScalars K) = finrank K L * finrank L (V i) := by
    rw [← finrank_mul_finrank K L ((V i).restrictScalars K),
      (Submodule.restrictScalarsEquiv K L _ (V i)).finrank_eq]
  rw [hd,← finrank_mul_finrank K L (I → L),finrank_pi,Nat.mul_sub]

omit [DecidableEq S] [Fintype I] in
theorem push_cost (e : (J → K) ≃ₗ[K] (I → L)) (U : Box S J K) :
    expense (fun k => (U k).map e.toLinearMap) = cost U := by
  apply sum_congr rfl
  intro i _
  rw [e.finrank_map_eq,← e.finrank_eq,finrank_pi]

omit [DecidableEq S] [Fintype I] in
theorem pull_cost (e : (J → K) ≃ₗ[K] (I → L)) (V : Family S I K L) :
    cost (fun k => (V k).map e.symm.toLinearMap) = expense V := by
  apply sum_congr rfl
  intro i _
  rw [e.symm.finrank_map_eq,← e.finrank_eq,finrank_pi]

theorem restriction_aux [FiniteDimensional K L] [Nontrivial S]
    (D : L →ₗ[K] K) (hD : D ≠ 0) (e : (J → K) ≃ₗ[K] (I → L))
    (B : (S → I) → L) (T : (S → J) → K)
    (he : ∀ x, form T x = D (form B (e ∘ x))) :
    sliceRank T = finrank K L * sliceRank B := by
  apply le_antisymm
  · obtain ⟨V,hv,hc⟩ := optimal B
    let W := fun i => (V i).restrictScalars K
    apply sliceRank_le
    refine ⟨fun i => (W i).map e.symm.toLinearMap,fun x hx => ?_,?_⟩
    · have h (i) : e (x i) ∈ V i := (W i).mem_map_equiv.mp (hx i)
      rw [he,hv (e ∘ x) h,map_zero]
    rw [pull_cost,expense_base]
    exact Nat.mul_le_mul_left _ hc
  · obtain ⟨U,hu,hc⟩ := optimal T
    let W := fun i => (U i).map e.toLinearMap
    have hw : Zero D B W := by
      intro x hx
      have h (i) : e.symm (x i) ∈ U i := (U i).mem_map_equiv.mp (hx i)
      have hh := hu (e.symm ∘ x) h
      rw [he,show e ∘ (e.symm ∘ x) = x by funext i; simp] at hh
      exact hh
    obtain ⟨V,hv,hb⟩ := best (Classical.arbitrary S) W hw
    obtain ⟨A,ha,rfl⟩ := hv.lift hD
    rw [expense_base,push_cost] at hb
    exact (Nat.mul_le_mul_left _ (sliceRank_le (T := B) ⟨A,ha,le_rfl⟩)).trans (hb.trans hc)

end
end TruthMines.Results.SliceProduct
