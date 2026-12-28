module

public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorLargeEps
public import TruthMines.Results.FewDistances.ThreeDistance64.LocalTailSlope
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Reordering base marks preserves all geometric data -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D e : E} {r α β R : ℝ} {lam : Fin 3 → ℝ}
variable {S : Set E} {T : Finset E}

theorem EquilateralBipyramid.permute_base (M : EquilateralBipyramid P U D r)
    (σ : Equiv.Perm (Fin 3)) : EquilateralBipyramid (P ∘ σ) U D r :=
  ⟨M.pos,(fun i j h => M.base_dist (σ i) (σ j) (fun he => h (σ.injective he))),
     (fun i => M.base_upper (σ i)),(fun i => M.base_lower (σ i)),M.apex_dist⟩

theorem BipyramidBalance.permute_base (B : BipyramidBalance P U D lam α β)
    (σ : Equiv.Perm (Fin 3)) : BipyramidBalance (P ∘ σ) U D (lam ∘ σ) α β := by
  refine ⟨fun i => B.base_pos (σ i),B.up_pos,B.down_pos,?_,B.apex_sum,?_,
    fun i => B.base_le_up (σ i),fun i => B.base_le_down (σ i)⟩
  · exact (Equiv.sum_comp σ lam).trans B.base_sum
  · exact B.balance.trans (Equiv.sum_comp σ (fun i => lam i • P i)).symm

theorem EquilateralBipyramid.swap_apices (M : EquilateralBipyramid P U D r) :
    EquilateralBipyramid P D U r :=
  ⟨M.pos,M.base_dist,M.base_lower,M.base_upper,(norm_sub_rev D U).trans M.apex_dist⟩

theorem BipyramidBalance.swap_apices (B : BipyramidBalance P U D lam α β) :
    BipyramidBalance P D U lam β α :=
  ⟨B.base_pos,B.down_pos,B.up_pos,B.base_sum,(add_comm β α).trans B.apex_sum,
    (add_comm _ _).trans B.balance,B.base_le_down,B.base_le_up⟩

theorem ExteriorPatch.permute_base (F : ExteriorPatch P U D S T R)
    (σ : Equiv.Perm (Fin 3)) : ExteriorPatch (P ∘ σ) U D S T R := by
  have hRange {d : E} :
      Set.range (fun i => (P ∘ σ) i-d)=Set.range (fun i => P i-d) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact ⟨j,rfl⟩
  exact ⟨F.target_mem,fun i => F.base_mem (σ i),F.upper_mem,F.lower_mem,F.pos_radius,
    F.diameter,F.ultra,F.upper_dist,F.lower_dist, hRange.symm ▸ F.upper_span,
    hRange.symm ▸ F.lower_span⟩

def AxialChart.permute_base (C : AxialChart P U D)
    (σ : Equiv.Perm (Fin 3)) : AxialChart (P ∘ σ) U D := by
  refine ⟨C.height,fun i => C.horizontal (σ i),C.height_axis,fun i j => C.height_base (σ i) (σ j),?_,?_⟩
  · intro x
    exact (Equiv.sum_comp σ (fun i => C.horizontal i x)).trans (C.horizontal_sum x)
  · intro x
    have H := Equiv.sum_comp σ (fun i => C.horizontal i x • P i)
    change (∑ i,C.horizontal (σ i) x • P (σ i))=∑ i,C.horizontal i x • P i at H
    change x=C.height x • (U-D)+∑ i,C.horizontal (σ i) x • P (σ i)
    rw [H]
    exact C.reconstruct x

theorem LocalSilhouette.permute_base (L : LocalSilhouette P U D e)
    (σ : Equiv.Perm (Fin 3)) : LocalSilhouette (P ∘ σ) U D e := by
  have hR : Set.range (P ∘ σ)=Set.range P := by
    rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ]
  have hEq : bipyramidMarks (P ∘ σ) U D=bipyramidMarks P U D := by simp only [bipyramidMarks,hR]
  refine ⟨?_,?_,?_⟩
  · rw [hEq]
    exact L.upper
  · rw [hEq]
    exact L.lower
  · intro i
    rw [hEq]
    exact L.base (σ i)

end TruthMines.FewDistances.ThreeDistance64
