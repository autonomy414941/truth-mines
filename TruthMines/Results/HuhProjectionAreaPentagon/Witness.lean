/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.Statement

/-! Nonvacuity of the geometric premises on the usual five-dimensional unit cube. -/

@[expose] public section

open Set MeasureTheory

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- The genuine box of all five coordinates between zero and one. -/
def unitBox : Set (Fin 5 → ℝ) := univ.pi (fun _ => Icc 0 1)

theorem unitBox_convexBody : IsConvexBody5 unitBox := by
  refine ⟨⟨fun _ => 0,?_⟩,isCompact_univ_pi (fun _ => isCompact_Icc),
    convex_pi (fun _ _ => convex_Icc 0 1)⟩
  intro i _
  exact ⟨le_rfl,zero_le_one⟩

theorem unitBox_projection {i j : Fin 5} (hij : i ≠ j) :
    coordProj2 i j '' unitBox = Icc 0 1 ×ˢ Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx i (mem_univ i),hx j (mem_univ j)⟩
  · intro p hp
    let x : Fin 5 → ℝ := fun k => if k=i then p.1 else if k=j then p.2 else 0
    refine ⟨x,?_,?_⟩
    · intro k _
      simp only [x]
      split_ifs
      · exact hp.1
      · exact hp.2
      · exact ⟨le_rfl,zero_le_one⟩
    · exact Prod.ext (by simp [coordProj2,x]) (by simp [coordProj2,x,Ne.symm hij])

theorem unitBox_projArea {i j : Fin 5} (hij : i ≠ j) :
    projArea2 unitBox i j = 1 := by
  unfold projArea2
  rw [unitBox_projection hij]
  change ((volume : Measure ℝ).prod volume (Icc 0 1 ×ˢ Icc 0 1)).toReal = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  norm_num

theorem geometric_premises_nonempty :
    ∃ A : Set (Fin 5 → ℝ), IsConvexBody5 A ∧
      ∀ i j : Fin 5, i ≠ j → 0 < projArea2 A i j :=
  ⟨unitBox,unitBox_convexBody,fun _ _ h => by rw [unitBox_projArea h]; norm_num⟩

end TruthMines.Results.HuhProjectionAreaPentagon
