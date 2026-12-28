module

public import TruthMines.Results.FewDistances.ThreeDistance64.HexCoordinates
public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionDet

/-! # An angular side segment costs its parameter length times an exact radius factor -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The source base edge used by each successive corner-to-corner
side of the horizontal hexagon. -/
def hexEdgeIndex : Fin 6 → Fin 3 × Fin 3 := ![(0,1),(2,1),(2,0),(1,0),(1,2),(0,2)]

theorem hexEdgeIndex_ne (i : Fin 6) : (hexEdgeIndex i).1≠(hexEdgeIndex i).2 := by
  fin_cases i <;> decide

def hexSideStep (i : Fin 6) := hexCorner (i+1)-hexCorner i

theorem hexSide_straight_line (i : Fin 6) (s : ℝ) :
    hexSide i s=hexCorner i+s • hexSideStep i := by
  apply Prod.ext
  · change (1-s)*(hexCorner i).1+s*(hexCorner (i+1)).1=
      (hexCorner i).1+s*((hexCorner (i+1)).1-(hexCorner i).1)
    ring
  · change (1-s)*(hexCorner i).2+s*(hexCorner (i+1)).2=
      (hexCorner i).2+s*((hexCorner (i+1)).2-(hexCorner i).2)
    ring

theorem hexSideStep_area (i : Fin 6) : projectedArea (hexCorner i) (hexSideStep i)=2 := by
  fin_cases i <;> norm_num [hexSideStep,hexCorner,projectedArea]

/-- A normalized side coordinate uses the same tilt direction as
the corresponding signed base-edge coefficient change. -/
theorem hexSideStep_eq_coeff_tilt (i : Fin 6) (δ : ℝ) :
    δ • hexSideStep i =
      let γ := baseEdgeTilt (hexEdgeIndex i).1 (hexEdgeIndex i).2 δ
      (γ 1-γ 2,γ 0) := by
  fin_cases i <;> ext <;> simp [hexSideStep,hexCorner,hexEdgeIndex,baseEdgeTilt] <;> ring

theorem tiltedTurn_of_same_hex_side (i : Fin 6) (δ s t z z' : ℝ) :
    tiltedTurn (δ • hexSideStep i) (hexSide i s) (hexSide i t) z z'=
      2*((t-s)-δ*(z'-z)) := by
  rw [hexSide_straight_line,hexSide_straight_line]
  have H := hexSideStep_area i
  let a := hexCorner i
  let b := hexSideStep i
  change a.1*b.2-a.2*b.1=2 at H
  change (a.1+s*b.1-z*(δ*b.1))*(a.2+t*b.2-z'*(δ*b.2))-
    (a.2+s*b.2-z*(δ*b.2))*(a.1+t*b.1-z'*(δ*b.1))=2*((t-s)-δ*(z'-z))
  rw [← H]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Realize horizontal Cartesian coordinates and axial height in
the original normed three-space. -/
noncomputable def physicalHexLift (P : Fin 3 → E) (U D : E) (p : ℝ × ℝ) (z : ℝ) :=
  (p.1/2) • (P 1-P 2)+p.2 • (P 0-(1/2 : ℝ) • (P 1+P 2))+z • (U-D)

theorem physicalHexLift_of_side (P : Fin 3 → E) (U D : E) (i : Fin 6) (s z : ℝ) :
    physicalHexLift P U D (hexSide i s) z=
      physicalHexLift P U D (hexCorner i) 0+s • (P (hexEdgeIndex i).1-P (hexEdgeIndex i).2)+z • (U-D) := by
  fin_cases i <;> simp [physicalHexLift,hexSide,hexCorner,hexEdgeIndex] <;> module

/-- On a fixed side, the opposing admissible tilts bound the norm
variation by parameter length, including at the side endpoints. -/
theorem norm_change_along_same_hex_side {P : Fin 3 → E} {U D : E} {r : ℝ}
    (M : EquilateralBipyramid P U D r) (i : Fin 6) {δ s t z z' : ℝ} (hδ : 0<δ)
    (h₁ : 0≤tiltedTurn (δ • hexSideStep i) (hexSide i s) (hexSide i t) z z')
    (h₂ : 0≤tiltedTurn ((-δ) • hexSideStep i) (hexSide i s) (hexSide i t) z z') :
    ‖physicalHexLift P U D (hexSide i t) z'-physicalHexLift P U D (hexSide i s) z‖≤
      r*(1+1/δ)*(t-s) := by
  rw [tiltedTurn_of_same_hex_side] at h₁ h₂
  have h₂' : 0≤2*((t-s)+δ*(z'-z)) := by linarith only [h₂]
  obtain ⟨h₀,hzu⟩ := abs_height_change_le_of_opposite_tilts (by norm_num : (0:ℝ)<2) hδ h₁ h₂'
  let h := P (hexEdgeIndex i).1-P (hexEdgeIndex i).2
  let v := U-D
  have hh : ‖h‖=r := M.base_dist _ _ (hexEdgeIndex_ne i)
  have hv : ‖v‖=r := M.apex_dist
  have he : physicalHexLift P U D (hexSide i t) z'-physicalHexLift P U D (hexSide i s) z=
      (t-s) • h+(z'-z) • v := by
    rw [physicalHexLift_of_side,physicalHexLift_of_side]
    change (_+t • h+z' • v)-(_+s • h+z • v)=_
    module
  rw [he]
  calc
    _ ≤ ‖(t-s) • h‖+‖(z'-z) • v‖ := norm_add_le _ _
    _ = (t-s)*r+|z'-z| * r := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,hh,hv]
    _ ≤ (t-s)*r+((t-s)/δ)*r :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hzu M.pos.le)
    _ = _ := by ring

end TruthMines.FewDistances.ThreeDistance64
