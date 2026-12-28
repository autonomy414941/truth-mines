module

public import TruthMines.Results.FewDistances.ThreeDistance64.SmallCentralNorm
public import TruthMines.Results.FewDistances.ThreeDistance64.CentralRunAssembly
public import TruthMines.Results.FewDistances.ThreeDistance64.HexSideVariation

/-! # Opposite tilts give the central-sector slope comparison -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- Coordinates of a central ray after normalizing the median coefficient
to either one or minus one. -/
def centralXY (η σ x : ℝ) : ℝ × ℝ := (2*η*x,σ)

theorem signed_central_tiltedTurn {η σ : ℝ} (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1)
    (δ x y z z' : ℝ) :
    (-η*σ)*tiltedTurn (2*δ,0) (centralXY η σ x) (centralXY η σ y) z z'=
      2*((y-x)-η*δ*(z'-z)) := by
  rcases hη with rfl|rfl <;> rcases hσ with rfl|rfl <;>
    simp [tiltedTurn,tiltedVector,centralXY,projectedArea] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {r : ℝ}

/-- The two signed tilt turns control differences between nearby
physical directions using the normalized slope parameter only. -/
theorem central_norm_change_le
    (M : EquilateralBipyramid P U D r) {η σ : ℝ}
    (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1) {δ x y z z' : ℝ}
    (hδ : 0<δ)
    (hT : 0≤(-η*σ)*tiltedTurn (2*δ,0) (centralXY η σ x) (centralXY η σ y) z z')
    (hT' : 0≤(-η*σ)*tiltedTurn (-2*δ,0) (centralXY η σ x) (centralXY η σ y) z z') :
    ‖physicalHexLift P U D (centralXY η σ y) z'-physicalHexLift P U D (centralXY η σ x) z‖≤
      r*(1+1/δ)*(y-x) := by
  rw [signed_central_tiltedTurn hη hσ] at hT
  rw [show -2*δ=2*(-δ) by ring,signed_central_tiltedTurn hη hσ] at hT'
  have H : 0≤y-x ∧ |z'-z| ≤ (y-x)/δ := by
    rcases hη with he|he
    · rw [he,one_mul] at hT hT'
      exact abs_height_change_le_of_opposite_tilts (by norm_num : (0:ℝ)<2) hδ hT (by linarith only [hT'])
    · rw [he,neg_one_mul] at hT hT'
      exact abs_height_change_le_of_opposite_tilts (by norm_num : (0:ℝ)<2) hδ
        (by linarith only [hT']) (by linarith only [hT])
  have hη' : |η|=1 := by rcases hη with rfl|rfl <;> norm_num
  let h := P 1-P 2
  let v := U-D
  have hh : ‖h‖=r := M.base_dist 1 2 (by decide)
  have hv : ‖v‖=r := M.apex_dist
  have hEq : physicalHexLift P U D (centralXY η σ y) z'-physicalHexLift P U D (centralXY η σ x) z=
      (η*(y-x)) • h+(z'-z) • v := by
    unfold physicalHexLift centralXY h v
    module
  rw [hEq]
  calc
    _ ≤ ‖(η*(y-x)) • h‖+‖(z'-z) • v‖ := norm_add_le _ _
    _ = (y-x)*r+|z'-z| * r := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,hη',one_mul,abs_of_nonneg H.1,hh,hv]
    _ ≤ (y-x)*r+((y-x)/δ)*r := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right H.2 M.pos.le)
    _ = _ := by ring

/-- After division by the source radius, the exact norm comparison
on the central slope chart dominates the certified step update. -/
theorem central_growth_from_same_sector_gap
    (M : EquilateralBipyramid P U D r) {η σ : ℝ}
    (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1) {δ x y z z' g : ℝ}
    (hδ : 23/33≤δ) (hxy : x≤y)
    (hT : 0≤(-η*σ)*tiltedTurn (2*δ,0) (centralXY η σ x) (centralXY η σ y) z z')
    (hT' : 0≤(-η*σ)*tiltedTurn (-2*δ,0) (centralXY η σ x) (centralXY η σ y) z z')
    (hG : g≤‖physicalHexLift P U D (centralXY η σ y) z'-
      physicalHexLift P U D (centralXY η σ x) z‖/r) :
    x+(41/100)*g≤y := by
  have h := central_norm_change_le M hη hσ ((by norm_num : (0:ℝ)<23/33).trans_le hδ) hT hT'
  have hU : ‖physicalHexLift P U D (centralXY η σ y) z'-
      physicalHexLift P U D (centralXY η σ x) z‖/r ≤ (1+1/δ)*(y-x) := by
    apply (div_le_iff₀ M.pos).2
    simpa only [mul_assoc,mul_comm r] using h
  exact central_gap_growth_of_norm_bounds hxy hδ hG hU

end TruthMines.FewDistances.ThreeDistance64
