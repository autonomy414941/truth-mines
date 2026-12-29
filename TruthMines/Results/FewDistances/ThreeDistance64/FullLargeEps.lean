module

public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.LargeAngularCount

/-! # A genuine full turn of forty-eight exterior edges is too long for large epsilon -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β r : ℝ} {lam : Fin 3 → ℝ}
variable {C : AxialChart P U D} {n : ℕ}

noncomputable def ExteriorWalk.edgeHeight (W : ExteriorWalk C T n) (i : ℕ) :=
  C.height (C.normalizedHexEdge (W.edge i))

theorem ExteriorWalk.lifted_tilt_turn (W : ExteriorWalk C T n)
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    {i : ℕ} (hi : i<n) (j : Fin 6) (δ : ℝ) (hδ : |δ|≤sideTiltRadius lam α β j) :
    0≤tiltedTurn (δ • hexSideStep j) (liftedHexPhase (W.phase i)) (liftedHexPhase (W.phase (i+1)))
        (W.edgeHeight i) (W.edgeHeight (i+1)) := by
  let γ := baseEdgeTilt (hexEdgeIndex j).1 (hexEdgeIndex j).2 δ
  have hγ := baseEdgeTilt_sum (hexEdgeIndex j).1 (hexEdgeIndex j).2 δ
  have hAdm := B.admissible_base_edge_tilt (hexEdgeIndex_ne j) δ hδ
  let x := W.edge i
  let y := W.edge (i+1)
  have hW := W.weak_turn F B hi γ hγ hAdm.1 hAdm.2
  have hD : 0≤projectedArea (C.hexProjected γ x) (C.hexProjected γ (x+y)) := by
    rw [map_add,projectedArea_add_right,show projectedArea (C.hexProjected γ x) (C.hexProjected γ x)=0 by unfold projectedArea; ring,zero_add]
    exact hW
  have h := C.normalized_turn_of_hex_triangle γ (W.projected_ne i hi.le) (W.projected_ne (i+1) hi) hD
  rw [W.lifted i hi.le,W.lifted (i+1) hi]
  change 0≤projectedArea
    (tiltedVector (δ • hexSideStep j) (C.hexProjected (fun _ => 0) (C.normalizedHexEdge x)) (C.height (C.normalizedHexEdge x)))
    (tiltedVector (δ • hexSideStep j) (C.hexProjected (fun _ => 0) (C.normalizedHexEdge y)) (C.height (C.normalizedHexEdge y)))
  rw [hexSideStep_eq_coeff_tilt,← C.hexProjected_as_tiltedVector γ hγ,← C.hexProjected_as_tiltedVector γ hγ]
  exact h

theorem ExteriorWalk.half_radius_le_gap (W : ExteriorWalk C T n)
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r) {i : ℕ} (hi : i<n) :
    r/2≤‖physicalHexLift P U D (liftedHexPhase (W.phase (i+1))) (W.edgeHeight (i+1))-
       physicalHexLift P U D (liftedHexPhase (W.phase i)) (W.edgeHeight i)‖ := by
  have H := C.half_radius_le_normalized_gap M B (W.projected_ne i hi.le) (W.projected_ne (i+1) hi)
    (W.ultratriangle F hi)
  rw [W.lifted i hi.le,W.lifted (i+1) hi]
  change r/2≤‖physicalHexLift P U D (C.hexProjected (fun _ => 0) (C.normalizedHexEdge (W.edge (i+1))))
    (C.height (C.normalizedHexEdge (W.edge (i+1))))-physicalHexLift P U D
    (C.hexProjected (fun _ => 0) (C.normalizedHexEdge (W.edge i))) (C.height (C.normalizedHexEdge (W.edge i)))‖
  rw [← C.eq_physicalHexLift (C.normalizedHexEdge (W.edge (i+1))),← C.eq_physicalHexLift (C.normalizedHexEdge (W.edge i))]
  exact H

theorem ExteriorWalk.false_of_full_turn_large_epsilon
    (W : ExteriorWalk C T 48) (F : ExteriorPatch P U D S T R)
    (B : BipyramidBalance P U D lam α β) (M : EquilateralBipyramid P U D r)
    (hSpan : W.phase 48-W.phase 0≤6)
    (hε : 5/33≤lam 0) (h01 : lam 0≤lam 1) (h12 : lam 1≤lam 2) : False := by
  have H := large_epsilon_gap_count M B hε h01 h12 48 2 (Or.inr rfl) W.phase W.edgeHeight
    W.phase_nonneg (by convert hSpan using 1 <;> norm_num) W.phase_forward (fun i hi j =>
      ⟨W.lifted_tilt_turn F B hi j _ (by rw [abs_of_pos (B.sideTiltRadius_pos j)]),
       W.lifted_tilt_turn F B hi j _ (by rw [abs_neg,abs_of_pos (B.sideTiltRadius_pos j)])⟩)
    (fun i hi => W.half_radius_le_gap F B M hi)
  norm_num at H

end TruthMines.FewDistances.ThreeDistance64
