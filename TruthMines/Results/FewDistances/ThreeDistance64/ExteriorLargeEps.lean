module

public import TruthMines.Results.FewDistances.ThreeDistance64.CommonSupportChain
public import TruthMines.Results.FewDistances.ThreeDistance64.HalfPhaseWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.LargeAngularCount
public import TruthMines.Results.FewDistances.ThreeDistance64.OrderedTargets

/-! # The large-epsilon half-turn bound applies to actual exterior targets -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β r : ℝ} {lam : Fin 3 → ℝ}

/-- A large-radius exterior of a large-epsilon source pentad has
at most twenty-five marks. All normalized directions and admissible
turn signs are extracted from the actual target sequence. -/
theorem ExteriorPatch.card_le25_of_large_epsilon
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r) (C : AxialChart P U D)
    (hR : 3*(r/2)<R) (hε : 5/33≤lam 0) (h01 : lam 0≤lam 1) (h12 : lam 1≤lam 2) :
    T.card≤25 := by
  by_contra! hbig
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨W,hW,hK,hOrder⟩ := F.exists_hex_half_chain B C hR M.pos.le M.apex_dist hT
  let p := C.hexProjected (fun _ => 0)
  let K (x : E) := projectedArea (p W) (p x)
  obtain ⟨A,hA,hAK⟩ := exists_monotone_target_enumeration T K hK 25 (by omega)
  let d (i : ℕ) := A (i+1)-A i
  have hDir (i : ℕ) (hi : i≤24) : 0<projectedArea (p W) (p (d i)) := by
    change 0<projectedArea (p W) (p (A (i+1)-A i))
    rw [map_sub,projectedArea_sub_right]
    exact sub_pos.mpr (hAK i (i+1) (by omega) (by omega))
  have hNe (i : ℕ) (hi : i≤24) : p (d i)≠0 := by
    intro he
    have hh := hDir i hi
    rw [he,projectedArea] at hh
    norm_num at hh
  let e (i : ℕ) := C.normalizedHexEdge (d i)
  let q (i : ℕ) := p (e i)
  let z (i : ℕ) := C.height (e i)
  have hGauge (i : ℕ) (hi : i≤24) : planarHexGauge (q i)=1 := C.normalizedHexEdge_gauge (hNe i hi)
  have hPos (i : ℕ) (hi : i≤24) : 0<projectedArea (p W) (q i) := by
    change 0<projectedArea (p W) (p (C.edgeScale (d i) • d i))
    rw [map_smul,show p W=(1:ℝ) • p W by simp,projectedArea_smul_both,one_mul]
    exact mul_pos (C.edgeScale_pos (hNe i hi)) (hDir i hi)
  have hjoin (i : ℕ) : d i+d (i+1)=A (i+2)-A i := by unfold d; abel
  have hZero (i : ℕ) (hi : i<24) : 0<projectedArea (p (d i)) (p (d i+d (i+1))) := by
    rw [hjoin]
    exact hOrder _ (hA i (by omega)) _ (hA (i+1) (by omega)) _ (hA (i+2) (by omega))
      (hAK i (i+1) (by omega) (by omega)) (hAK (i+1) (i+2) (by omega) (by omega))
  have hAdj (i : ℕ) (hi : i<24) : 0<projectedArea (q i) (q (i+1)) := by
    have H := hZero i hi
    rw [map_add,projectedArea_add_right,show projectedArea (p (d i)) (p (d i))=0 by
      unfold projectedArea; ring,zero_add] at H
    change 0<projectedArea (p (C.edgeScale (d i) • d i)) (p (C.edgeScale (d (i+1)) • d (i+1)))
    rw [map_smul,map_smul,projectedArea_smul_both]
    exact mul_pos (mul_pos (C.edgeScale_pos (hNe i hi.le)) (C.edgeScale_pos (hNe (i+1) hi))) H
  obtain ⟨φ,hφ,hSpan,hForward,hRay⟩ := exists_half_turn_phase_walk hW q 24 hGauge hPos hAdj
  have hNeA (i j : ℕ) (hij : i<j) (hj : j≤25) : A i≠A j :=
    fun he => (hAK i j hij hj).ne (congrArg K he)
  have hTurn (i : ℕ) (hi : i<24) (j : Fin 6) (δ : ℝ)
      (hδ : |δ|≤sideTiltRadius lam α β j) :
      0≤tiltedTurn (δ • hexSideStep j) (liftedHexPhase (φ i)) (liftedHexPhase (φ (i+1))) (z i) (z (i+1)) := by
    let f := baseEdgeTilt (hexEdgeIndex j).1 (hexEdgeIndex j).2 δ
    have hf : ∑ l,f l=0 := baseEdgeTilt_sum _ _ δ
    have hAdm := B.admissible_base_edge_tilt (hexEdgeIndex_ne j) δ hδ
    have hweak : 0≤projectedArea (C.hexProjected f (d i)) (C.hexProjected f (d i+d (i+1))) := by
      rw [hjoin]
      apply F.hex_orientation_nonneg_of_center_pos B C f hf hAdm.1 hAdm.2
      · exact hA i (by omega)
      · exact hA (i+1) (by omega)
      · exact hA (i+2) (by omega)
      · exact hNeA _ _ (by omega) (by omega)
      · exact hNeA _ _ (by omega) (by omega)
      · exact (hNeA _ _ (by omega) (by omega)).symm
      · have H := hZero i hi
        rwa [hjoin] at H
    have H := C.normalized_turn_of_hex_triangle f (hNe i hi.le) (hNe (i+1) hi) hweak
    rw [hRay i hi.le,hRay (i+1) hi]
    change 0≤projectedArea (tiltedVector (δ • hexSideStep j) (p (e i)) (C.height (e i)))
      (tiltedVector (δ • hexSideStep j) (p (e (i+1))) (C.height (e (i+1))))
    rw [hexSideStep_eq_coeff_tilt,← C.hexProjected_as_tiltedVector f hf,← C.hexProjected_as_tiltedVector f hf]
    exact H
  have hGap (i : ℕ) (hi : i<24) :
     r/2≤‖physicalHexLift P U D (liftedHexPhase (φ (i+1))) (z (i+1))-
       physicalHexLift P U D (liftedHexPhase (φ i)) (z i)‖ := by
    have hU := F.ultra (A (i+2)) (hA (i+2) (by omega)) (A (i+1)) (hA (i+1) (by omega)) (A i)
      (hA i (by omega))
    have hD : ‖d i+d (i+1)‖≤max ‖d i‖ ‖d (i+1)‖ := by
      rw [hjoin,max_comm]
      exact hU
    have H := C.half_radius_le_normalized_gap M B (hNe i hi.le) (hNe (i+1) hi) hD
    rw [hRay i hi.le,hRay (i+1) hi]
    change r/2≤‖physicalHexLift P U D (p (e (i+1))) (C.height (e (i+1)))-
      physicalHexLift P U D (p (e i)) (C.height (e i))‖
    rw [← C.eq_physicalHexLift (e (i+1)),← C.eq_physicalHexLift (e i)]
    exact H
  have hCount := large_epsilon_gap_count M B hε h01 h12 24 1 (Or.inl rfl) φ z hφ
    (by simpa using hSpan.le) hForward (fun i hi j =>
      ⟨hTurn i hi j _ (by rw [abs_of_pos (B.sideTiltRadius_pos j)]),
       hTurn i hi j _ (by rw [abs_neg,abs_of_pos (B.sideTiltRadius_pos j)])⟩) hGap
  norm_num at hCount

end TruthMines.FewDistances.ThreeDistance64
