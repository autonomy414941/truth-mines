module

public import TruthMines.Results.FewDistances.ThreeDistance64.CommonSupportChain
public import TruthMines.Results.FewDistances.ThreeDistance64.HalfPhaseWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.OrderedTargets

/-! # Ordered exterior mark walks with exact lifted phases -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β r : ℝ} {lam : Fin 3 → ℝ}

/-- A finite sequence of exterior marks retaining its actual edge
directions and positive oriented turns. The last edge index is n. -/
structure ExteriorWalk (C : AxialChart P U D) (T : Finset E) (n : ℕ) where
  marks : ℕ → E
  phase : ℕ → ℝ
  marked : ∀ i≤n+1,marks i∈T
  phase_nonneg : ∀ i≤n,0≤phase i
  phase_forward : ∀ i<n,phase i<phase (i+1) ∧ phase (i+1)-phase i<3
  projected_ne : ∀ i≤n,C.hexProjected (fun _ => 0) (marks (i+1)-marks i)≠0
  lifted : ∀ i≤n,liftedHexPhase (phase i)=C.hexProjected (fun _ => 0) (C.normalizedHexEdge (marks (i+1)-marks i))
  positive_turn : ∀ i<n,0<projectedArea
    (C.hexProjected (fun _ => 0) (marks (i+1)-marks i))
    (C.hexProjected (fun _ => 0) (marks (i+2)-marks i))

noncomputable def ExteriorWalk.edge {C : AxialChart P U D} {n : ℕ} (W : ExteriorWalk C T n) (i : ℕ) :=
  W.marks (i+1)-W.marks i

theorem ExteriorWalk.edge_adjacent_sum {C : AxialChart P U D} {n : ℕ}
    (W : ExteriorWalk C T n) (i : ℕ) : W.edge i+W.edge (i+1)=W.marks (i+2)-W.marks i := by
  unfold edge
  abel

theorem ExteriorWalk.ultratriangle {C : AxialChart P U D} {n : ℕ}
    (W : ExteriorWalk C T n) (F : ExteriorPatch P U D S T R) {i : ℕ} (hi : i<n) :
    ‖W.edge i+W.edge (i+1)‖≤max ‖W.edge i‖ ‖W.edge (i+1)‖ := by
  rw [W.edge_adjacent_sum,max_comm]
  exact F.ultra _ (W.marked _ (by omega)) _ (W.marked _ (by omega)) _ (W.marked _ (by omega))

theorem ExteriorWalk.weak_turn {C : AxialChart P U D} {n : ℕ}
    (W : ExteriorWalk C T n) (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    {i : ℕ} (hi : i<n) (γ : Fin 3 → ℝ) (hγ : ∑ l,γ l=0)
    (hU : ∀ l,0≤lam l-α*γ l) (hD : ∀ l,0≤lam l+β*γ l) :
    0≤projectedArea (C.hexProjected γ (W.edge i)) (C.hexProjected γ (W.edge (i+1))) := by
  let a := W.marks i
  let b := W.marks (i+1)
  let c := W.marks (i+2)
  have h0 := W.positive_turn i hi
  change 0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (c-a)) at h0
  have hab : a≠b := by intro he; rw [he,sub_self,map_zero] at h0; simp [projectedArea] at h0
  have hbc : b≠c := by
    intro he
    have hz : projectedArea (C.hexProjected (fun _ => 0) (c-a)) (C.hexProjected (fun _ => 0) (c-a))=0 := by
      unfold projectedArea
      ring
    rw [he,hz] at h0
    exact (lt_irrefl 0) h0
  have hca : c≠a := by intro he; rw [he,sub_self,map_zero] at h0; simp [projectedArea] at h0
  have h := F.hex_orientation_nonneg_of_center_pos B C γ hγ hU hD
    (W.marked i (by omega)) (W.marked (i+1) (by omega)) (W.marked (i+2) (by omega))
    hab hbc hca h0
  change 0≤projectedArea (C.hexProjected γ (W.edge i)) (C.hexProjected γ (W.marks (i+2)-W.marks i)) at h
  rw [← W.edge_adjacent_sum,map_add,projectedArea_add_right,show projectedArea (C.hexProjected γ (W.edge i))
    (C.hexProjected γ (W.edge i))=0 by unfold projectedArea; ring,zero_add] at h
  exact h

/-- Order sufficiently many marks by the common central support
and realize a lifted open half-turn of their actual chords. -/
theorem ExteriorPatch.exists_half_walk
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r) (C : AxialChart P U D)
    (hR : 3*(r/2)<R) (n : ℕ) (hnum : n+2≤T.card) :
    ∃ W : ExteriorWalk C T n, W.phase n-W.phase 0<3 := by
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨W,hW,hK,hOrder⟩ := F.exists_hex_half_chain B C hR M.pos.le M.apex_dist hT
  let p := C.hexProjected (fun _ => 0)
  let K (x : E) := projectedArea (p W) (p x)
  obtain ⟨A,hA,hAK⟩ := exists_monotone_target_enumeration T K hK (n+1) (by omega)
  let d (i : ℕ) := A (i+1)-A i
  have hDir (i : ℕ) (hi : i≤n) : 0<projectedArea (p W) (p (d i)) := by
    change 0<projectedArea (p W) (p (A (i+1)-A i))
    rw [map_sub,projectedArea_sub_right]
    exact sub_pos.mpr (hAK i (i+1) (by omega) (by omega))
  have hNe (i : ℕ) (hi : i≤n) : p (d i)≠0 := by
    intro he
    have hh := hDir i hi
    rw [he,projectedArea] at hh
    norm_num at hh
  let e (i : ℕ) := C.normalizedHexEdge (d i)
  let q (i : ℕ) := p (e i)
  have hGauge (i : ℕ) (hi : i≤n) : planarHexGauge (q i)=1 := C.normalizedHexEdge_gauge (hNe i hi)
  have hPos (i : ℕ) (hi : i≤n) : 0<projectedArea (p W) (q i) := by
    change 0<projectedArea (p W) (p (C.edgeScale (d i) • d i))
    rw [map_smul,show p W=(1:ℝ) • p W by simp,projectedArea_smul_both,one_mul]
    exact mul_pos (C.edgeScale_pos (hNe i hi)) (hDir i hi)
  have hjoin (i : ℕ) : d i+d (i+1)=A (i+2)-A i := by unfold d; abel
  have hZero (i : ℕ) (hi : i<n) : 0<projectedArea (p (d i)) (p (d i+d (i+1))) := by
    rw [hjoin]
    exact hOrder _ (hA i (by omega)) _ (hA (i+1) (by omega)) _ (hA (i+2) (by omega))
      (hAK i (i+1) (by omega) (by omega)) (hAK (i+1) (i+2) (by omega) (by omega))
  have hAdj (i : ℕ) (hi : i<n) : 0<projectedArea (q i) (q (i+1)) := by
    have H := hZero i hi
    rw [map_add,projectedArea_add_right,show projectedArea (p (d i)) (p (d i))=0 by
      unfold projectedArea; ring,zero_add] at H
    change 0<projectedArea (p (C.edgeScale (d i) • d i)) (p (C.edgeScale (d (i+1)) • d (i+1)))
    rw [map_smul,map_smul,projectedArea_smul_both]
    exact mul_pos (mul_pos (C.edgeScale_pos (hNe i hi.le)) (C.edgeScale_pos (hNe (i+1) hi))) H
  obtain ⟨φ,hφ,hSpan,hForward,hRay⟩ := exists_half_turn_phase_walk hW q n hGauge hPos hAdj
  refine ⟨⟨A,φ,hA,hφ,hForward,hNe,hRay,?_⟩,hSpan⟩
  intro i hi
  simpa only [hjoin] using hZero i hi

end TruthMines.FewDistances.ThreeDistance64
