module

public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.CentralConsecutive

/-! # Exact sector caps for actual ultrametric exterior walks -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β r : ℝ} {lam : Fin 3 → ℝ}
variable {C : AxialChart P U D} {n : ℕ}

theorem ExteriorWalk.phase_mono (W : ExteriorWalk C T n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    W.phase i ≤ W.phase j := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    exact le_of_eq (congrArg W.phase he)
  | succ j ih =>
    by_cases he : i=j+1
    · exact le_of_eq (congrArg W.phase he)
    · exact (ih (by omega) (by omega)).trans (W.phase_forward j (by omega)).1.le

theorem ExteriorWalk.edge_projected_smul (W : ExteriorWalk C T n) {i : ℕ} (hi : i ≤ n) :
    ∃ a : ℝ,0 < a ∧ C.hexProjected (fun _ => 0) (W.edge i)=a • liftedHexPhase (W.phase i) := by
  have h := W.lifted i hi
  change liftedHexPhase (W.phase i)=C.hexProjected (fun _ => 0) (C.edgeScale (W.edge i) • W.edge i) at h
  rw [map_smul] at h
  have hp : 0 < C.edgeScale (W.edge i) := C.edgeScale_pos (W.projected_ne i hi)
  exact ⟨_,inv_pos.mpr hp,by rw [h,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]⟩

/-- On an interval with one tail sector, a uniformly controlled
height or local silhouette on every chord forces at most three edges. -/
theorem ExteriorWalk.tail_interval_le_three (W : ExteriorWalk C T n)
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r)
    (h12 : lam 1 ≤ lam 2) (hε : lam 0 ≤ 5/33)
    (hL : ∀ x∈T,∀ y∈T,LocalSilhouette P U D (y-x) ∨ |C.height (y-x)| ≤ (2/3)*(‖y-x‖/r))
    {u v j : ℕ} (huv : u ≤ v) (hv : v ≤ n) (hj : j%3=0)
    (hs : ∀ i,u ≤ i → i ≤ v → smallSectorIndex (W.phase i)=j) :
    v-u+1 ≤ 3 := by
  let η : ℝ := (-1:ℝ)^(j/3)
  let J := Finset.Icc u (v+1)
  have hη : η=1 ∨ η= -1 := alternating_sign_eq (j/3)
  have hSide (i : ℕ) (hi : u ≤ i) (hiv : i < v+1) :
      inTailCone η (C.hexProjected (fun _ => 0) (W.marks (i+1)-W.marks i)) := by
    obtain ⟨a,ha,he⟩ := W.edge_projected_smul (i := i) (by omega)
    change C.hexProjected (fun _ => 0) (W.marks (i+1)-W.marks i)=_ at he
    rw [he]
    apply inTailCone_smul ha
    have H := inTailCone_of_sector (x := W.phase i) (W.phase_nonneg i (by omega)) (by rw [hs i hi (by omega),hj])
    rwa [hs i hi (by omega)] at H
  have hChord (i : ℕ) (hi : i∈J) (l : ℕ) (hl : l∈J) (hil : i < l) :
      inTailCone η (C.hexProjected (fun _ => 0) (W.marks l-W.marks i)) :=
    inTailCone_interval_chord C W.marks η (show u ≤ v+1 by omega) hSide i l
      (Finset.mem_Icc.mp hi).1 hil (Finset.mem_Icc.mp hl).2
  have hm (i : ℕ) (hi : i∈J) : W.marks i∈T :=
    W.marked _ ((Finset.mem_Icc.mp hi).2.trans (by omega))
  have hcap := card_le_four_of_tail_chord_shapes J W.marks B M hε hη
    (fun i hi l hl hil => C.exists_tail_chord B M h12 hε F.upper_span F.lower_span hη
      (hChord i hi l hl hil) (hL _ (hm i hi) _ (hm l hl)))
    (fun i hi l hl k hk _ _ => by
      rw [max_comm]
      exact F.ultra _ (hm k hk) _ (hm l hl) _ (hm i hi))
  rw [show J.card=v+2-u by exact Nat.card_Icc u (v+1)] at hcap
  omega

private theorem centralCrossCount_Ico (loc : ℕ → Bool) (i n : ℕ) :
    centralWeakCount (edgeFlagsFrom loc i n)=((Finset.Ico i (i+n)).filter (fun j => loc j=false)).card := by
  induction n generalizing i with
  | zero => simp [edgeFlagsFrom,centralWeakCount]
  | succ n ih =>
    rw [edgeFlagsFrom,show i+(n+1)=i+1+n by omega]
    have he : Finset.Ico i (i+1+n)=insert i (Finset.Ico (i+1) (i+1+n)) := by
      ext j
      simp only [Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [he,Finset.filter_insert]
    have hi : i∉Finset.Ico (i+1) (i+1+n) := by simp
    have hh : i∉(Finset.Ico (i+1) (i+1+n)).filter (fun j => loc j=false) :=
      fun hm => hi (Finset.mem_filter.mp hm).1
    cases hloc : loc i
    · rw [if_pos rfl,Finset.card_insert_of_notMem hh,← ih (i+1)]
      simp [centralWeakCount,Nat.add_comm]
    · rw [if_neg (by decide : (true:Bool)≠false),← ih (i+1)]
      simp [centralWeakCount]

private theorem intervalCrossCount_reindex (loc : ℕ → Bool) {u v : ℕ} (huv : u ≤ v)
    (rev : Bool) :
    let f (i : ℕ) := if rev then v-i else u+i
    ((Finset.Ico 0 (v-u+1)).filter (fun i => loc (f i)=false)).card=
      ((Finset.Ico u (v+1)).filter (fun i => loc i=false)).card := by
  dsimp only
  apply Finset.card_bij (fun i _ => if rev then v-i else u+i)
  · intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    have hb := (Finset.mem_Ico.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_,hl⟩
    cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  · intro i hi j hj he
    have hi' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
    have hj' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
    cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
  · intro j hj
    obtain ⟨hj,hl⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    cases rev
    · refine ⟨j-u,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),?_⟩,?_⟩
      · simpa only [Bool.false_eq_true,if_false,show u+(j-u)=j by omega] using hl
      · simp only [Bool.false_eq_true,if_false]; omega
    · refine ⟨v-j,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),?_⟩,?_⟩
      · simpa only [if_true,show v-(v-j)=j by omega] using hl
      · simp only [if_true]; omega

/-- On a central-sector interval the sign of the edge and median
selects which order reads the central coordinate increasingly. -/
theorem ExteriorWalk.central_interval_le_nine_plus_cross (W : ExteriorWalk C T n)
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r) (h12 : lam 1 ≤ lam 2) (hε : lam 0 ≤ 5/33)
    (loc : ℕ → Bool) (hLoc : ∀ i ≤ n,loc i=true → LocalSilhouette P U D (W.edge i))
    {u v j : ℕ} (huv : u ≤ v) (hv : v ≤ n) (hj : j%3≠0)
    (hs : ∀ i,u ≤ i → i ≤ v → smallSectorIndex (W.phase i)=j) :
    v-u+1 ≤ 9+((Finset.Ico u (v+1)).filter (fun i => loc i=false)).card := by
  let σ : ℝ := (-1:ℝ)^(j/3)
  let η : ℝ := if j%3=1 then σ else -σ
  have hσ : σ=1 ∨ σ= -1 := alternating_sign_eq (j/3)
  have hη : η=1 ∨ η= -1 := by
    unfold η
    split_ifs
    · exact hσ
    · rcases hσ with h|h <;> simp [h]
  have hCone (i : ℕ) (hi : u ≤ i) (hiv : i ≤ v) :
      inCentralCone η σ (C.hexProjected (fun _ => 0) (W.edge i)) := by
    obtain ⟨a,ha,he⟩ := W.edge_projected_smul (i := i) (hiv.trans hv)
    rw [he]
    apply inCentralCone_smul ha
    have H := inCentralCone_of_sector (W.phase_nonneg _ (hiv.trans hv)) (by rw [hs i hi hiv]; exact hj)
    dsimp only at H
    rwa [hs i hi hiv] at H
  let rev : Bool := decide ((-η*σ)= -1)
  have hSign : (-η*σ)=1 ∨ (-η*σ)= -1 := by
    rcases hη with h|h <;> rcases hσ with hh|hh <;> norm_num [h,hh]
  have hSign' : (-η*σ)=(if rev then -1 else 1) := by
    rcases hSign with h|h <;> simp [rev,h]
  let m := v-u
  let f (i : ℕ) := if rev then v-i else u+i
  let x (i : ℕ) := C.centralSlope η σ (W.edge (f i))
  let l (i : ℕ) := loc (f i)
  have hf (i : ℕ) (hi : i ≤ m) : u ≤ f i ∧ f i ≤ v := by
    unfold f
    split_ifs <;> unfold m at hi <;> omega
  have hRange (i : ℕ) (hi : i ≤ m) : 0 ≤ x i ∧ x i ≤ 16/3 := by
    obtain ⟨_,h₁,h₂,_,_⟩ := C.central_shape hη hσ (hCone _ (hf i hi).1 (hf i hi).2)
    exact ⟨h₁,h₂⟩
  have hA (i : ℕ) (hi : i < m) (t : ℝ) (ht : |t|≤lam 1/max α β) :
      let γ := baseEdgeTilt 1 2 t
      0≤(-η*σ)*projectedArea (C.hexProjected γ (W.edge (f i))) (C.hexProjected γ (W.edge (f (i+1)))) := by
    let γ := baseEdgeTilt 1 2 t
    have hG := baseEdgeTilt_sum 1 2 t
    have hAdm := B.admissible_base_edge_tilt (by decide : (1:Fin 3)≠2) t (by rw [min_eq_left h12]; exact ht)
    change 0≤(-η*σ)*projectedArea (C.hexProjected γ (W.edge (f i))) (C.hexProjected γ (W.edge (f (i+1))))
    cases hRev : rev
    · have he : f (i+1)=f i+1 := by unfold f; rw [hRev]; simp [Nat.add_assoc]
      have hh : f i < n := by have H := (hf (i+1) (by omega)).2; omega
      rw [hSign',hRev,he]
      simpa only [Bool.false_eq_true,if_false,one_mul] using W.weak_turn F B hh γ hG hAdm.1 hAdm.2
    · have he : f i=f (i+1)+1 := by
        unfold f
        rw [hRev]
        simp only [if_true]
        unfold m at hi
        omega
      have hh : f (i+1)<n := by have H := (hf i hi.le).2; omega
      rw [hSign',hRev,he,if_pos rfl,projectedArea_rev]
      simpa only [neg_one_mul,neg_neg] using W.weak_turn F B hh γ hG hAdm.1 hAdm.2
  have hUltra (i : ℕ) (hi : i < m) :
      ‖W.edge (f i)+W.edge (f (i+1))‖≤max ‖W.edge (f i)‖ ‖W.edge (f (i+1))‖ := by
    cases hRev : rev
    · have he : f (i+1)=f i+1 := by unfold f; rw [hRev]; simp [Nat.add_assoc]
      have hh : f i < n := by have H := (hf (i+1) (by omega)).2; omega
      simpa only [he] using W.ultratriangle F hh
    · have he : f i=f (i+1)+1 := by
        unfold f
        rw [hRev]
        simp only [if_true]
        unfold m at hi
        omega
      have hh : f (i+1)<n := by have H := (hf i hi.le).2; omega
      rw [he,add_comm,max_comm]
      exact W.ultratriangle F hh
  have hStep (i : ℕ) (hi : i < m) :=
    C.central_pair_growth B M h12 hε F.upper_span F.lower_span hη hσ
      (hCone _ (hf i hi.le).1 (hf i hi.le).2)
      (hCone _ (hf (i+1) hi).1 (hf (i+1) hi).2) (hUltra i hi) (hA i hi)
  have hMono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : x i ≤ x j := by
    induction j with
    | zero =>
      have he : i=0 := by omega
      exact le_of_eq (congrArg x he)
    | succ j ih =>
      by_cases he : i=j+1
      · exact le_of_eq (congrArg x he)
      · have H := (hStep j (by omega)).1
        have H' : x j ≤ x (j+1) := by
          have hp : 0 ≤ max (1/2:ℝ) (x j/2+1/4) := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left _ _)
          have hMul := mul_nonneg (by norm_num : (0:ℝ)≤41/100) hp
          change x j+(41/100)*max (1/2) (x j/2+1/4)≤x (j+1) at H
          linarith only [H,hMul]
        exact (ih (by omega) (by omega)).trans H'
  have hCross : centralWeakCount (edgeFlagsFrom l 0 (m+1))≤
      ((Finset.Ico u (v+1)).filter (fun i => loc i=false)).card := by
    rw [centralCrossCount_Ico,zero_add]
    exact (intervalCrossCount_reindex loc huv rev).le
  have H := central_run_edges_le_nine_plus_cross x l m _ hRange hMono
    (fun i hi => (hStep i hi).1) (fun i hi h => by
      have h₁ : l i=true ∧ l (i+1)=true := by
        cases hI : l i <;> cases hJ : l (i+1) <;> simp [hI,hJ] at h ⊢
      exact (hStep i hi).2 (hLoc _ ((hf i hi.le).2.trans hv) h₁.1)
        (hLoc _ ((hf (i+1) hi).2.trans hv) h₁.2)) hCross
  exact H

end TruthMines.FewDistances.ThreeDistance64
