module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.BranchProbability

/-! The seven-layer reversible majority gates at each physical
ternary-tree level form disjoint genuine three-wire registers.
A clean triple maps its actual three input bits to their majority
on the retained first wire, independently of all other registers. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def majBranch {L : ℕ} (j : Fin L) (q : Fin (3^(L-1-j.1))) (k : Fin 3) : Fin (3^L) :=
  ⟨(3*q.1+k.1)*3^j.1,by
    have hpow : 3^(L-1-j.1)*3^(j.1+1)=3^L := by
      rw [←Nat.pow_add]; congr 1; have := j.2; omega
    have hq := q.2
    have hk := k.2
    have hp : 0<3^j.1 := by positivity
    have hm := Nat.mul_lt_mul_of_pos_right (show 3*q.1+k.1<3*3^(L-1-j.1) by omega) hp
    rw [Nat.pow_succ] at hpow
    calc
      _ < (3*3^(L-1-j.1))*3^j.1 := hm
      _ = _ := by rw [←hpow]; ring⟩

theorem majBranch_injective {L : ℕ} (j : Fin L) :
    Function.Injective (Function.uncurry (majBranch j)) := by
  rintro ⟨q,k⟩ ⟨p,i⟩ he
  have hv := congrArg Fin.val he
  change (3*q.1+k.1)*3^j.1=(3*p.1+i.1)*3^j.1 at hv
  have hn : 3^j.1≠0 := by positivity
  have hs : 3*q.1+k.1=3*p.1+i.1 := mul_right_cancel₀ hn hv
  have hk := k.2
  have hi := i.2
  refine Prod.ext ?_ ?_
  · apply Fin.ext
    change q.1=p.1
    omega
  · apply Fin.ext
    change k.1=i.1
    omega

def majEmbedding {L : ℕ} (j : Fin L) (q : Fin (3^(L-1-j.1))) : Fin 3 ↪ Fin (ftConcatM L) :=
  ⟨fun k => localBranchRootIdx L (majBranch j q k),fun _ _ h =>
    (Prod.mk.inj (majBranch_injective j (injective_localBranchRootIdx L h))).2⟩

theorem majEmbedding_disjoint {L : ℕ} (j : Fin L) {q p : Fin (3^(L-1-j.1))} (h : q≠p) :
    WireDisjoint (majEmbedding j q) (majEmbedding j p) := by
  intro k i he
  exact h (Prod.mk.inj (majBranch_injective j (injective_localBranchRootIdx L he))).1

def majRegisterGroup {L : ℕ} (j : Fin L) :
    RegisterGroup (Fin (3^(L-1-j.1))) (ftConcatM L) 3 :=
  ⟨majEmbedding j,List.finRange _,List.nodup_finRange _,fun _ _ h => majEmbedding_disjoint j h⟩

theorem majTreeLevelTriples_eq {L : ℕ} (j : Fin L) :
    maj3TreeLevelTriples L (localBranchRootIdx L) j.1 =
      (List.finRange (3^(L-1-j.1))).map (fun q => (majEmbedding j q 0,majEmbedding j q 1,majEmbedding j q 2)) := by
  unfold maj3TreeLevelTriples
  rw [dite_eq_left j.2]
  apply List.map_congr_left
  intro q _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals apply congrArg (localBranchRootIdx L)
  all_goals apply Fin.ext
  all_goals simp only [majBranch,Nat.pow_succ]
  all_goals norm_num
  all_goals ring

def majLocalPair (s : Fin 7) : Fin 3 × Fin 3 :=
  match s.1 with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (2,0)
  | 3 => (1,2)
  | 4 => (2,0)
  | 5 => (1,2)
  | _ => (1,0)

def majLocalIdeal (s : ℕ) : Matrix (ABNOut 3) (ABNOut 3) ℂ :=
  if hs : s<7 then pairCtrlOperator (maj3StepTargetMat ⟨s,hs⟩) (majLocalPair ⟨s,hs⟩) else 1

theorem majGroup_layer {L : ℕ} (j : Fin L) (s : Fin 7) :
    abnLayerUnitary (maj3StepLayer (ftConcatM L) s
      (maj3TreeLevelTriples L (localBranchRootIdx L) j.1)
      (disjointWireTriples_maj3TreeLevelTriples L (injective_localBranchRootIdx L) j.1)) =
      (majRegisterGroup j).batch (fun _ => majLocalIdeal s.1) := by
  unfold maj3StepLayer
  rw [abnLayerUnitary_padDisjointGates,abnLayerUnitary_ctrl_eq_product,majTreeLevelTriples_eq]
  unfold RegisterGroup.batch wireFamilyProduct majRegisterGroup majLocalIdeal
  rw [dite_eq_left s.2]
  simp only [wireLift_pairCtrl]
  unfold pairCtrlProduct
  fin_cases s <;> simp only [maj3StepPairs,majLocalPair,List.map_map,Function.comp_def]

def majStageStart {L : ℕ} (j : Fin L) : ℕ := 22*L+6+7*j.1

theorem majActualLayer {L : ℕ} (inst : Bool) (j : Fin L) (s : ℕ) (hs : s<7) :
    abnLayerUnitary (localConcatLayerNat inst L (majStageStart j+s)) =
      (majRegisterGroup j).batch (fun _ => majLocalIdeal s) := by
  have hj := j.2
  unfold localConcatLayerNat majStageStart
  have h0 : (22*L+6+7*j.1+s:ℕ)≠0 := by omega
  have h1 : ¬22*L+6+7*j.1+s≤6*L := by omega
  have h2 : (22*L+6+7*j.1+s:ℕ)≠6*L+1 := by omega
  have h3 : (22*L+6+7*j.1+s:ℕ)≠6*L+2 := by omega
  have h4 : (22*L+6+7*j.1+s:ℕ)≠6*L+3 := by omega
  have h5 : ¬22*L+6+7*j.1+s<22*L+4 := by omega
  have h6 : (22*L+6+7*j.1+s:ℕ)≠22*L+4 := by omega
  have h7 : (22*L+6+7*j.1+s:ℕ)≠22*L+5 := by omega
  have h8 : 22*L+6+7*j.1+s<29*L+6 := by omega
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,↓reduceDIte,ite_false,ite_true]
  have he : 22*L+6+7*j.1+s-(22*L+6)=7*j.1+s := by omega
  rw [he]
  unfold maj3TreeLayer
  have hd : (7*j.1+s)/7=j.1 := by omega
  have hm : (7*j.1+s)%7=s := by omega
  have hh : (⟨(7*j.1+s)%7,Nat.mod_lt _ (by decide)⟩ : Fin 7)=⟨s,hs⟩ := Fin.ext hm
  have hp : ((7*j.1+s)/7,(⟨(7*j.1+s)%7,Nat.mod_lt _ (by decide)⟩ : Fin 7)) =
      (j.1,⟨s,hs⟩) := Prod.ext hd hh
  have he' := congrArg (fun v : ℕ × Fin 7 => abnLayerUnitary (maj3StepLayer (ftConcatM L) v.2
    (maj3TreeLevelTriples L (localBranchRootIdx L) v.1)
    (disjointWireTriples_maj3TreeLevelTriples L (injective_localBranchRootIdx L) v.1)))
    hp
  exact he'.trans (majGroup_layer j ⟨s,hs⟩)

def majLocalMatrix {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (q : Fin (3^(L-1-j.1))) : Matrix (ABNOut 3) (ABNOut 3) ℂ :=
  registerGroupLocalStage majLocalIdeal (fun s i => P (majStageStart j+s) (majEmbedding j q i)) 7

theorem localBellRange_maj_factor {L : ℕ} (inst : Bool) (j : Fin L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    localBellRange inst P (majStageStart j) 7 =
      (majRegisterGroup j).batch (majLocalMatrix j P)*(majRegisterGroup j).idle
        (idleBellStage (fun t => P (majStageStart j+t)) 7) := by
  have he : ∀ s≤7,localBellRange inst P (majStageStart j) s =
      (majRegisterGroup j).noisyStage (fun s _ => majLocalIdeal s) (fun t => P (majStageStart j+t)) s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [localBellRange,RegisterGroup.noisyStage,ih (by omega),majActualLayer inst j s (by omega)]
  rw [he 7 (le_refl _),RegisterGroup.noisyStage_factor]
  rfl

def majIdealProduct : ℕ → Matrix (ABNOut 3) (ABNOut 3) ℂ
  | 0 => 1
  | s+1 => majLocalIdeal s*majIdealProduct s

theorem majLocalMatrix_clean {L : ℕ} (j : Fin L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (q : Fin (3^(L-1-j.1)))
    (h : ∀ s<7,∀ k,P (majStageStart j+s) (majEmbedding j q k)=.bI) :
    majLocalMatrix j P q=majIdealProduct 7 := by
  unfold majLocalMatrix
  suffices hh : ∀ s≤7,registerGroupLocalStage majLocalIdeal
      (fun s i => P (majStageStart j+s) (majEmbedding j q i)) s=majIdealProduct s from hh 7 (le_refl _)
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [registerGroupLocalStage,majIdealProduct,funext (h s (by omega)),bellPauliStringOp_bI,mul_one,ih (by omega)]

private theorem singleTriple_disjoint : DisjointWireTriples ([(0,1,2)] : List (Fin 3 × Fin 3 × Fin 3)) := by
  unfold DisjointWireTriples
  decide

private theorem majSingle_ideal (s : Fin 7) :
    majLocalIdeal s.1=abnLayerUnitary (maj3StepLayer 3 s [(0,1,2)] singleTriple_disjoint) := by
  unfold majLocalIdeal maj3StepLayer
  rw [dite_eq_left s.2,abnLayerUnitary_padDisjointGates,abnLayerUnitary_ctrl_eq_product]
  fin_cases s <;> simp [pairCtrlProduct,maj3StepPairs,majLocalPair]

theorem majIdealProduct_entry (x y : ABNOut 3) (h : y 0≠maj3 (x 0) (x 1) (x 2)) :
    majIdealProduct 7 y x=0 := by
  have hh := congrFun (seven_step_maj3_mulVec_abnBasisKet (m:=3) [(0,1,2)] singleTriple_disjoint x) y
  simp only [Matrix.mulVec_mulVec] at hh
  have hi : (majIdealProduct 7 *ᵥ abnBasisKet x) y =
      abnBasisKet (applyMaj3Triples [(0,1,2)] x) y := by
    simp only [majIdealProduct]
    rw [show majLocalIdeal 6=abnLayerUnitary (maj3StepLayer 3 6 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 6,
      show majLocalIdeal 5=abnLayerUnitary (maj3StepLayer 3 5 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 5,
      show majLocalIdeal 4=abnLayerUnitary (maj3StepLayer 3 4 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 4,
      show majLocalIdeal 3=abnLayerUnitary (maj3StepLayer 3 3 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 3,
      show majLocalIdeal 2=abnLayerUnitary (maj3StepLayer 3 2 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 2,
      show majLocalIdeal 1=abnLayerUnitary (maj3StepLayer 3 1 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 1,
      show majLocalIdeal 0=abnLayerUnitary (maj3StepLayer 3 0 [(0,1,2)] singleTriple_disjoint) from majSingle_ideal 0,
      mul_one]
    exact hh
  rw [entry_eq_mulVec_basis] at hi
  rw [hi]
  have hn : y≠applyMaj3Triples [(0,1,2)] x := by
    intro he
    apply h
    rw [he]
    exact (applyMaj3Triples_mem [(0,1,2)] singleTriple_disjoint x (0,1,2) (by simp)).1
  simp [abnBasisKet,hn]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
