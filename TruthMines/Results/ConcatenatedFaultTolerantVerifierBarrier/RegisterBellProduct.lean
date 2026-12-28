module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.DisjointRegisterProduct

/-! Independent Bell noise is exactly the product of its single-wire
operators. It may be regrouped according to the physical frame
partition, without assuming separability of the quantum state. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def wireBellProduct {n : ℕ} (P : Fin n → ABNBellLabel) (ws : List (Fin n)) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  (ws.map fun i => wireSingleOperator i (P i).pauliMat).prod

theorem bellPauliStringOp_eq_wireBellProduct {n : ℕ} (P : Fin n → ABNBellLabel) :
    bellPauliStringOp P=wireBellProduct P (List.finRange n) := by
  classical
  ext x y
  change bellPauliStringOp P x y =
    wireFamilyProduct (d:=fun _ : Fin n => 1) registerSingle
      (fun i => singleQubitOperator (P i).pauliMat) (List.finRange n) x y
  rw [wireFamilyProduct_apply_cover _ _ (fun i j hij _ _ => hij) _ (List.nodup_finRange n)]
  · unfold bellPauliStringOp
    rw [Matrix.of_apply,Fin.prod_univ_def]
    rfl
  · intro j
    exact ⟨j,by simp,0,rfl⟩

theorem wireBellProduct_append {n : ℕ} (P : Fin n → ABNBellLabel) (ws vs : List (Fin n)) :
    wireBellProduct P (ws++vs)=wireBellProduct P ws*wireBellProduct P vs := by
  simp [wireBellProduct,List.map_append,List.prod_append]

theorem wireBellProduct_perm {n : ℕ} (P : Fin n → ABNBellLabel)
    {ws vs : List (Fin n)} (hp : ws.Perm vs) (hn : ws.Nodup) :
    wireBellProduct P ws=wireBellProduct P vs := by
  induction hp with
  | nil => rfl
  | @cons i ws vs hp ih =>
    change wireSingleOperator i (P i).pauliMat*wireBellProduct P ws =
      wireSingleOperator i (P i).pauliMat*wireBellProduct P vs
    rw [ih (List.nodup_cons.1 hn).2]
  | @swap i j ws =>
    have hij : i≠j := by
      intro h
      subst j
      exact (List.nodup_cons.1 hn).1 List.mem_cons_self
    change wireSingleOperator j (P j).pauliMat *
      (wireSingleOperator i (P i).pauliMat * wireBellProduct P ws) =
        wireSingleOperator i (P i).pauliMat *
          (wireSingleOperator j (P j).pauliMat * wireBellProduct P ws)
    rw [←mul_assoc,wireSingleOperator_comm j i hij.symm, mul_assoc]
  | @trans ws mid vs h₁ h₂ ih₁ ih₂ =>
    rw [ih₁ hn,ih₂ (h₁.nodup_iff.1 hn)]

theorem wireLift_wireBellProduct {n k : ℕ} (e : Fin k ↪ Fin n) (P : Fin n → ABNBellLabel)
    (ws : List (Fin k)) :
    wireLift e (wireBellProduct (fun i => P (e i)) ws)=wireBellProduct P (ws.map e) := by
  induction ws with
  | nil => exact wireLift_one e
  | cons i ws ih =>
    change wireLift e (wireSingleOperator i (P (e i)).pauliMat *
      wireBellProduct (fun i => P (e i)) ws) =
        wireSingleOperator (e i) (P (e i)).pauliMat*wireBellProduct P (ws.map e)
    rw [wireLift_mul,wireLift_single,ih]

theorem wireLift_bell {n k : ℕ} (e : Fin k ↪ Fin n) (P : Fin n → ABNBellLabel) :
    wireLift e (bellPauliStringOp (fun i => P (e i))) =
      wireBellProduct P ((List.finRange k).map e) := by
  rw [bellPauliStringOp_eq_wireBellProduct,wireLift_wireBellProduct]

def frameActiveWireList {L lv r : ℕ} (hlv : lv+1+r=L) : List (Fin (ftConcatM L)) :=
  (shorFrameList L lv).flatMap fun bp => (List.finRange 9).map (frameWireEmbedding hlv bp)

theorem frameActiveWireList_nodup {L lv r : ℕ} (hlv : lv+1+r=L) :
    (frameActiveWireList hlv).Nodup := by
  unfold frameActiveWireList
  rw [List.nodup_flatMap]
  refine ⟨fun bp _ => (List.nodup_finRange 9).map (frameWireEmbedding hlv bp).injective,?_⟩
  refine (nodup_shorFrameList L lv).imp fun {bp cq} hne w hb hc => ?_
  obtain ⟨i,_,hi⟩ := List.mem_map.1 hb
  obtain ⟨j,_,hj⟩ := List.mem_map.1 hc
  exact frameWireEmbedding_disjoint hlv hne i j (hi.trans hj.symm)

theorem mem_frameActiveWireList {L lv r : ℕ} (hlv : lv+1+r=L) (w : Fin (ftConcatM L)) :
    w∈frameActiveWireList hlv ↔ ∃ bp k, frameWireEmbedding hlv bp k=w := by
  unfold frameActiveWireList
  constructor
  · intro h
    obtain ⟨bp,_,h⟩ := List.mem_flatMap.1 h
    obtain ⟨k,_,hk⟩ := List.mem_map.1 h
    exact ⟨bp,k,hk⟩
  · rintro ⟨bp,k,rfl⟩
    exact List.mem_flatMap.2 ⟨bp,mem_shorFrameList L lv bp,
      List.mem_map.2 ⟨k,by simp,rfl⟩⟩

def frameInactiveWireList {L lv r : ℕ} (hlv : lv+1+r=L) : List (Fin (ftConcatM L)) :=
  (List.finRange (ftConcatM L)).filter fun w => decide (w∉frameActiveWireList hlv)

theorem mem_frameInactiveWireList {L lv r : ℕ} (hlv : lv+1+r=L) (w : Fin (ftConcatM L)) :
    w∈frameInactiveWireList hlv ↔ w∉frameActiveWireList hlv := by
  simp [frameInactiveWireList]

theorem frameWireLists_perm {L lv r : ℕ} (hlv : lv+1+r=L) :
    (List.finRange (ftConcatM L)).Perm (frameActiveWireList hlv++frameInactiveWireList hlv) := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange _)
  · rw [List.nodup_append]
    refine ⟨frameActiveWireList_nodup hlv,?_,?_⟩
    · exact (List.nodup_finRange _).filter _
    · intro w hw v hv he
      subst v
      exact (mem_frameInactiveWireList hlv w).1 hv hw
  · ext w
    simp only [List.mem_toFinset,List.mem_append,mem_frameInactiveWireList,List.mem_finRange,true_iff]
    exact Classical.em _

def frameNoiseBatch {L lv r : ℕ} (hlv : lv+1+r=L) (P : Fin (ftConcatM L) → ABNBellLabel) :
    Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp)
    (bellPauliStringOp (fun i => P (frameWireEmbedding hlv bp i)))).prod

theorem frameNoiseBatch_eq_wireBellProduct {L lv r : ℕ} (hlv : lv+1+r=L)
    (P : Fin (ftConcatM L) → ABNBellLabel) :
    frameNoiseBatch hlv P=wireBellProduct P (frameActiveWireList hlv) := by
  unfold frameNoiseBatch frameActiveWireList
  generalize shorFrameList L lv=bs
  induction bs with
  | nil => rfl
  | cons bp bs ih =>
    rw [List.map_cons,List.prod_cons,List.flatMap_cons,wireBellProduct_append,ih,wireLift_bell]

/-- Exact active-frame/spectator factorization of every Bell noise
layer for the original block schedule. -/
theorem bellPauliStringOp_frame_split {L lv r : ℕ} (hlv : lv+1+r=L)
    (P : Fin (ftConcatM L) → ABNBellLabel) :
    bellPauliStringOp P=frameNoiseBatch hlv P*wireBellProduct P (frameInactiveWireList hlv) := by
  rw [bellPauliStringOp_eq_wireBellProduct,frameNoiseBatch_eq_wireBellProduct,←wireBellProduct_append]
  exact wireBellProduct_perm P (frameWireLists_perm hlv) (List.nodup_finRange _)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
