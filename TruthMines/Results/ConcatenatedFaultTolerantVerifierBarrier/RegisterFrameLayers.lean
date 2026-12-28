module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RegisterGateLift

/-! Exact decomposition of each scheduled physical frame layer into
operators on its nine actual data representatives. Identity padding
and the Hadamard spectator dummies do not alter the mathematical
unitary. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameWireEmbedding {L lv r : ℕ} (hlv : lv+1+r=L)
    (bp : Fin (3^L) × Fin (9^lv)) : Fin 9 ↪ Fin (ftConcatM L) :=
  ⟨fun k => localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 k),
    fun _ _ h => (Prod.mk.inj (Prod.mk.inj
      (injective_shorActiveCodeIdx hlv (injective_localConcatDataIdx L h))).2).2⟩

theorem frameWireEmbedding_disjoint {L lv r : ℕ} (hlv : lv+1+r=L)
    {bp cq : Fin (3^L) × Fin (9^lv)} (h : bp≠cq) :
    WireDisjoint (frameWireEmbedding hlv bp) (frameWireEmbedding hlv cq) := by
  intro i j he
  have hh := @injective_shorActiveCodeIdx L lv r hlv (bp.1,bp.2,i) (cq.1,cq.2,j)
    (injective_localConcatDataIdx L he)
  exact h (Prod.ext (Prod.mk.inj hh).1 (Prod.mk.inj (Prod.mk.inj hh).2).1)

/-- Controlled-gate product on an ordered list of physical pairs, with
the identity in the irrelevant repeated-wire case. -/
def pairCtrlOperator {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin n × Fin n) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  if h : p.1≠p.2 then abnGateUnitary ⟨p.1,p.2,h,gateCtrl1 W⟩ else 1

def pairCtrlProduct {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (ps : List (Fin n × Fin n)) :
    Matrix (ABNOut n) (ABNOut n) ℂ := (ps.map (pairCtrlOperator W)).prod

theorem abnLayerUnitary_ctrl_eq_product {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ)
    (ps : List (Fin n × Fin n)) (hn : ∀ p∈ps, p.1≠p.2) :
    abnLayerUnitary (mkCtrlGateList W ps hn)=pairCtrlProduct W ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change abnGateUnitary ⟨p.1,p.2,hn p List.mem_cons_self,gateCtrl1 W⟩ *
      abnLayerUnitary (mkCtrlGateList W ps _) =
      pairCtrlOperator W p * pairCtrlProduct W ps
    rw [ih]
    unfold pairCtrlOperator
    rw [dite_eq_left (hn p List.mem_cons_self)]

theorem wireLift_pairCtrl {n k : ℕ} (e : Fin k ↪ Fin n) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (p : Fin k × Fin k) :
    wireLift e (pairCtrlOperator W p)=pairCtrlOperator W (e p.1,e p.2) := by
  by_cases h : p.1≠p.2
  · unfold pairCtrlOperator
    rw [dite_eq_left h,dite_eq_left (fun he => h (e.injective he)),wireLift_gate]
    rfl
  · push Not at h
    unfold pairCtrlOperator
    rw [dite_eq_right (not_ne_iff.mpr h),dite_eq_right (not_ne_iff.mpr (congrArg e h)),wireLift_one]

theorem wireLift_ctrlProduct {n k : ℕ} (e : Fin k ↪ Fin n) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (ps : List (Fin k × Fin k)) :
    wireLift e (pairCtrlProduct W ps)=pairCtrlProduct W (ps.map fun p => (e p.1,e p.2)) := by
  induction ps with
  | nil => exact wireLift_one e
  | cons p ps ih =>
    change wireLift e (pairCtrlOperator W p*pairCtrlProduct W ps) =
      pairCtrlOperator W (e p.1,e p.2) * pairCtrlProduct W (ps.map fun p => (e p.1,e p.2))
    rw [wireLift_mul,wireLift_pairCtrl,ih]

private theorem pairCtrlProduct_append {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ)
    (ps qs : List (Fin n × Fin n)) :
    pairCtrlProduct W (ps++qs)=pairCtrlProduct W ps *pairCtrlProduct W qs := by
  simp [pairCtrlProduct,List.map_append,List.prod_append]

theorem frameCtrl_flatten {L lv r : ℕ} (hlv : lv+1+r=L)
    (W : Matrix (Fin 2) (Fin 2) ℂ) (ps : List (Fin 9 × Fin 9)) :
    pairCtrlProduct W (shorFrameCnotPairs hlv ps) =
      ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp)
        (pairCtrlProduct W ps)).prod := by
  unfold shorFrameCnotPairs
  generalize shorFrameList L lv = bs
  induction bs with
  | nil => rfl
  | cons bp bs ih =>
    rw [List.flatMap_cons,pairCtrlProduct_append,ih,List.map_cons,List.prod_cons,wireLift_ctrlProduct]
    rfl

/-- Actual CNOT frame layer equals exactly the product of local frame
CNOT products, with no nontrivial action on spectators. -/
theorem shorFrameCnotLayer_wireLift {L lv r : ℕ} (hlv : lv+1+r=L)
    (ps : List (Fin 9 × Fin 9)) (hp : ∀ p∈ps,p.1≠p.2) :
    abnLayerUnitary (shorFrameCnotLayer hlv ps hp)=
      ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp)
        (pairCtrlProduct pauliXMat ps)).prod := by
  unfold shorFrameCnotLayer
  rw [abnLayerUnitary_padDisjointGates,abnLayerUnitary_ctrl_eq_product,frameCtrl_flatten]

def frameHadamardProduct (ks : List (Fin 9)) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  (ks.map (fun k => wireSingleOperator k hadamard1Q)).prod

private theorem abnLayerUnitary_hadamard_eq_product {n : ℕ}
    (ps : List (Fin n × Fin n)) (hn : ∀ p∈ps, p.1≠p.2) :
    abnLayerUnitary (mkHadamardGateList ps hn)=
      (ps.map (fun p => wireSingleOperator p.1 hadamard1Q)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change abnGateUnitary ⟨p.1,p.2,hn p List.mem_cons_self,gateHadamardLeft⟩ *
      abnLayerUnitary (mkHadamardGateList ps _) =
      wireSingleOperator p.1 hadamard1Q * (ps.map (fun p => wireSingleOperator p.1 hadamard1Q)).prod
    rw [ih,abnGateUnitary_hadamardLeft_single _ rfl]

private theorem wireLift_hadamardProduct {n : ℕ} (e : Fin 9 ↪ Fin n) (ks : List (Fin 9)) :
    wireLift e (frameHadamardProduct ks)=(ks.map (fun i => wireSingleOperator (e i) hadamard1Q)).prod := by
  induction ks with
  | nil => exact wireLift_one e
  | cons i ks ih =>
    change wireLift e (wireSingleOperator i hadamard1Q * frameHadamardProduct ks) =
      wireSingleOperator (e i) hadamard1Q * (ks.map (fun i => wireSingleOperator (e i) hadamard1Q)).prod
    rw [wireLift_mul,wireLift_single,ih]

theorem shorFrameHadamardLayer_wireLift {L lv r : ℕ} (hlv : lv+1+r=L) (ks : List (Fin 9)) :
    abnLayerUnitary (shorFrameHadamardLayer hlv ks)=
      ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp)
        (frameHadamardProduct ks)).prod := by
  unfold shorFrameHadamardLayer
  rw [abnLayerUnitary_padDisjointGates,abnLayerUnitary_hadamard_eq_product]
  unfold shorFrameHadamardPairs
  generalize shorFrameList L lv = bs
  induction bs with
  | nil => rfl
  | cons bp bs ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons,
      wireLift_hadamardProduct,List.map_map]
    rfl

private theorem maj3StepPairs_frame {L lv r : ℕ} (hlv : lv+1+r=L)
    (step : Fin 7) (ts : List (Fin 9 × Fin 9 × Fin 9)) :
    maj3StepPairs step (shorFrameTriples hlv ts) =
      shorFrameCnotPairs hlv (maj3StepPairs step ts) := by
  fin_cases step <;> unfold maj3StepPairs shorFrameTriples shorFrameCnotPairs <;>
    simp only [List.map_flatMap,List.map_map] <;> rfl

def frameMajorityStep (step : Fin 7) (ts : List (Fin 9 × Fin 9 × Fin 9)) :
    Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  pairCtrlProduct (maj3StepTargetMat step) (maj3StepPairs step ts)

/-- Every physical Barenco majority layer is the product of its actual
nine-wire lifts. This holds for arbitrary input states. -/
theorem shorFrameMajorityLayer_wireLift {L lv r : ℕ} (hlv : lv+1+r=L)
    (step : Fin 7) (ts : List (Fin 9 × Fin 9 × Fin 9))
    (ht : DisjointWireTriples (shorFrameTriples hlv ts)) :
    abnLayerUnitary (maj3StepLayer (ftConcatM L) step (shorFrameTriples hlv ts) ht) =
      ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp)
        (frameMajorityStep step ts)).prod := by
  unfold maj3StepLayer frameMajorityStep
  rw [abnLayerUnitary_padDisjointGates,abnLayerUnitary_ctrl_eq_product,maj3StepPairs_frame,
    frameCtrl_flatten]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
