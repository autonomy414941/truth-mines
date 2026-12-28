module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RegisterBellProduct

/-! Exact factorization of any consecutive set of noisy layers having
one fixed physical frame partition. The active frame matrices contain
all faults on their real nine data wires; all other wires undergo only
their independent Bell products, which can be moved to the stage
boundary without altering the active quantum operation. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameBatch {L lv r : ℕ} (hlv : lv+1+r=L)
    (A : (Fin (3^L) × Fin (9^lv)) → Matrix (ABNOut 9) (ABNOut 9) ℂ) :
    Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp) (A bp)).prod

theorem frameBatch_mul {L lv r : ℕ} (hlv : lv+1+r=L)
    (A B : (Fin (3^L) × Fin (9^lv)) → Matrix (ABNOut 9) (ABNOut 9) ℂ) :
    frameBatch hlv (fun bp => A bp*B bp)=frameBatch hlv A*frameBatch hlv B := by
  unfold frameBatch
  simp only [wireLift_mul]
  symm
  exact listProd_map_mul _ _ _ (nodup_shorFrameList _ _)
    (fun x y h => wireLift_comm_disjoint (frameWireEmbedding_disjoint hlv h) (A x) (B y))

theorem frameBatch_one {L lv r : ℕ} (hlv : lv+1+r=L) :
    frameBatch hlv (fun _ => 1)=1 := by
  unfold frameBatch
  simp [wireLift_one]

def inactiveBatch {L lv r : ℕ} (hlv : lv+1+r=L)
    (A : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  ((frameInactiveWireList hlv).map fun w => wireSingleOperator w (A w)).prod

private theorem singleQubitOperator_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOperator (A*B)=singleQubitOperator A*singleQubitOperator B := by
  classical
  ext x y
  unfold singleQubitOperator
  simp only [Matrix.of_apply,Matrix.mul_apply]
  let e : ABNOut 1 ≃ Fin 2 :=
    ⟨fun z => z 0,fun b _ => b,fun z => funext fun i => by
      have h : i=0 := Subsingleton.elim _ _
      subst i; rfl,fun b => rfl⟩
  exact (Fintype.sum_equiv e (fun z => A (x 0) (z 0)*B (z 0) (y 0))
    (fun b => A (x 0) b*B b (y 0)) (fun _ => rfl)).symm

private theorem singleQubitOperator_one : singleQubitOperator 1=1 := by
  classical
  ext x y
  unfold singleQubitOperator
  rw [Matrix.of_apply]
  have he : x 0=y 0 ↔ x=y := ⟨fun h => funext fun i => by
      have hi : i=0 := Subsingleton.elim _ _
      subst i; exact h,fun h => congrFun h 0⟩
  simp [Matrix.one_apply,he]

theorem wireSingleOperator_mul {n : ℕ} (i : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    wireSingleOperator i (A*B)=wireSingleOperator i A*wireSingleOperator i B := by
  unfold wireSingleOperator
  rw [singleQubitOperator_mul,wireLift_mul]

theorem wireSingleOperator_one {n : ℕ} (i : Fin n) :
    wireSingleOperator i 1=1 := by
  unfold wireSingleOperator
  rw [singleQubitOperator_one,wireLift_one]

theorem inactiveBatch_mul {L lv r : ℕ} (hlv : lv+1+r=L)
    (A B : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    inactiveBatch hlv (fun w => A w*B w)=inactiveBatch hlv A*inactiveBatch hlv B := by
  unfold inactiveBatch
  simp only [wireSingleOperator_mul]
  symm
  exact listProd_map_mul _ _ _ ((List.nodup_finRange _).filter _)
    (fun x y h => wireSingleOperator_comm x y h (A x) (B y))

theorem inactiveBatch_one {L lv r : ℕ} (hlv : lv+1+r=L) :
    inactiveBatch hlv (fun _ => 1)=1 := by
  unfold inactiveBatch
  simp [wireSingleOperator_one]

theorem frameBatch_inactive_comm {L lv r : ℕ} (hlv : lv+1+r=L)
    (A : (Fin (3^L) × Fin (9^lv)) → Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (B : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    frameBatch hlv A*inactiveBatch hlv B=inactiveBatch hlv B*frameBatch hlv A := by
  unfold inactiveBatch
  symm
  apply listProd_map_right_comm
  intro w hw
  symm
  unfold frameBatch
  apply listProd_map_right_comm
  intro bp _
  exact wireLift_comm_disjoint
    (fun i _ h => (mem_frameInactiveWireList hlv w).1 hw ((mem_frameActiveWireList hlv w).2 ⟨bp,i,h⟩))
    (A bp) (singleQubitOperator (B w))

/-- A noisy physical step, regrouped without changing the operator. -/
theorem noisyFrameStep_eq {L lv r : ℕ} (hlv : lv+1+r=L)
    (U : Matrix (ABNOut 9) (ABNOut 9) ℂ) (P : Fin (ftConcatM L) → ABNBellLabel) :
    allFrameLift hlv U * bellPauliStringOp P =
      frameBatch hlv (fun bp => U*bellPauliStringOp (fun i => P (frameWireEmbedding hlv bp i))) *
        inactiveBatch hlv (fun w => (P w).pauliMat) := by
  rw [bellPauliStringOp_frame_split hlv P]
  have he : allFrameLift hlv U=frameBatch hlv (fun _ => U) := rfl
  have hn : frameNoiseBatch hlv P=frameBatch hlv (fun bp =>
      bellPauliStringOp (fun i => P (frameWireEmbedding hlv bp i))) := rfl
  rw [he,hn,←mul_assoc,←frameBatch_mul]
  rfl

/-- Ordered product of real noisy operations, using one fixed family
of active frames. The ideal layer operators can vary at each step. -/
def noisyFrameStage {L lv r : ℕ} (hlv : lv+1+r=L)
    (U : ℕ → Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) : ℕ → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ
  | 0 => 1
  | s+1 => allFrameLift hlv (U s) * bellPauliStringOp (P s) * noisyFrameStage hlv U P s

def localNoisyFrameStage (U : ℕ → Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (P : ℕ → Fin 9 → ABNBellLabel) : ℕ → Matrix (ABNOut 9) (ABNOut 9) ℂ
  | 0 => 1
  | s+1 => U s * bellPauliStringOp (P s) * localNoisyFrameStage U P s

def idleBellStage {n : ℕ} (P : ℕ → Fin n → ABNBellLabel) :
    ℕ → Fin n → Matrix (Fin 2) (Fin 2) ℂ
  | 0,_ => 1
  | s+1,w => (P s w).pauliMat * idleBellStage P s w

/-- Actual noisy stage is precisely the tensor of noisy frame stages
and the one-wire spectator products. -/
theorem noisyFrameStage_factor {L lv r : ℕ} (hlv : lv+1+r=L)
    (U : ℕ → Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (s : ℕ) :
    noisyFrameStage hlv U P s =
      frameBatch hlv (fun bp => localNoisyFrameStage U
        (fun j i => P j (frameWireEmbedding hlv bp i)) s)*
        inactiveBatch hlv (idleBellStage P s) := by
  induction s with
  | zero =>
    change 1=frameBatch hlv (fun _ => 1)*inactiveBatch hlv (fun _ => 1)
    rw [frameBatch_one,inactiveBatch_one,mul_one]
  | succ s ih =>
    rw [noisyFrameStage,noisyFrameStep_eq,ih]
    have hc := frameBatch_inactive_comm hlv
      (fun bp => localNoisyFrameStage U (fun j i => P j (frameWireEmbedding hlv bp i)) s)
      (fun w => (P s w).pauliMat)
    rw [mul_assoc,←mul_assoc (inactiveBatch hlv _) (frameBatch hlv _),←hc,mul_assoc,
      ←inactiveBatch_mul,←mul_assoc,←frameBatch_mul]
    rfl

/-- A clean real active-frame stage is its actual ideal operator
product, for every input and every spectator fault trajectory. -/
theorem localNoisyFrameStage_clean
    (U : ℕ → Matrix (ABNOut 9) (ABNOut 9) ℂ) (P : ℕ → Fin 9 → ABNBellLabel)
    (s : ℕ) (h : ∀ j<s,∀ k,P j k=.bI) :
    localNoisyFrameStage U P s=localNoisyFrameStage U (fun _ _ => .bI) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [localNoisyFrameStage,ih (fun j hj => h j (by omega))]
    have he : P s=fun _ => .bI := funext (h s (by omega))
    rw [he]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
