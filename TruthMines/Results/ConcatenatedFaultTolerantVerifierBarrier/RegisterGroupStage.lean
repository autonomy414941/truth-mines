module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FullSingleBatch

/-! Exact noisy stages for any genuine disjoint family of physical wire
registers (in particular the middle data/witness pairs). The complement
is an independent single-wire tensor and can be retained explicitly. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

structure RegisterGroup (α : Type*) (n k : ℕ) where
  embedding : α → Fin k ↪ Fin n
  members : List α
  nodup : members.Nodup
  disjoint : WireFamilyDisjoint (d:=fun _ : α => k) embedding

def RegisterGroup.activeWires {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) : List (Fin n) :=
  G.members.flatMap fun a => (List.finRange k).map (G.embedding a)

theorem RegisterGroup.active_nodup {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) :
    G.activeWires.Nodup := by
  unfold RegisterGroup.activeWires
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_finRange k).map (G.embedding a).injective,?_⟩
  refine G.nodup.imp fun {a b} h w ha hb => ?_
  obtain ⟨i,_,hi⟩ := List.mem_map.1 ha
  obtain ⟨j,_,hj⟩ := List.mem_map.1 hb
  exact G.disjoint a b h i j (hi.trans hj.symm)

theorem RegisterGroup.mem_active {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) (w : Fin n) :
    w∈G.activeWires ↔ ∃ a∈G.members, ∃ i, G.embedding a i=w := by
  unfold RegisterGroup.activeWires
  constructor
  · intro h
    obtain ⟨a,ha,hi⟩ := List.mem_flatMap.1 h
    obtain ⟨i,_,he⟩ := List.mem_map.1 hi
    exact ⟨a,ha,i,he⟩
  · rintro ⟨a,ha,i,rfl⟩
    exact List.mem_flatMap.2 ⟨a,ha,List.mem_map.2 ⟨i,by simp,rfl⟩⟩

def RegisterGroup.inactiveWires {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) : List (Fin n) :=
  (List.finRange n).filter fun w => decide (w∉G.activeWires)

theorem RegisterGroup.mem_inactive {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) (w : Fin n) :
    w∈G.inactiveWires ↔ w∉G.activeWires := by simp [RegisterGroup.inactiveWires]

theorem RegisterGroup.wireLists_perm {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) :
    (List.finRange n).Perm (G.activeWires++G.inactiveWires) := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange _)
  · rw [List.nodup_append]
    refine ⟨G.active_nodup,(List.nodup_finRange n).filter _,?_⟩
    intro w hw v hv he
    subst v
    exact (G.mem_inactive _).1 hv hw
  · ext w
    simp only [List.mem_toFinset,List.mem_append,RegisterGroup.mem_inactive,List.mem_finRange,true_iff]
    exact Classical.em _

def RegisterGroup.batch {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : α → Matrix (ABNOut k) (ABNOut k) ℂ) : Matrix (ABNOut n) (ABNOut n) ℂ :=
  wireFamilyProduct (d:=fun _ => k) G.embedding A G.members

def RegisterGroup.idle {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ABNOut n) (ABNOut n) ℂ :=
  ((G.inactiveWires).map fun w => wireSingleOperator w (A w)).prod

theorem RegisterGroup.batch_mul {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A B : α → Matrix (ABNOut k) (ABNOut k) ℂ) :
    G.batch (fun a => A a*B a)=G.batch A*G.batch B :=
  wireFamilyProduct_mul _ _ _ G.disjoint _ G.nodup

theorem RegisterGroup.idle_mul {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    G.idle (fun w => A w*B w)=G.idle A*G.idle B := by
  unfold RegisterGroup.idle
  simp only [wireSingleOperator_mul]
  symm
  exact listProd_map_mul _ _ _ ((List.nodup_finRange _).filter _)
    (fun i j h => wireSingleOperator_comm i j h (A i) (B j))

theorem RegisterGroup.batch_one {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) :
    G.batch (fun _ => 1)=1 := wireFamilyProduct_one _ _
theorem RegisterGroup.idle_one {α : Type*} {n k : ℕ} (G : RegisterGroup α n k) :
    G.idle (fun _ => 1)=1 := by simp [RegisterGroup.idle,wireSingleOperator_one]

theorem RegisterGroup.batch_idle_comm {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : α → Matrix (ABNOut k) (ABNOut k) ℂ)
    (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    G.batch A*G.idle B=G.idle B*G.batch A := by
  unfold RegisterGroup.idle
  symm
  apply listProd_map_right_comm
  intro w hw
  symm
  unfold RegisterGroup.batch wireFamilyProduct
  apply listProd_map_right_comm
  intro a ha
  exact wireLift_comm_disjoint
    (fun i _ h => (G.mem_inactive w).1 hw ((G.mem_active w).2 ⟨a,ha,i,h⟩))
    (A a) (singleQubitOperator (B w))

theorem RegisterGroup.bell_split {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (P : Fin n → ABNBellLabel) :
    bellPauliStringOp P=G.batch (fun a => bellPauliStringOp (fun i => P (G.embedding a i))) *
      G.idle (fun w => (P w).pauliMat) := by
  have h : G.batch (fun a => bellPauliStringOp (fun i => P (G.embedding a i))) =
      wireBellProduct P G.activeWires := by
    unfold RegisterGroup.batch wireFamilyProduct RegisterGroup.activeWires
    generalize G.members=as
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.prod_cons,List.flatMap_cons,wireBellProduct_append,ih,wireLift_bell]
  rw [h,bellPauliStringOp_eq_wireBellProduct]
  change wireBellProduct P (List.finRange n)=wireBellProduct P G.activeWires*wireBellProduct P G.inactiveWires
  rw [←wireBellProduct_append,wireBellProduct_perm P G.wireLists_perm (List.nodup_finRange n)]

def RegisterGroup.noisyStage {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (U : ℕ → α → Matrix (ABNOut k) (ABNOut k) ℂ)
    (P : ℕ → Fin n → ABNBellLabel) : ℕ → Matrix (ABNOut n) (ABNOut n) ℂ
  | 0 => 1
  | s+1 => G.batch (U s)*bellPauliStringOp (P s)*G.noisyStage U P s

def registerGroupLocalStage {k : ℕ}
    (U : ℕ → Matrix (ABNOut k) (ABNOut k) ℂ)
    (P : ℕ → Fin k → ABNBellLabel) : ℕ → Matrix (ABNOut k) (ABNOut k) ℂ
  | 0 => 1
  | s+1 => U s*bellPauliStringOp (P s)*registerGroupLocalStage U P s

theorem RegisterGroup.noisyStage_factor {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (U : ℕ → α → Matrix (ABNOut k) (ABNOut k) ℂ) (P : ℕ → Fin n → ABNBellLabel) (s : ℕ) :
    G.noisyStage U P s=G.batch (fun a => registerGroupLocalStage (fun j => U j a)
      (fun j i => P j (G.embedding a i)) s)*G.idle (idleBellStage P s) := by
  induction s with
  | zero =>
    change 1=G.batch (fun _ => 1)*G.idle (fun _ => 1)
    rw [G.batch_one,G.idle_one,mul_one]
  | succ s ih =>
    rw [RegisterGroup.noisyStage,G.bell_split,ih]
    have hc := G.batch_idle_comm (fun a => registerGroupLocalStage (fun j => U j a)
      (fun j i => P j (G.embedding a i)) s) (fun w => (P s w).pauliMat)
    simp only [registerGroupLocalStage,idleBellStage,G.batch_mul,G.idle_mul,mul_assoc]
    rw [←mul_assoc (G.idle _) (G.batch _),←hc,mul_assoc]

def RegisterGroup.maskedIdle {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (w : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if w∈G.activeWires then 1 else A w

theorem RegisterGroup.idle_eq_fullSingle {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    G.idle A=fullSingleBatch (G.maskedIdle A) := by
  classical
  unfold RegisterGroup.idle RegisterGroup.inactiveWires fullSingleBatch
  generalize List.finRange n=ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : w∈G.activeWires
    · have hf : decide (w∉G.activeWires)=false := decide_eq_false (fun hn => hn h)
      rw [List.filter_cons]
      simp only [hf,List.map_cons,List.prod_cons]
      have hm : G.maskedIdle A w=1 := ite_eq_left h
      rw [hm,wireSingleOperator_one,one_mul]
      exact ih
    · have hf : decide (w∉G.activeWires)=true := decide_eq_true h
      rw [List.filter_cons]
      simp only [hf,↓reduceIte,List.map_cons,List.prod_cons]
      have hm : G.maskedIdle A w=A w := ite_eq_right h
      rw [hm,ih]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
