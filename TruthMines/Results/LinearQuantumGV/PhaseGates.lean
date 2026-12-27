module
public import TruthMines.Results.LinearQuantumGV.WireCircuit
public import Mathlib.Data.List.FinRange

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

theorem runLabel_append {n s : ℕ} (A B : Architecture n s) (seed : Word s) (p : PauliLabel n) :
    runLabel (A++B) seed p=runLabel B seed (runLabel A seed p) := by
  simp [runLabel,enactedGates,List.foldl_append]

theorem architectureSize_append {n s : ℕ} (A B : Architecture n s) :
    architectureSize (A++B)=architectureSize A+architectureSize B := by simp [architectureSize]

theorem architectureDepth_append {n s : ℕ} (A B : Architecture n s) :
    architectureDepth (A++B)=architectureDepth A+architectureDepth B := List.length_append

theorem OnlyOptionalPhase.append {n s : ℕ} {A B : Architecture n s}
    (hA : OnlyOptionalPhase A) (hB : OnlyOptionalPhase B) : OnlyOptionalPhase (A++B) := by
  intro l hl
  rcases List.mem_append.mp hl with h|h
  · exact hA l h
  · exact hB l h

def siteGate {n : ℕ} (isPhase : Bool) (i : Fin n) : Gate n :=
  if isPhase then .s i else .h i

def siteLayer {n s : ℕ} (isPhase : Bool) (control : Fin n→Option (Fin s)) : Layer n s where
  gates := (List.finRange n).map (fun i => ⟨siteGate isPhase i,control i⟩)
  disjoint := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).pairwise_of_forall_ne
    intro i hi j hj h
    cases isPhase <;> simp [siteGate,Gate.support,h]

def siteEnabled {n s : ℕ} (control : Fin n→Option (Fin s)) (seed : Word s) (i : Fin n) : Bool :=
  match control i with
  | none => true
  | some j => decide (seed j=1)

theorem siteLayer_enacted {n s : ℕ} (b : Bool) (control : Fin n→Option (Fin s)) (seed : Word s) :
    enactedGates [siteLayer b control] seed =
      ((List.finRange n).filter (siteEnabled control seed)).map (siteGate b) := by
  simp [enactedGates,siteLayer,List.filter_map,List.map_map,Function.comp_def,
    ScheduledGate.enabled]
  rfl

theorem siteLayer_size {n s : ℕ} (b : Bool) (control : Fin n→Option (Fin s)) :
    architectureSize [siteLayer b control]=n := by
  simp [architectureSize,siteLayer]

theorem siteLayer_phase_only {n s : ℕ} (control : Fin n→Option (Fin s)) :
    OnlyOptionalPhase [siteLayer true control] := by
  intro l hl g hg _
  simp only [List.mem_singleton] at hl
  subst l
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨i,rfl⟩

theorem siteLayer_h_fixed {n s : ℕ} :
    OnlyOptionalPhase [siteLayer (n:=n) (s:=s) false (fun _=>none)] := by
  intro l hl g hg h
  simp only [List.mem_singleton] at hl
  subst l
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact (h rfl).elim

theorem runPhaseList {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (p : PauliLabel n) :
    runGateList (L.map Gate.s) p =
      (p.1,fun i=>if i∈L then p.2 i+p.1 i else p.2 i) := by
  induction L generalizing p with
  | nil => cases p; rfl
  | cons a L ih =>
    rcases List.nodup_cons.mp hL with ⟨ha,hL⟩
    rw [List.map_cons,runGateList_cons,ih hL]
    apply Prod.ext
    · rfl
    · funext i
      by_cases h : i=a
      · subst i
        simp [Gate.act,ha]
      · simp [Gate.act,h]

theorem runHList {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (p : PauliLabel n) :
    runGateList (L.map Gate.h) p =
      (fun i=>if i∈L then p.2 i else p.1 i,fun i=>if i∈L then p.1 i else p.2 i) := by
  induction L generalizing p with
  | nil => cases p; rfl
  | cons a L ih =>
    rcases List.nodup_cons.mp hL with ⟨ha,hL⟩
    rw [List.map_cons,runGateList_cons,ih hL]
    apply Prod.ext <;> funext i <;> by_cases h : i=a
    · subst i; simp [Gate.act,ha]
    · simp [Gate.act,h]
    · subst i; simp [Gate.act,ha]
    · simp [Gate.act,h]

theorem phaseLayer_label {n s : ℕ} (f : Fin n→Fin s) (seed : Word s) (p : PauliLabel n) :
    runLabel [siteLayer true (fun i=>some (f i))] seed p =
      (p.1,p.2+fun i=>seed (f i)*p.1 i) := by
  rw [runLabel,siteLayer_enacted]
  change runGateList (((List.finRange n).filter (fun i=>decide (seed (f i)=1))).map Gate.s) p=_
  rw [runPhaseList]
  · congr 1
    funext i
    rcases bit_cases (seed (f i)) with h|h <;> simp [Pi.add_apply,h,List.mem_filter]
  · exact (List.nodup_finRange n).filter _

theorem hLayer_label {n s : ℕ} (seed : Word s) (p : PauliLabel n) :
    runLabel [siteLayer false (fun _=>none)] seed p=(p.2,p.1) := by
  rw [runLabel,siteLayer_enacted]
  change runGateList (((List.finRange n).filter (fun _=>true)).map Gate.h) p=_
  rw [List.filter_true,runHList _ (List.nodup_finRange n)]
  simp

/-- Actual Pauli action of a typed reversible XOR circuit. -/
def WireCircuit.pauliAction {n : ℕ} (C : WireCircuit (Fin n)) (p : PauliLabel n) : PauliLabel n :=
  runGateList (C.ops.map WireAdd.toGate) p

theorem WireCircuit.pauliAction_label {n s : ℕ} (C : WireCircuit (Fin n)) (seed : Word s) (p : PauliLabel n) :
    runLabel (C.toArchitecture s) seed p=C.pauliAction p := by
  rw [runLabel,WireCircuit.enactedGates]
  rfl

theorem evalAdds_z {n : ℕ} (G : List (WireAdd (Fin n))) (x z : Word n) :
    (runGateList (G.map WireAdd.toGate) (x,z)).2 = evalAdds (G.map (fun g => ⟨g.target,g.source,g.distinct.symm⟩)) z := by
  induction G generalizing x z with
  | nil => rfl
  | cons g G ih =>
    change (runGateList (G.map WireAdd.toGate)
      (Function.update x g.target (x g.target+x g.source),
        Function.update z g.source (z g.source+z g.target))).2=_
    rw [ih]
    rfl

theorem WireCircuit.pauliAction_z_independent {n : ℕ} (C : WireCircuit (Fin n))
    (x z : Word n) : (C.pauliAction (x,z)).2=(C.pauliAction (0,z)).2 := by
  simp [WireCircuit.pauliAction,evalAdds_z]

theorem WireCircuit.pauliAction_x {n : ℕ} (C : WireCircuit (Fin n))
    (x z : Word n) : (C.pauliAction (x,z)).1=C.eval x := by
  rw [← WireCircuit.pauliAction_label C (0:Word 0)]
  exact C.runLabel_x _ _

theorem WireCircuit.pauliAction_reverse {n : ℕ} (C : WireCircuit (Fin n)) (p : PauliLabel n) :
    (WireCircuit.reverse C).pauliAction (C.pauliAction p)=p := by
  simp [WireCircuit.pauliAction,WireCircuit.ops_reverse,List.map_reverse,runGateList_reverse]

noncomputable def WireCircuit.zLinear {n : ℕ} (C : WireCircuit (Fin n)) : Word n→ₗ[Bit] Word n where
  toFun z := (C.pauliAction (0,z)).2
  map_add' x y := by
    change (C.pauliAction (0,x+y)).2=_
    rw [show ((0:Word n),x+y)=((0:Word n),x)+((0:Word n),y) by simp]
    exact congrArg Prod.snd (runGateList_add _ _ _)
  map_smul' a x := by
    change (C.pauliAction (0,a•x)).2=_
    rw [show (0,a•x)=a•((0:Word n),x) by simp]
    exact congrArg Prod.snd (runGateList_smul _ _ _)

theorem WireCircuit.pauliAction_eq {n : ℕ} (C : WireCircuit (Fin n))
    (x z : Word n) : C.pauliAction (x,z)=(C.eval x,C.zLinear z) :=
  Prod.ext (C.pauliAction_x _ _) (C.pauliAction_z_independent _ _)

theorem WireCircuit.zLinear_reverse {n : ℕ} (C : WireCircuit (Fin n)) (z : Word n) :
    (WireCircuit.reverse C).zLinear (C.zLinear z)=z := by
  have h := C.pauliAction_reverse ((0:Word n),z)
  rw [WireCircuit.pauliAction_eq,WireCircuit.pauliAction_eq] at h
  exact congrArg Prod.snd h

theorem WireCircuit.dot_reverse {n : ℕ} (C : WireCircuit (Fin n)) (y w : Word n) :
    dotProduct y ((WireCircuit.reverse C).zLinear w)=dotProduct (C.eval y) w := by
  have h := runGateList_preserves_symplectic (C.ops.map WireAdd.toGate) (y,0)
      ((0:Word n),(WireCircuit.reverse C).zLinear w)
  have hz : C.zLinear ((WireCircuit.reverse C).zLinear w)=w := by
    have he : C.pauliAction ((WireCircuit.reverse C).pauliAction ((0:Word n),w))=(0,w) := by
      simp only [WireCircuit.pauliAction,WireCircuit.ops_reverse,List.map_reverse]
      simpa using (runGateList_reverse (C.ops.map WireAdd.toGate).reverse ((0:Word n),w))
    rw [WireCircuit.pauliAction_eq,WireCircuit.pauliAction_eq] at he
    exact congrArg Prod.snd he
  change symplectic (C.pauliAction (y,0))
    (C.pauliAction (0,(WireCircuit.reverse C).zLinear w)) = _ at h
  rw [WireCircuit.pauliAction_eq,WireCircuit.pauliAction_eq,hz,map_zero] at h
  have hzero : C.eval (0:Word n)=0 := by
    have hh := C.pauliAction_x 0 0
    change (C.pauliAction (0 : PauliLabel n)).1 = _ at hh
    simpa [WireCircuit.pauliAction] using hh.symm
  rw [hzero] at h
  simpa [symplectic] using h.symm

end TruthMines.Results.LinearQuantumGV
