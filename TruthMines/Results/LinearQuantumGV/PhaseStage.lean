module
public import TruthMines.Results.LinearQuantumGV.PhaseGates
public import TruthMines.Results.LinearQuantumGV.BalancingFamily

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

attribute [local irreducible] familyCount

abbrev PhaseSeed (n : ℕ) := Fin familyCount→Word n

/-- The sum of the rank-one binary forms selected by the independent
phase-gate bits, expressed through actual reversible-wire actions. -/
noncomputable def BalancingFamily.B {n : ℕ} (F : BalancingFamily n)
    (d : PhaseSeed n) (x : Word n) : Word n :=
  ∑ r : Fin familyCount, (WireCircuit.reverse (F.circuits r)).zLinear
    (fun i=>d r i*(F.circuits r).eval x i)

theorem BalancingFamily.B_zero {n : ℕ} (F : BalancingFamily n) (d : PhaseSeed n) :
    F.B d 0=0 := by
  have hz (C : WireCircuit (Fin n)) : C.eval (0:Word n)=0 := by
    have h := C.pauliAction_x 0 0
    change (C.pauliAction (0:PauliLabel n)).1=_ at h
    simpa [WireCircuit.pauliAction] using h.symm
  simp only [BalancingFamily.B,hz,Pi.zero_apply,mul_zero]
  change (∑ r : Fin familyCount, (WireCircuit.reverse (F.circuits r)).zLinear (0:Word n))=0
  simp

noncomputable def BalancingFamily.Blinear {n : ℕ} (F : BalancingFamily n) (x : Word n) :
    PhaseSeed n→ₗ[Bit] Word n where
  toFun d := F.B d x
  map_add' d e := by
    unfold BalancingFamily.B
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← map_add]
    congr 1
    funext i
    simp [Pi.add_apply,add_mul]
  map_smul' a d := by
    rcases bit_cases a with h|h
    · subst a
      simp only [RingHom.id_apply,zero_smul,BalancingFamily.B,Pi.zero_apply,zero_mul]
      change (∑ r : Fin familyCount, (WireCircuit.reverse (F.circuits r)).zLinear (0:Word n))=0
      simp
    · subst a; simp

theorem BalancingFamily.B_dot {n : ℕ} (F : BalancingFamily n)
    (d : PhaseSeed n) (x y : Word n) :
    dotProduct y (F.B d x) =
      ∑ r : Fin familyCount, ∑ i : Fin n, (F.circuits r).eval y i * (d r i*(F.circuits r).eval x i) := by
  unfold BalancingFamily.B
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [WireCircuit.dot_reverse]
  rfl

theorem BalancingFamily.Blinear_surjective {n : ℕ} (F : BalancingFamily n)
    (x : Word n) (hx : x≠0) : Function.Surjective (F.Blinear x) := by
  classical
  apply surjective_of_separates
  intro y hy
  obtain ⟨r,i,h1,h2⟩ := F.common_support x y hx hy
  let d : PhaseSeed n := fun s j=>if s=r∧j=i then 1 else 0
  refine ⟨d,?_⟩
  change dotProduct y (F.B d x)≠0
  rw [F.B_dot,Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single i]
    · simp [d,h1,h2]
    · intro j _ hj
      simp [d,hj]
    · simp
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro j _
    simp [d,hs]
  · simp

theorem BalancingFamily.B_uniform {n : ℕ} (F : BalancingFamily n) :
    ExactActionUniform F.B := by
  intro x hx y
  have h := fraction_addHom_fiber (A:=PhaseSeed n) (B:=Word n) (F.Blinear x).toAddMonoidHom (F.Blinear_surjective x hx) y
  simpa [BalancingFamily.Blinear,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using h

/-- The actual physical conjugated site-phase circuit. -/
noncomputable def phasePiece {n s : ℕ} (C : WireCircuit (Fin n)) (f : Fin n→Fin s) :
    Architecture n s :=
  C.toArchitecture s ++ [siteLayer true (fun i=>some (f i))] ++
    (WireCircuit.reverse C).toArchitecture s

theorem phasePiece_label {n s : ℕ} (C : WireCircuit (Fin n)) (f : Fin n→Fin s)
    (seed : Word s) (p : PauliLabel n) :
    runLabel (phasePiece C f) seed p=
      (p.1,p.2+(WireCircuit.reverse C).zLinear (fun i=>seed (f i)*C.eval p.1 i)) := by
  rcases p with ⟨x,z⟩
  simp only [phasePiece,runLabel_append,phaseLayer_label,WireCircuit.pauliAction_label,
    WireCircuit.pauliAction_eq,map_add,WireCircuit.zLinear_reverse,WireCircuit.eval_reverse]

theorem phasePiece_size {n s : ℕ} (C : WireCircuit (Fin n)) (f : Fin n→Fin s) :
    architectureSize (phasePiece C f)=2*C.size+n := by
  simp only [phasePiece,architectureSize_append,WireCircuit.architecture_size,siteLayer_size,
    WireCircuit.size_reverse]
  omega

theorem phasePiece_depth {n s : ℕ} (C : WireCircuit (Fin n)) (f : Fin n→Fin s) :
    architectureDepth (phasePiece C f)=2*C.depth+1 := by
  simp only [phasePiece,architectureDepth_append,WireCircuit.architecture_depth,
    WireCircuit.depth_reverse]
  change C.depth+1+C.depth=_
  omega

theorem phasePiece_onlyOptionalPhase {n s : ℕ} (C : WireCircuit (Fin n)) (f : Fin n→Fin s) :
    OnlyOptionalPhase (phasePiece C f) :=
  (C.onlyOptionalPhase.append (siteLayer_phase_only _)).append
    ((WireCircuit.reverse C).onlyOptionalPhase)

noncomputable def phaseStage {n s : ℕ} (F : BalancingFamily n)
    (f : Fin familyCount→Fin n→Fin s) :
    Architecture n s :=
  (List.finRange familyCount).flatMap (fun r=>phasePiece (F.circuits r) (f r))

theorem phaseStage_label {n s : ℕ} (F : BalancingFamily n)
    (f : Fin familyCount→Fin n→Fin s) (seed : Word s) (p : PauliLabel n) :
    runLabel (phaseStage F f) seed p=(p.1,p.2+F.B (fun r i=>seed (f r i)) p.1) := by
  classical
  have h (L : List (Fin familyCount)) (x z : Word n) :
      runLabel (L.flatMap (fun r=>phasePiece (F.circuits r) (f r))) seed (x,z) =
      (x,z+(L.map fun r => (WireCircuit.reverse (F.circuits r)).zLinear
        (fun i=>seed (f r i)*(F.circuits r).eval x i)).sum) := by
    induction L generalizing z with
    | nil => simp [runLabel,enactedGates]
    | cons r L ih =>
      rw [List.flatMap_cons,runLabel_append,phasePiece_label,ih]
      simp [add_assoc]
  rcases p with ⟨x,z⟩
  rw [phaseStage,h]
  congr 1

theorem phaseStage_onlyOptionalPhase {n s : ℕ} (F : BalancingFamily n)
    (f : Fin familyCount→Fin n→Fin s) : OnlyOptionalPhase (phaseStage F f) := by
  intro l hl
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hl
  exact phasePiece_onlyOptionalPhase _ _ l hr

theorem phaseStage_size {n s : ℕ} (F : BalancingFamily n)
    (f : Fin familyCount→Fin n→Fin s) :
    architectureSize (phaseStage F f)≤familyCount*(2*balancingGateConstant+1)*n := by
  have h (L : List (Fin familyCount)) :
      architectureSize (L.flatMap (fun r=>phasePiece (F.circuits r) (f r)))≤
        L.length*((2*balancingGateConstant+1)*n) := by
    induction L with
    | nil => simp [architectureSize]
    | cons r L ih =>
      rw [List.flatMap_cons,architectureSize_append,phasePiece_size,List.length_cons,Nat.succ_mul]
      have hh := F.size_bound r
      nlinarith
  simpa [phaseStage,Nat.mul_assoc] using h (List.finRange familyCount)

theorem phaseStage_depth {n s : ℕ} (F : BalancingFamily n)
    (f : Fin familyCount→Fin n→Fin s) :
    architectureDepth (phaseStage F f)≤familyCount*(4*balancingDepthConstant+1)*(Nat.log 2 n+1) := by
  have h (L : List (Fin familyCount)) :
      architectureDepth (L.flatMap (fun r=>phasePiece (F.circuits r) (f r)))≤
        L.length*((4*balancingDepthConstant+1)*(Nat.log 2 n+1)) := by
    induction L with
    | nil => simp [architectureDepth]
    | cons r L ih =>
      rw [List.flatMap_cons,architectureDepth_append,phasePiece_depth,List.length_cons,Nat.succ_mul]
      have hh := F.depth_bound r
      nlinarith
  simpa [phaseStage,Nat.mul_assoc] using h (List.finRange familyCount)

end TruthMines.Results.LinearQuantumGV
