module
public import TruthMines.Results.LinearQuantumGV.PhysicalGates
public import TruthMines.Results.LinearQuantumGV.SparseMaps

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

/-- An actual elementary CNOT on a typed physical register. -/
structure WireAdd (I : Type*) where
  source : I
  target : I
  distinct : source ≠ target

def WireAdd.disjoint {I : Type*} (g h : WireAdd I) : Prop :=
  g.source ≠ h.source ∧ g.source ≠ h.target ∧
    g.target ≠ h.source ∧ g.target ≠ h.target

theorem WireAdd.disjoint_symm {I : Type*} {g h : WireAdd I} :
    g.disjoint h → h.disjoint g := by
  rintro ⟨h1,h2,h3,h4⟩
  exact ⟨h1.symm,h3.symm,h2.symm,h4.symm⟩

def WireAdd.apply {I : Type*} [DecidableEq I] (g : WireAdd I) (x : I → Bit) : I → Bit :=
  Function.update x g.target (x g.target+x g.source)

theorem WireAdd.apply_involutive {I : Type*} [DecidableEq I] (g : WireAdd I) :
    Function.Involutive g.apply := by
  intro x
  funext i
  by_cases h : i=g.target
  · subst i
    simp [WireAdd.apply,g.distinct,bit_add_add_cancel]
  · simp [WireAdd.apply,h]

@[simp] theorem WireAdd.apply_zero {I : Type*} [DecidableEq I] (g : WireAdd I) :
    g.apply 0=0 := by
  funext i
  simp [WireAdd.apply,Function.update_apply]

theorem WireAdd.apply_add {I : Type*} [DecidableEq I] (g : WireAdd I) (x y : I→Bit) :
    g.apply (x+y)=g.apply x+g.apply y := by
  funext i
  by_cases h : i=g.target <;> simp [WireAdd.apply,h,Pi.add_apply,add_comm,add_left_comm,add_assoc]

def WireAdd.map {I J : Type*} (f : I ↪ J) (g : WireAdd I) : WireAdd J :=
  ⟨f g.source,f g.target,fun h => g.distinct (f.injective h)⟩

theorem WireAdd.map_disjoint {I J : Type*} (f : I ↪ J) {g h : WireAdd I}
    (hd : g.disjoint h) : (g.map f).disjoint (h.map f) := by
  rcases hd with ⟨a,b,c,d⟩
  exact ⟨fun h=>a (f.injective h),fun h=>b (f.injective h),
    fun h=>c (f.injective h),fun h=>d (f.injective h)⟩

theorem WireAdd.map_eval {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : I ↪ J) (g : WireAdd I) (x : J→Bit) (i : I) :
    (g.map f).apply x (f i) = g.apply (x ∘ f) i := by
  by_cases h : i=g.target
  · subst i
    simp [WireAdd.apply,WireAdd.map,Function.comp_def]
  · have hn : f i≠f g.target := fun h' => h (f.injective h')
    simp [WireAdd.apply,WireAdd.map,h,hn,Function.comp_def]

structure WireLayer (I : Type*) where
  adds : List (WireAdd I)
  valid : adds.Pairwise WireAdd.disjoint

abbrev WireCircuit (I : Type*) := List (WireLayer I)

def WireCircuit.ops {I : Type*} (C : WireCircuit I) : List (WireAdd I) :=
  C.flatMap WireLayer.adds

def WireCircuit.size {I : Type*} (C : WireCircuit I) : ℕ := C.ops.length

def WireCircuit.depth {I : Type*} (C : WireCircuit I) : ℕ := C.length

def evalAdds {I : Type*} [DecidableEq I] (G : List (WireAdd I)) (x : I→Bit) : I→Bit :=
  G.foldl (fun x g => g.apply x) x

def WireCircuit.eval {I : Type*} [DecidableEq I] (C : WireCircuit I) (x : I→Bit) : I→Bit :=
  evalAdds C.ops x

theorem evalAdds_append {I : Type*} [DecidableEq I] (G H : List (WireAdd I)) (x : I→Bit) :
    evalAdds (G++H) x = evalAdds H (evalAdds G x) := by simp [evalAdds,List.foldl_append]

theorem evalAdds_add {I : Type*} [DecidableEq I] (G : List (WireAdd I)) (x y : I→Bit) :
    evalAdds G (x+y)=evalAdds G x+evalAdds G y := by
  induction G generalizing x y with
  | nil => rfl
  | cons g G ih =>
    change evalAdds G (g.apply (x+y)) = evalAdds G (g.apply x)+evalAdds G (g.apply y)
    rw [g.apply_add,ih]

theorem evalAdds_reverse {I : Type*} [DecidableEq I] (G : List (WireAdd I)) (x : I→Bit) :
    evalAdds G.reverse (evalAdds G x)=x := by
  induction G generalizing x with
  | nil => rfl
  | cons g G ih =>
    rw [List.reverse_cons,evalAdds_append]
    change g.apply (evalAdds G.reverse (evalAdds G (g.apply x)))=x
    rw [ih]
    exact g.apply_involutive x

def WireLayer.map {I J : Type*} (f : I ↪ J) (L : WireLayer I) : WireLayer J :=
  ⟨L.adds.map (WireAdd.map f),List.pairwise_map.2 (L.valid.imp fun h => WireAdd.map_disjoint f h)⟩

def WireCircuit.map {I J : Type*} (f : I ↪ J) (C : WireCircuit I) : WireCircuit J :=
  List.map (WireLayer.map f) C

def WireLayer.reverse {I : Type*} (L : WireLayer I) : WireLayer I :=
  ⟨L.adds.reverse,List.pairwise_reverse.mpr (L.valid.imp fun h => WireAdd.disjoint_symm h)⟩

def WireCircuit.reverse {I : Type*} (C : WireCircuit I) : WireCircuit I :=
  List.map WireLayer.reverse (List.reverse C)

theorem WireCircuit.ops_append {I : Type*} (C D : WireCircuit I) :
    (WireCircuit.ops (C++D))=C.ops++D.ops := by simp [WireCircuit.ops]

theorem WireCircuit.eval_append {I : Type*} [DecidableEq I] (C D : WireCircuit I) (x : I→Bit) :
    (WireCircuit.eval (C++D) x)=D.eval (C.eval x) := by
  simp [WireCircuit.eval,WireCircuit.ops_append,evalAdds_append]

theorem WireCircuit.ops_reverse {I : Type*} (C : WireCircuit I) : (WireCircuit.reverse C).ops = C.ops.reverse := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    simp only [WireCircuit.reverse,List.reverse_cons,List.map_append,List.map_singleton]
    change (WireCircuit.ops ((List.map WireLayer.reverse (List.reverse C)) ++ [L.reverse])) =
      (L.adds ++ WireCircuit.ops C).reverse
    rw [WireCircuit.ops_append,List.reverse_append]
    simp only [WireCircuit.ops,List.flatMap_cons,List.flatMap_nil,List.append_nil,WireLayer.reverse]
    exact congrArg (fun z => z ++ L.adds.reverse) ih

theorem WireCircuit.eval_reverse {I : Type*} [DecidableEq I] (C : WireCircuit I) (x : I→Bit) :
    (WireCircuit.reverse C).eval (C.eval x)=x := by
  simp [WireCircuit.eval,WireCircuit.ops_reverse,evalAdds_reverse]

theorem WireCircuit.eval_add {I : Type*} [DecidableEq I] (C : WireCircuit I) (x y : I→Bit) :
    C.eval (x+y)=C.eval x+C.eval y := evalAdds_add _ _ _

theorem evalAdds_map {I J : Type*} [DecidableEq I] [DecidableEq J]
    (G : List (WireAdd I)) (f : I ↪ J) (x : J→Bit) :
    evalAdds (G.map (WireAdd.map f)) x ∘ f = evalAdds G (x∘f) := by
  induction G generalizing x with
  | nil => rfl
  | cons g G ih =>
    change evalAdds (G.map (WireAdd.map f)) ((g.map f).apply x) ∘ f =
      evalAdds G (g.apply (x∘f))
    rw [ih]
    congr 1
    exact funext (WireAdd.map_eval f g x)

theorem WireCircuit.ops_map {I J : Type*} (C : WireCircuit I) (f : I ↪ J) :
    (WireCircuit.map f C).ops=C.ops.map (WireAdd.map f) := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change (WireCircuit.ops (WireLayer.map f L :: WireCircuit.map f C)) = _
    change (L.adds.map (WireAdd.map f)) ++ (WireCircuit.map f C).ops = (L.adds ++ WireCircuit.ops C).map (WireAdd.map f)
    rw [List.map_append,ih]

theorem WireCircuit.eval_map {I J : Type*} [DecidableEq I] [DecidableEq J]
    (C : WireCircuit I) (f : I ↪ J) (x : J→Bit) :
    (WireCircuit.map f C).eval x ∘ f = C.eval (x∘f) := by
  rw [WireCircuit.eval,WireCircuit.ops_map]
  exact evalAdds_map _ _ _

def WireAdd.toGate {n : ℕ} (g : WireAdd (Fin n)) : Gate n :=
  .cnot g.source g.target g.distinct

theorem WireAdd.disjoint_toGate {n : ℕ} {g h : WireAdd (Fin n)} (hd : g.disjoint h) :
    Disjoint g.toGate.support h.toGate.support := by
  rcases hd with ⟨h1,h2,h3,h4⟩
  simp [WireAdd.toGate,Gate.support,Finset.disjoint_left,h1,h2,h3,h4]

def WireLayer.toLayer {n : ℕ} (s : ℕ) (L : WireLayer (Fin n)) : Layer n s where
  gates := L.adds.map fun g => ⟨g.toGate,none⟩
  disjoint := List.pairwise_map.2 (L.valid.imp fun h => WireAdd.disjoint_toGate h)

def WireCircuit.toArchitecture {n : ℕ} (s : ℕ) (C : WireCircuit (Fin n)) : Architecture n s :=
  List.map (WireLayer.toLayer s) C

theorem WireCircuit.enactedGates {n s : ℕ} (C : WireCircuit (Fin n)) (seed : Word s) :
    enactedGates (C.toArchitecture s) seed=C.ops.map WireAdd.toGate := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change LinearQuantumGV.enactedGates (WireLayer.toLayer s L :: WireCircuit.toArchitecture s C) seed = _
    change ((WireLayer.toLayer s L).gates.filter fun g => g.enabled seed).map ScheduledGate.gate ++
      LinearQuantumGV.enactedGates (WireCircuit.toArchitecture s C) seed = (L.adds ++ WireCircuit.ops C).map WireAdd.toGate
    rw [ih,List.map_append]
    congr 1
    simp [WireLayer.toLayer,ScheduledGate.enabled,List.filter_map,List.map_map,Function.comp_def]

theorem WireCircuit.runLabel_x {n s : ℕ} (C : WireCircuit (Fin n)) (seed : Word s)
    (p : PauliLabel n) :
    (runLabel (C.toArchitecture s) seed p).1=C.eval p.1 := by
  rw [runLabel,WireCircuit.enactedGates,WireCircuit.eval]
  generalize C.ops = G
  induction G generalizing p with
  | nil => rfl
  | cons g G ih =>
    change (runGateList (G.map WireAdd.toGate) (g.toGate.act p)).1 = evalAdds G (g.apply p.1)
    exact ih (g.toGate.act p)

theorem WireCircuit.architecture_size {n s : ℕ} (C : WireCircuit (Fin n)) :
    architectureSize (C.toArchitecture s)=C.size := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change (WireLayer.toLayer s L).gates.length + architectureSize (WireCircuit.toArchitecture s C) =
      (L.adds ++ WireCircuit.ops C).length
    rw [ih,List.length_append]
    simp [WireLayer.toLayer,WireCircuit.size]

theorem WireCircuit.architecture_depth {n s : ℕ} (C : WireCircuit (Fin n)) :
    architectureDepth (C.toArchitecture s)=C.depth := by
  simp [architectureDepth,WireCircuit.toArchitecture,WireCircuit.depth]

theorem WireCircuit.onlyOptionalPhase {n s : ℕ} (C : WireCircuit (Fin n)) :
    OnlyOptionalPhase (C.toArchitecture s) := by
  intro l hl g hg h
  change l ∈ List.map (WireLayer.toLayer s) C at hl
  obtain ⟨W,_,rfl⟩ := List.mem_map.mp hl
  change g ∈ W.adds.map (fun a => (⟨a.toGate,none⟩ : ScheduledGate n s)) at hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact (h rfl).elim

end TruthMines.Results.LinearQuantumGV
