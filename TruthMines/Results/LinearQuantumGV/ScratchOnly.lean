module
public import TruthMines.Results.LinearQuantumGV.Encoder

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

def eraseSource {a r : ℕ} (x : Fin a⊕Fin r→Bit) : Fin a⊕Fin r→Bit :=
  Sum.elim 0 (fun i=>x (.inr i))

def retainsScratch {a r : ℕ} (g : WireAdd (Fin a⊕Fin r)) : Bool :=
  g.source.isRight

def WireLayer.scratchOnly {a r : ℕ} (L : WireLayer (Fin a⊕Fin r)) :
    WireLayer (Fin a⊕Fin r) :=
  ⟨L.adds.filter retainsScratch,L.valid.filter _⟩

def WireCircuit.scratchOnly {a r : ℕ} (C : WireCircuit (Fin a⊕Fin r)) :
    WireCircuit (Fin a⊕Fin r) := List.map WireLayer.scratchOnly C

theorem WireCircuit.scratchOnly_ops {a r : ℕ} (C : WireCircuit (Fin a⊕Fin r)) :
    (WireCircuit.scratchOnly C).ops=C.ops.filter retainsScratch := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change L.adds.filter retainsScratch ++ (WireCircuit.scratchOnly C).ops =
      (L.adds ++ WireCircuit.ops C).filter retainsScratch
    rw [ih,List.filter_append]

theorem WireCircuit.scratchOnly_size {a r : ℕ} (C : WireCircuit (Fin a⊕Fin r)) :
    (WireCircuit.scratchOnly C).size≤C.size := by
  rw [WireCircuit.size,WireCircuit.scratchOnly_ops]
  exact List.length_filter_le _ _

theorem WireCircuit.scratchOnly_depth {a r : ℕ} (C : WireCircuit (Fin a⊕Fin r)) :
    (WireCircuit.scratchOnly C).depth=C.depth := by
  simp [WireCircuit.scratchOnly,WireCircuit.depth]

theorem WireAdd.eraseSource_apply {a r : ℕ} (g : WireAdd (Fin a⊕Fin r))
    (ht : g.target∈Set.range (Sum.inr : Fin r→Fin a⊕Fin r)) (x : Fin a⊕Fin r→Bit) :
    eraseSource (if retainsScratch g then g.apply x else x)=g.apply (eraseSource x) := by
  obtain ⟨j,hj⟩ := ht
  have htarget : g.target=Sum.inr j := hj.symm
  cases hs : g.source with
  | inl i =>
    have hh : retainsScratch g=false := by simp [retainsScratch,hs]
    simp only [hh,Bool.false_eq_true,ite_false]
    funext i
    simp [WireAdd.apply,eraseSource,hs,htarget,Function.update_apply]
    intro he
    subst i
    rfl
  | inr i =>
    have hh : retainsScratch g=true := by simp [retainsScratch,hs]
    simp only [hh,ite_true]
    funext q
    cases q with
    | inl q => simp [WireAdd.apply,eraseSource,hs,htarget]
    | inr q => simp [WireAdd.apply,eraseSource,hs,htarget,Function.update_apply]

theorem evalAdds_eraseSource {a r : ℕ} (G : List (WireAdd (Fin a⊕Fin r)))
    (ht : ∀ g∈G,g.target∈Set.range (Sum.inr : Fin r→Fin a⊕Fin r))
    (x : Fin a⊕Fin r→Bit) :
    eraseSource (evalAdds (G.filter retainsScratch) x)=evalAdds G (eraseSource x) := by
  induction G generalizing x with
  | nil => rfl
  | cons g G ih =>
    have hh := WireAdd.eraseSource_apply g (ht _ (List.mem_cons_self ..)) x
    have htail : ∀ b∈G,b.target∈Set.range (Sum.inr : Fin r→Fin a⊕Fin r) :=
      fun b hb => ht _ (List.mem_cons_of_mem _ hb)
    cases hr : retainsScratch g
    · simp only [List.filter_cons,hr,Bool.false_eq_true,ite_false] at *
      change eraseSource (evalAdds (G.filter retainsScratch) x)=evalAdds G (g.apply (eraseSource x))
      rw [ih htail]
      exact congrArg (evalAdds G) hh
    · simp only [List.filter_cons,hr,ite_true] at *
      change eraseSource (evalAdds (G.filter retainsScratch) (g.apply x))=evalAdds G (g.apply (eraseSource x))
      rw [ih htail,hh]

theorem Encoder.scratchOnly_eval {a : ℕ} (E : Encoder a) (x : Word a) (y : Word E.scratch) :
    ∀ i : Fin E.scratch, (WireCircuit.scratchOnly E.compute).eval (Sum.elim x y) (.inr i)=
      E.compute.eval (Sum.elim 0 y) (.inr i) := by
  intro i
  have h := congrFun (evalAdds_eraseSource E.compute.ops E.targets (Sum.elim x y)) (.inr i)
  simpa [WireCircuit.eval,WireCircuit.scratchOnly_ops,eraseSource] using h

/-- Exact additivity of the scratch content for arbitrary dirty initial
storage. -/
theorem Encoder.scratch_decompose {a : ℕ} (E : Encoder a) (x : Word a)
    (y : Word E.scratch) :
    E.compute.eval (Sum.elim x y) =
      E.compute.eval (Sum.elim x 0)+E.compute.eval (Sum.elim 0 y) := by
  rw [← WireCircuit.eval_add]
  congr 1
  funext i
  cases i <;> simp [Pi.add_apply]

end TruthMines.Results.LinearQuantumGV
