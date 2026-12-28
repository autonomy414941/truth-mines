module
public import TruthMines.Results.LinearQuantumGV.EmbedCols

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

def inlEmb (I J : Type*) : I↪I⊕J := ⟨Sum.inl,Sum.inl_injective⟩
def inrEmb (I J : Type*) : J↪I⊕J := ⟨Sum.inr,Sum.inr_injective⟩

def disjointSumEmb {I J K : Type*} (f : I↪K) (g : J↪K)
    (h : ∀ i j,f i≠g j) : I⊕J↪K :=
  ⟨Sum.elim f g,by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (f.injective hab)
    · exact (h _ _ hab).elim
    · exact (h _ _ hab.symm).elim
    · exact congrArg Sum.inr (g.injective hab)⟩

theorem range_disjointSumEmb {I J K : Type*} (f : I↪K) (g : J↪K)
    (h : ∀ i j,f i≠g j) :
    Set.range (disjointSumEmb f g h)=Set.range f ∪ Set.range g := by
  ext k
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr j,rfl⟩

noncomputable def SparseMap.onRegisters {d m : ℕ} {I : Type*}
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I)
    (h : ∀ i j,f i≠g j) : WireCircuit I :=
  WireCircuit.map (disjointSumEmb f g h) A.toWireCircuit

theorem SparseMap.onRegisters_source {d m : ℕ} {I : Type*} [DecidableEq I]
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I) (h : ∀ i j,f i≠g j)
    (x : I→Bit) (i : Fin d) :
    (A.onRegisters f g h).eval x (f i)=x (f i) := by
  have he := congrFun (WireCircuit.eval_map A.toWireCircuit (disjointSumEmb f g h) x) (Sum.inl i)
  exact he.trans (A.eval_inl _ i)

theorem SparseMap.onRegisters_target {d m : ℕ} {I : Type*} [DecidableEq I]
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I) (h : ∀ i j,f i≠g j)
    (x : I→Bit) (j : Fin m) :
    (A.onRegisters f g h).eval x (g j)=x (g j)+A.matrix.mulVec (x∘f) j := by
  have he := congrFun (WireCircuit.eval_map A.toWireCircuit (disjointSumEmb f g h) x) (Sum.inr j)
  exact he.trans (A.eval_inr _ j)

theorem SparseMap.onRegisters_outside {d m : ℕ} {I : Type*} [DecidableEq I]
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I) (h : ∀ i j,f i≠g j)
    (x : I→Bit) (i : I) (hi : i∉Set.range g) :
    (A.onRegisters f g h).eval x i=x i := by
  by_cases hf : i∈Set.range f
  · obtain ⟨j,rfl⟩ := hf
    exact A.onRegisters_source f g h x j
  · apply WireCircuit.eval_map_outside
    rw [range_disjointSumEmb]
    exact fun h => h.elim hf hi

theorem SparseMap.onRegisters_size {d m : ℕ} {I : Type*}
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I) (h : ∀ i j,f i≠g j) :
    (A.onRegisters f g h).size=A.size :=
  (WireCircuit.size_map _ _).trans (SparseMap.wire_size _)

theorem SparseMap.onRegisters_depth {d m : ℕ} {I : Type*}
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I) (h : ∀ i j,f i≠g j) :
    (A.onRegisters f g h).depth=A.depth :=
  (WireCircuit.depth_map _ _).trans (SparseMap.wire_depth _)

theorem SparseMap.onRegisters_all_targets {d m : ℕ} {I : Type*}
    (A : SparseMap d m) (f : Fin d↪I) (g : Fin m↪I) (h : ∀ i j,f i≠g j)
    (a : WireAdd I) (ha : a∈(A.onRegisters f g h).ops) :
    a.target∈Set.range g := by
  rw [SparseMap.onRegisters,WireCircuit.ops_map] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  unfold SparseMap.toWireCircuit WireCircuit.ops at hb
  obtain ⟨L,hL,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨M,_,rfl⟩ := List.mem_map.mp hL
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨c.1,rfl⟩

theorem WireCircuit.map_inl_eval {I J : Type*} [DecidableEq I] [DecidableEq J]
    (C : WireCircuit I) (x : I→Bit) (y : J→Bit) :
    (WireCircuit.map (inlEmb I J) C).eval (Sum.elim x y)=Sum.elim (C.eval x) y := by
  funext i
  cases i with
  | inl i => exact congrFun (WireCircuit.eval_map C (inlEmb I J) (Sum.elim x y)) i
  | inr j => exact WireCircuit.eval_map_outside C (inlEmb I J) _ _ (by
      rintro ⟨a,h⟩
      cases h)

end TruthMines.Results.LinearQuantumGV
