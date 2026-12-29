module
public import TruthMines.Results.LinearQuantumGV.WireCircuit

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

theorem evalAdds_preserved {I : Type*} [DecidableEq I] (G : List (WireAdd I))
    (x : I→Bit) (i : I) (h : ∀ g∈G,g.target≠i) : evalAdds G x i=x i := by
  induction G generalizing x with
  | nil => rfl
  | cons g G ih =>
    change evalAdds G (g.apply x) i=x i
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp [WireAdd.apply,Ne.symm (h g (by simp))]

theorem WireCircuit.eval_preserved {I : Type*} [DecidableEq I]
    (C : WireCircuit I) (x : I→Bit) (i : I)
    (h : ∀ g∈C.ops,g.target≠i) : C.eval x i=x i :=
  evalAdds_preserved _ _ _ h

theorem evalAdds_map_outside {I J : Type*} [DecidableEq I] [DecidableEq J]
    (G : List (WireAdd I)) (f : I↪J) (x : J→Bit) (j : J) (hj : j∉Set.range f) :
    evalAdds (G.map (WireAdd.map f)) x j=x j :=
  evalAdds_preserved _ _ _ (by
    intro g hg he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact hj ⟨a.target,he⟩)

theorem WireCircuit.eval_map_outside {I J : Type*} [DecidableEq I] [DecidableEq J]
    (C : WireCircuit I) (f : I↪J) (x : J→Bit) (j : J) (hj : j∉Set.range f) :
    (WireCircuit.map f C).eval x j=x j := by
  rw [WireCircuit.eval,WireCircuit.ops_map]
  exact evalAdds_map_outside _ _ _ _ hj

theorem WireCircuit.size_map {I J : Type*} (C : WireCircuit I) (f : I↪J) :
    (WireCircuit.map f C).size=C.size := by simp [WireCircuit.size,WireCircuit.ops_map]

theorem WireCircuit.depth_map {I J : Type*} (C : WireCircuit I) (f : I↪J) :
    (WireCircuit.map f C).depth=C.depth := by simp [WireCircuit.depth,WireCircuit.map]

theorem WireCircuit.size_append {I : Type*} (C D : WireCircuit I) :
    (WireCircuit.size (C++D))=C.size+D.size := by simp [WireCircuit.size,WireCircuit.ops_append]

theorem WireCircuit.depth_append {I : Type*} (C D : WireCircuit I) :
    (WireCircuit.depth (C++D))=C.depth+D.depth := List.length_append

theorem WireCircuit.size_reverse {I : Type*} (C : WireCircuit I) :
    (WireCircuit.reverse C).size=C.size := by simp [WireCircuit.size,WireCircuit.ops_reverse]

theorem WireCircuit.depth_reverse {I : Type*} (C : WireCircuit I) :
    (WireCircuit.reverse C).depth=C.depth := by simp [WireCircuit.depth,WireCircuit.reverse]

def sparseWireAdd {d m : ℕ} (a : Fin m × Fin d) : WireAdd (Fin d ⊕ Fin m) :=
  ⟨Sum.inl a.2,Sum.inr a.1,by simp⟩

noncomputable def SparseLayer.toWireLayer {d m : ℕ} (L : SparseLayer d m) :
    WireLayer (Fin d ⊕ Fin m) where
  adds := L.edges.toList.map sparseWireAdd
  valid := by
    apply List.pairwise_map.mpr
    apply (Finset.nodup_toList L.edges).pairwise_of_forall_ne
    intro a ha b hb hn
    have ha' := Finset.mem_toList.mp ha
    have hb' := Finset.mem_toList.mp hb
    simp [sparseWireAdd,WireAdd.disjoint]
    exact ⟨fun h => hn (L.col_unique _ ha' _ hb' h),fun h => hn (L.row_unique _ ha' _ hb' h)⟩

noncomputable def SparseMap.toWireCircuit {d m : ℕ} (A : SparseMap d m) :
    WireCircuit (Fin d ⊕ Fin m) := A.map SparseLayer.toWireLayer

theorem evalAdds_sparse_inl {d m : ℕ}
    (G : List (Fin m×Fin d)) (x : Fin d⊕Fin m→Bit) (i : Fin d) :
    evalAdds (G.map sparseWireAdd) x (.inl i)=x (.inl i) :=
  evalAdds_preserved _ _ _ (by
    intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    simp [sparseWireAdd])

theorem evalAdds_sparse_inr {d m : ℕ}
    (G : List (Fin m×Fin d)) (x : Fin d⊕Fin m→Bit) (i : Fin m) :
    evalAdds (G.map sparseWireAdd) x (.inr i)=x (.inr i)+
      (G.map fun a => if a.1=i then x (.inl a.2) else 0).sum := by
  induction G generalizing x with
  | nil => simp [evalAdds]
  | cons a G ih =>
    change evalAdds (G.map sparseWireAdd) ((sparseWireAdd a).apply x) (.inr i)=_
    rw [ih]
    have hfun : (fun b : Fin m×Fin d => if b.1=i then
        (sparseWireAdd a).apply x (.inl b.2) else 0) =
        (fun b : Fin m×Fin d => if b.1=i then x (.inl b.2) else 0) := by
      funext b
      simp [WireAdd.apply,sparseWireAdd]
    rw [hfun]
    by_cases h : a.1=i
    · simp [WireAdd.apply,sparseWireAdd,h,add_assoc]
    · simp [WireAdd.apply,sparseWireAdd,h,Ne.symm h]

theorem SparseLayer.wireMatrix_sum {d m : ℕ} (L : SparseLayer d m)
    (x : Word d) (i : Fin m) :
    (L.edges.toList.map fun a => if a.1=i then x a.2 else 0).sum =
      L.matrix.mulVec x i := by
  classical
  rw [Finset.sum_map_toList]
  simp only [Matrix.mulVec,SparseLayer.matrix,Matrix.of_apply,dotProduct,ite_mul,one_mul,zero_mul]
  by_cases h : ∃ j, (i,j)∈L.edges
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single (i,j),Finset.sum_eq_single j]
    · simp [hj]
    · intro b hb hbj
      have hh : (i,b)∉L.edges := fun he => hbj
        (congrArg Prod.snd (L.row_unique _ he _ hj rfl))
      simp [hh]
    · simp
    · intro b hb hbj
      have hh : b.1≠i := fun he => hbj (L.row_unique _ hb _ hj he)
      simp [hh]
    · simp [hj]
  · rw [Finset.sum_eq_zero,Finset.sum_eq_zero]
    · intro j _
      simp [show (i,j)∉L.edges from fun hj => h ⟨j,hj⟩]
    · intro a ha
      have hh : a.1≠i := fun he => h ⟨a.2, by simpa [← he] using ha⟩
      simp [hh]

theorem SparseMap.eval_inl {d m : ℕ} (A : SparseMap d m)
    (x : Fin d⊕Fin m→Bit) (i : Fin d) :
    A.toWireCircuit.eval x (.inl i)=x (.inl i) := by
  induction A generalizing x with
  | nil => rfl
  | cons L A ih =>
    change (WireCircuit.eval (L.toWireLayer :: SparseMap.toWireCircuit A) x (.inl i))=_
    rw [show L.toWireLayer :: SparseMap.toWireCircuit A=[L.toWireLayer]++SparseMap.toWireCircuit A by rfl,
      WireCircuit.eval_append,ih]
    simpa [WireCircuit.eval,WireCircuit.ops,SparseLayer.toWireLayer] using
      (evalAdds_sparse_inl L.edges.toList x i)

theorem SparseMap.eval_inr {d m : ℕ} (A : SparseMap d m)
    (x : Fin d⊕Fin m→Bit) (i : Fin m) :
    A.toWireCircuit.eval x (.inr i)=x (.inr i)+A.matrix.mulVec (fun i => x (.inl i)) i := by
  induction A generalizing x with
  | nil => simp [SparseMap.toWireCircuit,WireCircuit.eval,WireCircuit.ops,evalAdds,SparseMap.matrix]
  | cons L A ih =>
    change WireCircuit.eval ([L.toWireLayer]++SparseMap.toWireCircuit A) x (.inr i)=_
    rw [WireCircuit.eval_append,ih]
    have hsource : (fun j => WireCircuit.eval [L.toWireLayer] x (Sum.inl j)) =
        (fun j : Fin d => x (.inl j))  := by
      funext j
      simpa [WireCircuit.eval,WireCircuit.ops,SparseLayer.toWireLayer] using
        (evalAdds_sparse_inl L.edges.toList x j)
    rw [hsource]
    simp only [WireCircuit.eval,WireCircuit.ops,List.flatMap_cons,List.flatMap_nil,List.append_nil,SparseLayer.toWireLayer] at *
    change evalAdds (L.edges.toList.map sparseWireAdd) x (.inr i)+
      (SparseMap.matrix A).mulVec (fun j=>x (.inl j)) i =
      x (.inr i)+(L.matrix+SparseMap.matrix A).mulVec (fun j=>x (.inl j)) i
    rw [evalAdds_sparse_inr,L.wireMatrix_sum (fun j => x (.inl j)) i,Matrix.add_mulVec,Pi.add_apply,add_assoc]

theorem SparseMap.wire_size {d m : ℕ} (A : SparseMap d m) :
    A.toWireCircuit.size=A.size := by
  induction A with
  | nil => rfl
  | cons L A ih =>
    simp only [SparseMap.toWireCircuit,List.map_cons,WireCircuit.size,WireCircuit.ops,List.flatMap_cons,List.length_append,SparseLayer.toWireLayer,SparseMap.size,List.sum_cons] at ih ⊢
    change (L.edges.toList.map sparseWireAdd).length +
      (SparseMap.toWireCircuit A).size = L.edges.card+SparseMap.size A
    simp only [List.length_map,Finset.length_toList]
    congr 1

theorem SparseMap.wire_depth {d m : ℕ} (A : SparseMap d m) :
    A.toWireCircuit.depth=A.depth := by
  simp [SparseMap.toWireCircuit,WireCircuit.depth,SparseMap.depth]

end TruthMines.Results.LinearQuantumGV
