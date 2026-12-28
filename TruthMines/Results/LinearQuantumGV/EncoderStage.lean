module
public import TruthMines.Results.LinearQuantumGV.Expansion
public import TruthMines.Results.LinearQuantumGV.TypedRegisters

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

noncomputable def encoderConstant : ℕ := 198+33*expansionSamples

/-- A systematic encoder is computed into small temporary storage, with
a final bounded-matching readout. The storage is not a clean ancilla
assumption: it will be removed by the catalytic compiler. -/
structure Encoder (k : ℕ) where
  scratch : ℕ
  compute : WireCircuit (Fin k⊕Fin scratch)
  readout : SparseMap scratch k
  levels : ℕ
  scratch_bound : 15*scratch≤2*k
  size_bound : compute.size≤encoderConstant*k
  depth_bound : compute.depth≤encoderConstant*levels
  levels_bound : 2^levels≤max 1 k
  readout_bound : readout.depth≤33*expansionSamples
  targets : ∀ g∈compute.ops, g.target∈Set.range (Sum.inr : Fin scratch→Fin k⊕Fin scratch)

noncomputable def Encoder.output {k : ℕ} (E : Encoder k) (x : Word k) : Word k :=
  E.readout.matrix.mulVec (fun i => E.compute.eval (Sum.elim x (0:Word E.scratch)) (.inr i))

def Encoder.Good {k : ℕ} (E : Encoder k) : Prop :=
  ∀ x : Word k, x≠0 → encoderRate*k≤(hammingNorm (Fin.append x (E.output x)):ℝ)

theorem Encoder.source_preserved {k : ℕ} (E : Encoder k)
    (x : Fin k⊕Fin E.scratch→Bit) (i : Fin k) :
    E.compute.eval x (.inl i)=x (.inl i) := by
  apply WireCircuit.eval_preserved
  intro g hg he
  obtain ⟨j,hj⟩ := E.targets g hg
  rw [he] at hj
  cases hj

noncomputable def zeroEncoder (k : ℕ) : Encoder k :=
  ⟨0,[],[],0,by omega,by simp [WireCircuit.size,WireCircuit.ops],
    by simp [WireCircuit.depth],by simp,by simp [SparseMap.depth],by simp [WireCircuit.ops]⟩

theorem zeroEncoder_good {k : ℕ} (hk : k<64) : (zeroEncoder k).Good := by
  intro x hx
  have h := hammingNorm_pos_of_ne_zero x hx
  rw [hammingNorm_append]
  have h' : (1:ℝ)≤hammingNorm x := by exact_mod_cast h
  have hk' : (k:ℝ)<64 := by exact_mod_cast hk
  push_cast
  unfold encoderRate
  linarith

/-- Register layout for one compression level: a,b each have l wires,
followed by the child's temporary wires. -/
def stageA (k l r : ℕ) : Fin l↪Fin k⊕Fin (l+l+r) :=
  ((leftCol l l).trans (leftCol (l+l) r)).trans (inrEmb _ _)

def stageB (k l r : ℕ) : Fin l↪Fin k⊕Fin (l+l+r) :=
  ((rightCol l l).trans (leftCol (l+l) r)).trans (inrEmb _ _)

def stageChild (k l r : ℕ) : Fin r↪Fin k⊕Fin (l+l+r) :=
  (rightCol (l+l) r).trans (inrEmb _ _)

theorem stageAB_ne (k l r : ℕ) (i j : Fin l) :
    stageA k l r i≠stageB k l r j := by
  intro h
  have hh := congrArg Fin.val (Sum.inr.inj h)
  simp [stageA,stageB,inrEmb,leftCol_apply,rightCol_apply] at hh
  omega

theorem stageAChild_ne (k l r : ℕ) (i : Fin l) (j : Fin r) :
    stageA k l r i≠stageChild k l r j := by
  intro h
  have hh := congrArg Fin.val (Sum.inr.inj h)
  simp [stageA,stageChild,inrEmb,leftCol_apply,rightCol_apply] at hh
  omega

theorem stageBChild_ne (k l r : ℕ) (i : Fin l) (j : Fin r) :
    stageB k l r i≠stageChild k l r j := by
  intro h
  have hh := congrArg Fin.val (Sum.inr.inj h)
  simp [stageB,stageChild,inrEmb,leftCol_apply,rightCol_apply] at hh
  omega

noncomputable def stageCompute₁ {k l : ℕ} (T : SparseMap k l) (r : ℕ) :
    WireCircuit (Fin k⊕Fin (l+l+r)) :=
  T.onRegisters (inlEmb _ _) (stageA k l r) (by intro i j; simp [stageA,inlEmb,inrEmb])

noncomputable def stageCompute₂ {k l : ℕ} (E : Encoder l) :
    WireCircuit (Fin k⊕Fin (l+l+E.scratch)) :=
  WireCircuit.map (disjointSumEmb (stageA k l E.scratch)
    (stageChild k l E.scratch) (stageAChild_ne _ _ _)) E.compute

noncomputable def stageCompute₃ {k l : ℕ} (E : Encoder l) :
    WireCircuit (Fin k⊕Fin (l+l+E.scratch)) :=
  E.readout.onRegisters (stageChild k l E.scratch) (stageB k l E.scratch)
    (fun i j => (stageBChild_ne _ _ _ j i).symm)

noncomputable def stageCompute {k l : ℕ} (T : SparseMap k l) (E : Encoder l) :
    WireCircuit (Fin k⊕Fin (l+l+E.scratch)) :=
  stageCompute₁ T E.scratch++stageCompute₂ (k:=k) E++stageCompute₃ (k:=k) E

/-- The exact clean-input state in registers a,b is the child's
systematic encoder of the nonzero compressed word. -/
theorem stageCompute_state {k l : ℕ} (T : SparseMap k l) (E : Encoder l) (x : Word k) :
    (fun i : Fin (l+l) => (stageCompute T E).eval
      (Sum.elim x (0:Word (l+l+E.scratch))) (.inr (leftCol (l+l) E.scratch i))) =
      Fin.append (T.matrix.mulVec x) (E.output (T.matrix.mulVec x)) := by
  classical
  let r := E.scratch
  let x0 : Fin k⊕Fin (l+l+r)→Bit := Sum.elim x 0
  let x1 := (stageCompute₁ T r).eval x0
  let x2 := (stageCompute₂ (k:=k) E).eval x1
  let x3 := (stageCompute₃ (k:=k) E).eval x2
  let f := disjointSumEmb (stageA k l r) (stageChild k l r) (stageAChild_ne _ _ _)
  have ha1 (i : Fin l) : x1 (stageA k l r i)=T.matrix.mulVec x i := by
    unfold x1 stageCompute₁
    rw [SparseMap.onRegisters_target]
    change 0+T.matrix.mulVec x i=_
    simp
  have hb1 (i : Fin l) : x1 (stageB k l r i)=0 := by
    unfold x1 stageCompute₁
    rw [SparseMap.onRegisters_outside]
    · rfl
    · rintro ⟨j,hj⟩
      exact stageAB_ne _ _ _ j i hj
  have hc1 (i : Fin r) : x1 (stageChild k l r i)=0 := by
    unfold x1 stageCompute₁
    rw [SparseMap.onRegisters_outside]
    · rfl
    · rintro ⟨j,hj⟩
      exact stageAChild_ne _ _ _ j i hj
  have hinput : x1∘f = Sum.elim (T.matrix.mulVec x) (0:Word r) := by
    funext i
    cases i with
    | inl i => exact ha1 i
    | inr i => exact hc1 i
  have ha2 (i : Fin l) : x2 (stageA k l r i)=T.matrix.mulVec x i := by
    have he := congrFun (WireCircuit.eval_map E.compute f x1) (Sum.inl i)
    change x2 (stageA k l r i)=E.compute.eval (x1∘f) (.inl i) at he
    rw [he,hinput,E.source_preserved]
    rfl
  have hc2 (i : Fin r) :
      x2 (stageChild k l r i)=E.compute.eval (Sum.elim (T.matrix.mulVec x) (0:Word r)) (.inr i) := by
    have he := congrFun (WireCircuit.eval_map E.compute f x1) (Sum.inr i)
    change x2 (stageChild k l r i)=E.compute.eval (x1∘f) (.inr i) at he
    rw [he,hinput]
  have hb2 (i : Fin l) : x2 (stageB k l r i)=0 := by
    change (WireCircuit.map f E.compute).eval x1 (stageB k l r i)=0
    rw [WireCircuit.eval_map_outside]
    · exact hb1 i
    · rw [range_disjointSumEmb]
      rintro (⟨j,hj⟩|⟨j,hj⟩)
      · exact stageAB_ne _ _ _ j i hj
      · exact stageBChild_ne _ _ _ i j hj.symm
  have ha3 (i : Fin l) : x3 (stageA k l r i)=T.matrix.mulVec x i := by
    unfold x3 stageCompute₃
    rw [SparseMap.onRegisters_outside]
    · exact ha2 i
    · rintro ⟨j,hj⟩
      exact stageAB_ne _ _ _ i j hj.symm
  have hb3 (i : Fin l) : x3 (stageB k l r i)=E.output (T.matrix.mulVec x) i := by
    unfold x3 stageCompute₃
    rw [SparseMap.onRegisters_target,hb2,zero_add]
    unfold Encoder.output
    rw [show x2 ∘ stageChild k l r = (fun i => E.compute.eval
      (Sum.elim (T.matrix.mulVec x) (0:Word r)) (.inr i)) from funext hc2]
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin l⊕Fin l≃Fin (l+l)).surjective i
  rw [stageCompute,WireCircuit.eval_append,WireCircuit.eval_append]
  cases j with
  | inl j =>
    rw [finSumFinEquiv_apply_left,Fin.append_left]
    exact ha3 j
  | inr j =>
    rw [finSumFinEquiv_apply_right,Fin.append_right]
    exact hb3 j

theorem stageCompute_targets {k l : ℕ} (T : SparseMap k l) (E : Encoder l)
    (g : WireAdd (Fin k⊕Fin (l+l+E.scratch))) (hg : g∈(stageCompute T E).ops) :
    g.target∈Set.range (Sum.inr : Fin (l+l+E.scratch)→Fin k⊕Fin (l+l+E.scratch)) := by
  rw [stageCompute,WireCircuit.ops_append,WireCircuit.ops_append] at hg
  rcases List.mem_append.mp hg with h | h
  · rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨i,hi⟩ := T.onRegisters_all_targets _ _ _ g h1
      exact ⟨_,hi⟩
    · rw [stageCompute₂,WireCircuit.ops_map] at h2
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h2
      obtain ⟨i,hi⟩ := E.targets a ha
      change disjointSumEmb (stageA k l E.scratch) (stageChild k l E.scratch)
        (stageAChild_ne _ _ _) a.target ∈ _
      rw [← hi]
      exact ⟨_,rfl⟩
  · obtain ⟨i,hi⟩ := E.readout.onRegisters_all_targets _ _ _ g h
    exact ⟨_,hi⟩

end TruthMines.Results.LinearQuantumGV
