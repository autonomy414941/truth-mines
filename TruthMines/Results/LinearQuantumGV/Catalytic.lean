module
public import TruthMines.Results.LinearQuantumGV.ScratchOnly

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

noncomputable def directReadout {a r m : ℕ} (A : SparseMap a m) (B : SparseMap r m) :
    WireCircuit ((Fin a⊕Fin r)⊕Fin m) :=
  A.onRegisters ((inlEmb (Fin a) (Fin r)).trans (inlEmb _ _)) (inrEmb _ _)
    (by intro i j; simp [inlEmb,inrEmb]) ++
    B.onRegisters ((inrEmb (Fin a) (Fin r)).trans (inlEmb _ _)) (inrEmb _ _)
      (by intro i j; simp [inlEmb,inrEmb])

theorem directReadout_eval {a r m : ℕ} (A : SparseMap a m) (B : SparseMap r m)
    (x : Fin a⊕Fin r→Bit) (y : Word m) :
    (directReadout A B).eval (Sum.elim x y)=
      Sum.elim x (y+A.matrix.mulVec (fun i=>x (.inl i))+B.matrix.mulVec (fun i=>x (.inr i))) := by
  let fA := (inlEmb (Fin a) (Fin r)).trans (inlEmb (Fin a⊕Fin r) (Fin m))
  let fB := (inrEmb (Fin a) (Fin r)).trans (inlEmb (Fin a⊕Fin r) (Fin m))
  let g := inrEmb (Fin a⊕Fin r) (Fin m)
  have hA : ∀ i j, fA i≠g j := by intro i j; simp [fA,g,inlEmb,inrEmb]
  have hB : ∀ i j, fB i≠g j := by intro i j; simp [fB,g,inlEmb,inrEmb]
  let C := A.onRegisters fA g hA
  let D := B.onRegisters fB g hB
  have hC : C.eval (Sum.elim x y) =
      Sum.elim x (y+A.matrix.mulVec (fun i=>x (.inl i))) := by
    funext i
    cases i with
    | inl i =>
      exact A.onRegisters_outside fA g hA (Sum.elim x y) (.inl i) (by rintro ⟨j,hj⟩; cases hj)
    | inr i =>
      exact A.onRegisters_target fA g hA (Sum.elim x y) i
  have hD (v : Word m) : D.eval (Sum.elim x v) =
      Sum.elim x (v+B.matrix.mulVec (fun i=>x (.inr i))) := by
    funext i
    cases i with
    | inl i =>
      exact B.onRegisters_outside fB g hB (Sum.elim x v) (.inl i) (by rintro ⟨j,hj⟩; cases hj)
    | inr i =>
      exact B.onRegisters_target fB g hB (Sum.elim x v) i
  change (WireCircuit.eval (C++D) (Sum.elim x y))=_
  rw [WireCircuit.eval_append,hC,hD]

theorem directReadout_size {a r m : ℕ} (A : SparseMap a m) (B : SparseMap r m) :
    (directReadout A B).size=A.size+B.size := by
  simp [directReadout,WireCircuit.size_append,SparseMap.onRegisters_size]

theorem directReadout_depth {a r m : ℕ} (A : SparseMap a m) (B : SparseMap r m) :
    (directReadout A B).depth=A.depth+B.depth := by
  simp [directReadout,WireCircuit.depth_append,SparseMap.onRegisters_depth]

noncomputable def conjugatedReadout {a r m : ℕ} (F : WireCircuit (Fin a⊕Fin r))
    (A : SparseMap a m) (B : SparseMap r m) :
    WireCircuit ((Fin a⊕Fin r)⊕Fin m) :=
  WireCircuit.map (inlEmb _ _) F ++ directReadout A B ++
    WireCircuit.map (inlEmb _ _) (WireCircuit.reverse F)

theorem conjugatedReadout_eval {a r m : ℕ} (F : WireCircuit (Fin a⊕Fin r))
    (A : SparseMap a m) (B : SparseMap r m)
    (x : Fin a⊕Fin r→Bit) (y : Word m) :
    (conjugatedReadout F A B).eval (Sum.elim x y)=
      Sum.elim x (y+A.matrix.mulVec (fun i=>F.eval x (.inl i))+
        B.matrix.mulVec (fun i=>F.eval x (.inr i))) := by
  simp only [conjugatedReadout,WireCircuit.eval_append,WireCircuit.map_inl_eval,
    directReadout_eval,WireCircuit.eval_reverse]

theorem conjugatedReadout_size {a r m : ℕ} (F : WireCircuit (Fin a⊕Fin r))
    (A : SparseMap a m) (B : SparseMap r m) :
    (conjugatedReadout F A B).size=2*F.size+A.size+B.size := by
  simp only [conjugatedReadout,WireCircuit.size_append,WireCircuit.size_map,
    WireCircuit.size_reverse,directReadout_size]
  omega

theorem conjugatedReadout_depth {a r m : ℕ} (F : WireCircuit (Fin a⊕Fin r))
    (A : SparseMap a m) (B : SparseMap r m) :
    (conjugatedReadout F A B).depth=2*F.depth+A.depth+B.depth := by
  simp only [conjugatedReadout,WireCircuit.depth_append,WireCircuit.depth_map,
    WireCircuit.depth_reverse,directReadout_depth]
  omega

/-- Compute, read out, uncompute; repeat with all external source inputs
deleted. The second contribution cancels only the dependence on the
initial, arbitrary scratch values. -/
noncomputable def catalyticReadout {a m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m) :
    WireCircuit ((Fin a⊕Fin E.scratch)⊕Fin m) :=
  let A := R.selectCols (leftCol a a)
  let B := (R.selectCols (rightCol a a)).comp E.readout
  conjugatedReadout E.compute A B ++
    conjugatedReadout (WireCircuit.scratchOnly E.compute) [] B

theorem catalyticReadout_eval {a m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m)
    (x : Word a) (s : Word E.scratch) (y : Word m) :
    (catalyticReadout E R).eval (Sum.elim (Sum.elim x s) y)=
      Sum.elim (Sum.elim x s) (y+R.matrix.mulVec (Fin.append x (E.output x))) := by
  classical
  let A := R.selectCols (leftCol a a)
  let B := (R.selectCols (rightCol a a)).comp E.readout
  let z : Fin a⊕Fin E.scratch→Bit := Sum.elim x s
  let c : Word E.scratch := fun i => E.compute.eval (Sum.elim x 0) (.inr i)
  let d : Word E.scratch := fun i => E.compute.eval (Sum.elim 0 s) (.inr i)
  have hz1 : (fun i => E.compute.eval z (.inl i))=x := funext (fun i => E.source_preserved z i)
  have hz2 : (fun i => E.compute.eval z (.inr i))=c+d := by
    funext i
    exact congrFun (E.scratch_decompose x s) (.inr i)
  have hz3 : (fun i => (WireCircuit.scratchOnly E.compute).eval z (.inr i))=d :=
    funext (E.scratchOnly_eval x s)
  rw [catalyticReadout,WireCircuit.eval_append,conjugatedReadout_eval,conjugatedReadout_eval]
  change Sum.elim z (y+A.matrix.mulVec (fun i=>E.compute.eval z (.inl i))+
    B.matrix.mulVec (fun i=>E.compute.eval z (.inr i))+
    (SparseMap.matrix ([] : SparseMap a m)).mulVec
      (fun i=>(WireCircuit.scratchOnly E.compute).eval z (.inl i))+
    B.matrix.mulVec (fun i=>(WireCircuit.scratchOnly E.compute).eval z (.inr i)))=_
  rw [hz1,hz2,hz3,Matrix.mulVec_add]
  simp only [SparseMap.matrix,List.map_nil,List.sum_nil,Matrix.zero_mulVec,add_zero]
  -- Restore the unexpanded B definition, and use the cancellation in characteristic two.
  change Sum.elim z (y+A.matrix.mulVec x+(B.matrix.mulVec c+B.matrix.mulVec d)+B.matrix.mulVec d)=_
  rw [show y+A.matrix.mulVec x+(B.matrix.mulVec c+B.matrix.mulVec d)+B.matrix.mulVec d =
    y+A.matrix.mulVec x+B.matrix.mulVec c by
      have hdd : B.matrix.mulVec d+B.matrix.mulVec d=0 := by
        funext i
        exact bit_add_self _
      calc
        _ = (y+A.matrix.mulVec x+B.matrix.mulVec c)+(B.matrix.mulVec d+B.matrix.mulVec d) := by abel
        _ = _ := by rw [hdd,add_zero]]
  change Sum.elim z (y+A.matrix.mulVec x+B.matrix.mulVec c)=
    Sum.elim z (y+R.matrix.mulVec (Fin.append x (E.output x)))
  rw [SparseMap.split_mulVec]
  have hc : B.matrix.mulVec c=(R.selectCols (rightCol a a)).matrix.mulVec (E.output x) := by
    change ((R.selectCols (rightCol a a)).comp E.readout).matrix.mulVec c= _
    rw [SparseMap.comp_matrix,← Matrix.mulVec_mulVec]
    rfl
  rw [hc]
  congr 1
  abel

theorem catalyticReadout_size {a m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m) :
    (catalyticReadout E R).size ≤
      (4*encoderConstant+33*expansionSamples*2*R.depth+R.depth)*a := by
  let A := R.selectCols (leftCol a a)
  let B := (R.selectCols (rightCol a a)).comp E.readout
  simp only [catalyticReadout,WireCircuit.size_append,conjugatedReadout_size]
  change 2*E.compute.size+A.size+B.size+
    (2*(WireCircuit.scratchOnly E.compute).size+(SparseMap.size ([] : SparseMap a m))+B.size) ≤ _
  have hF := E.size_bound
  have hF0 := (WireCircuit.scratchOnly_size E.compute).trans hF
  have hA : A.size≤a*R.depth := by
    have h := A.size_le_cols_mul_depth
    rwa [SparseMap.selectCols_depth] at h
  have hB : B.size≤a*(R.depth*(33*expansionSamples)) := by
    have h := B.size_le_cols_mul_depth
    have hh : B.depth≤R.depth*(33*expansionSamples) := by
      change ((R.selectCols (rightCol a a)).comp E.readout).depth≤_
      rw [SparseMap.comp_depth,SparseMap.selectCols_depth]
      exact Nat.mul_le_mul_left _ E.readout_bound
    have hs : E.scratch≤a := by have h := E.scratch_bound; omega
    exact h.trans (Nat.mul_le_mul hs hh)
  simp [SparseMap.size] at *
  nlinarith

theorem catalyticReadout_depth {a m : ℕ} (E : Encoder a) (R : SparseMap (a+a) m) :
    (catalyticReadout E R).depth≤
      4*encoderConstant*E.levels+R.depth*(1+66*expansionSamples) := by
  simp only [catalyticReadout,WireCircuit.depth_append,conjugatedReadout_depth,
    SparseMap.selectCols_depth,SparseMap.comp_depth,WireCircuit.scratchOnly_depth]
  have hF := E.depth_bound
  have hR := E.readout_bound
  have hz : (SparseMap.depth ([] : SparseMap a m))=0 := rfl
  rw [hz]
  nlinarith

end TruthMines.Results.LinearQuantumGV
