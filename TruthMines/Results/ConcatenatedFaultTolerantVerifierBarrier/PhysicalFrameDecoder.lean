module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RegisterFrameLayers

/-! The physical scheduled encoder and decoder are the disjoint products
of their exact frame operators. In particular the one-child correction
proved on the 9-qubit space is the actual physical Dec16 operator. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def allFrameLift {L lv r : ℕ} (hlv : lv+1+r=L)
    (A : Matrix (ABNOut 9) (ABNOut 9) ℂ) : Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  ((shorFrameList L lv).map fun bp => wireLift (frameWireEmbedding hlv bp) A).prod

private theorem listProd_map_right_comm {α M : Type*} [Monoid M] (A : α → M) (b : M) :
    ∀ (xs : List α), (∀ x∈xs, A x*b=b*A x) →
    (xs.map A).prod*b=b*(xs.map A).prod
  | [], _ => by simp
  | x::xs, h => by
    simp only [List.map_cons,List.prod_cons,mul_assoc]
    rw [listProd_map_right_comm A b xs (fun y hy => h y (List.mem_cons_of_mem x hy)),
      ←mul_assoc,h x List.mem_cons_self,mul_assoc]

private theorem listProd_map_mul {α M : Type*} [Monoid M] (A B : α → M) :
    ∀ (xs : List α), xs.Nodup → (∀ x y, x≠y → A x*B y=B y*A x) →
    (xs.map A).prod*(xs.map B).prod=(xs.map fun x => A x*B x).prod
  | [], _, _ => by simp
  | x::xs, hnd, h => by
    have hh : (xs.map A).prod*B x=B x*(xs.map A).prod :=
      listProd_map_right_comm A _ xs (fun y hy => h y x (fun he => (List.nodup_cons.1 hnd).1 (he ▸ hy)))
    simp only [List.map_cons,List.prod_cons,mul_assoc]
    rw [←mul_assoc ((xs.map A).prod) (B x),hh,mul_assoc,
      listProd_map_mul A B xs (List.nodup_cons.1 hnd).2 h]

theorem allFrameLift_mul {L lv r : ℕ} (hlv : lv+1+r=L)
    (A B : Matrix (ABNOut 9) (ABNOut 9) ℂ) :
    allFrameLift hlv (A*B)=allFrameLift hlv A*allFrameLift hlv B := by
  unfold allFrameLift
  simp only [wireLift_mul]
  symm
  exact listProd_map_mul _ _ _ (nodup_shorFrameList _ _)
    (fun x y h => wireLift_comm_disjoint (frameWireEmbedding_disjoint hlv h) A B)

private theorem matrix_eq_of_basis {n : ℕ} {A B : Matrix (ABNOut n) (ABNOut n) ℂ}
    (h : ∀ x, A *ᵥ abnBasisKet x=B *ᵥ abnBasisKet x) : A=B := by
  ext x y
  have hh := congrFun (h y) x
  change (A *ᵥ outKet y) x=(B *ᵥ outKet y) x at hh
  rwa [mulVec_outKet,mulVec_outKet] at hh

/-- The seven actual Barenco steps on a local raw triple list implement
the reversible majority permutation on every basis vector, hence on
every quantum state. -/
theorem frameMajorityStep_product (ts : List (Fin 9 × Fin 9 × Fin 9))
    (ht : DisjointWireTriples ts) :
    frameMajorityStep 6 ts * frameMajorityStep 5 ts * frameMajorityStep 4 ts *
      frameMajorityStep 3 ts * frameMajorityStep 2 ts * frameMajorityStep 1 ts *
      frameMajorityStep 0 ts = frameMajorityOperator ts := by
  apply matrix_eq_of_basis
  intro x
  have he (step : Fin 7) : frameMajorityStep step ts=abnLayerUnitary (maj3StepLayer 9 step ts ht) := by
    unfold maj3StepLayer frameMajorityStep
    rw [abnLayerUnitary_padDisjointGates,abnLayerUnitary_ctrl_eq_product]
  simp only [he,←Matrix.mulVec_mulVec,frameMajorityOperator_ket]
  exact seven_step_maj3_mulVec_abnBasisKet ts ht x

private theorem wirePatch_single_update {n : ℕ} (i : Fin n) (x : ABNOut n) (z : ABNOut 1) :
    wirePatch (registerSingle i) x z=Function.update x i (z 0) := by
  funext j
  by_cases hj : j=i
  · subst j
    rw [Function.update_self]
    exact wirePatch_at (registerSingle i) x z 0
  · rw [Function.update_of_ne hj,wirePatch_outside _ _ _ _
      (fun ⟨a,ha⟩ => hj ha.symm)]

private theorem wireSingleOperator_mulVec_sum {n : ℕ} (i : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : ABNOut n → ℂ) (x : ABNOut n) :
    (wireSingleOperator i A *ᵥ v) x =
      ∑ z : ABNOut 1, A (x i) (z 0)*v (Function.update x i (z 0)) := by
  unfold wireSingleOperator
  rw [wireLift_mulVec]
  simp only [wirePatch_single_update,singleQubitOperator,Matrix.of_apply,wireSlice]
  rfl

private theorem wireSingleOperator_mulVec_col {n : ℕ} (i : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (ABNOut n) (ABNOut n) ℂ) (x y : ABNOut n) :
    (wireSingleOperator i A*B) x y =
      ∑ z : ABNOut 1, A (x i) (z 0)*B (Function.update x i (z 0)) y := by
  exact wireSingleOperator_mulVec_sum i A (fun u => B u y) x

/-- Exact entry formula for a list of distinct local Hadamards. -/
theorem frameHadamardProduct_apply (ks : List (Fin 9)) (hk : ks.Nodup) (x y : ABNOut 9) :
    frameHadamardProduct ks x y =
      if ∀ j : Fin 9, j∉ks → x j=y j then (ks.map fun j => pmQubit (y j) (x j)).prod else 0 := by
  classical
  induction ks generalizing x y with
  | nil =>
    change (1 : Matrix (ABNOut 9) (ABNOut 9) ℂ) x y = if _ then 1 else 0
    by_cases h : x=y
    · subst y; simp
    · have hn : ¬∀ j : Fin 9, j∉([] : List (Fin 9)) → x j=y j :=
        fun he => h (funext fun j => he j (by simp))
      rw [ite_eq_right hn,Matrix.one_apply_ne h]
  | cons i ks ih =>
    have hi := (List.nodup_cons.1 hk).1
    have hn := (List.nodup_cons.1 hk).2
    change (wireSingleOperator i hadamard1Q*frameHadamardProduct ks) x y =
      if ∀ j : Fin 9, j∉i::ks → x j=y j then _ else 0
    rw [wireSingleOperator_mulVec_col,Finset.sum_eq_single (fun _ => y i)]
    · rw [ih hn]
      have he : (∀ j : Fin 9, j∉ks → Function.update x i (y i) j=y j) ↔
          (∀ j : Fin 9, j∉i::ks → x j=y j) := by
        constructor
        · intro h j hj
          have hji : j≠i := fun he => hj (List.mem_cons.2 (Or.inl he))
          have hjk : j∉ks := fun he => hj (List.mem_cons.2 (Or.inr he))
          simpa only [Function.update_of_ne hji] using h j hjk
        · intro h j hj
          by_cases hji : j=i
          · subst j; simp
          · rw [Function.update_of_ne hji]
            exact h j (fun he => (List.mem_cons.1 he).elim hji hj)
      have hprod : (ks.map fun j => pmQubit (y j) (Function.update x i (y i) j)).prod =
          (ks.map fun j => pmQubit (y j) (x j)).prod := by
        congr 1
        apply List.map_congr_left
        intro j hj
        have hji : j≠i := fun he => hi (he ▸ hj)
        rw [Function.update_of_ne hji]
      have hh : hadamard1Q (x i) (y i)=pmQubit (y i) (x i) := by
        rw [pmQubit_apply]
        rcases fin2_eq_zero_or_one (x i) with hx|hx <;>
          rcases fin2_eq_zero_or_one (y i) with hy|hy <;> rw [hx,hy] <;> simp [hadamard1Q]
      simp only [he,hprod,hh,List.map_cons,List.prod_cons]
      split_ifs <;> simp
    · intro z _ hz
      rw [ih hn]
      have h : ¬∀ j : Fin 9, j∉ks → Function.update x i (z 0) j=y j := by
        intro he
        apply hz
        funext a
        have h0 := he i hi
        simp only [Function.update_self] at h0
        have ha : a=0 := Subsingleton.elim _ _
        subst a
        exact h0
      rw [ite_eq_right h,mul_zero]
    · simp

theorem frameRowsHadamard_eq_product :
    frameRowsHadamard=frameHadamardProduct [0,3,6] := by
  classical
  ext x y
  rw [frameHadamardProduct_apply _ (by decide)]
  unfold frameRowsHadamard
  rw [Matrix.of_apply]
  have he (j : Fin 9) : j.1%3≠0 ↔ j∉([0,3,6] : List (Fin 9)) := by
    fin_cases j <;> decide
  simp only [he,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  split_ifs <;> ring

theorem frameRootHadamard_eq_product :
    frameRootHadamard=frameHadamardProduct [0] := by
  rw [frameRootHadamard_eq_single]
  simp [frameHadamardProduct]

def frameDecodeStep (s : Fin 16) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  if h : s.1<7 then frameMajorityStep ⟨s.1,h⟩ innerFrameTriples
  else if s=7 then frameHadamardProduct [0,3,6]
  else if h' : s.1<15 then frameMajorityStep ⟨s.1-8,by omega⟩ outerFrameTriples
  else frameHadamardProduct [0]

theorem shorDecLevelLayer_wireLift {L lv r : ℕ} (hlv : lv+1+r=L)
    (s : Fin 16) :
    abnLayerUnitary (shorDecLevelLayer hlv s)=allFrameLift hlv (frameDecodeStep s) := by
  fin_cases s
  · exact shorFrameMajorityLayer_wireLift hlv (0:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (1:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (2:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (3:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (4:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (5:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (6:Fin 7) innerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameHadamardLayer_wireLift hlv [0,3,6]
  · exact shorFrameMajorityLayer_wireLift hlv (0:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (1:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (2:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (3:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (4:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (5:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameMajorityLayer_wireLift hlv (6:Fin 7) outerFrameTriples
      (disjointWireTriples_shorFrameTriples hlv (by decide))
  · exact shorFrameHadamardLayer_wireLift hlv [0]

def frameDecodeOperator : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  frameDecodeStep 15 * frameDecodeStep 14 * frameDecodeStep 13 * frameDecodeStep 12 *
    frameDecodeStep 11 * frameDecodeStep 10 * frameDecodeStep 9 * frameDecodeStep 8 *
    frameDecodeStep 7 * frameDecodeStep 6 * frameDecodeStep 5 * frameDecodeStep 4 *
    frameDecodeStep 3 * frameDecodeStep 2 * frameDecodeStep 1 * frameDecodeStep 0

theorem frameDecodeOperator_eq : frameDecodeOperator=frameDecoder := by
  have hi : frameMajorityStep 6 innerFrameTriples * frameMajorityStep 5 innerFrameTriples *
      frameMajorityStep 4 innerFrameTriples * frameMajorityStep 3 innerFrameTriples *
      frameMajorityStep 2 innerFrameTriples * frameMajorityStep 1 innerFrameTriples *
      frameMajorityStep 0 innerFrameTriples = frameMajorityOperator innerFrameTriples :=
    frameMajorityStep_product _ (by unfold DisjointWireTriples innerFrameTriples; decide)
  have ho : frameMajorityStep 6 outerFrameTriples * frameMajorityStep 5 outerFrameTriples *
      frameMajorityStep 4 outerFrameTriples * frameMajorityStep 3 outerFrameTriples *
      frameMajorityStep 2 outerFrameTriples * frameMajorityStep 1 outerFrameTriples *
      frameMajorityStep 0 outerFrameTriples = frameMajorityOperator outerFrameTriples :=
    frameMajorityStep_product _ (by unfold DisjointWireTriples outerFrameTriples; decide)
  calc
    frameDecodeOperator =
        frameHadamardProduct [0] *
        (frameMajorityStep 6 outerFrameTriples * frameMajorityStep 5 outerFrameTriples *
         frameMajorityStep 4 outerFrameTriples * frameMajorityStep 3 outerFrameTriples *
         frameMajorityStep 2 outerFrameTriples * frameMajorityStep 1 outerFrameTriples *
         frameMajorityStep 0 outerFrameTriples) * frameHadamardProduct [0,3,6] *
        (frameMajorityStep 6 innerFrameTriples * frameMajorityStep 5 innerFrameTriples *
         frameMajorityStep 4 innerFrameTriples * frameMajorityStep 3 innerFrameTriples *
         frameMajorityStep 2 innerFrameTriples * frameMajorityStep 1 innerFrameTriples *
         frameMajorityStep 0 innerFrameTriples) := by
      unfold frameDecodeOperator
      change frameHadamardProduct [0] * frameMajorityStep 6 outerFrameTriples *
        frameMajorityStep 5 outerFrameTriples * frameMajorityStep 4 outerFrameTriples *
        frameMajorityStep 3 outerFrameTriples * frameMajorityStep 2 outerFrameTriples *
        frameMajorityStep 1 outerFrameTriples * frameMajorityStep 0 outerFrameTriples *
        frameHadamardProduct [0,3,6] *
        frameMajorityStep 6 innerFrameTriples * frameMajorityStep 5 innerFrameTriples *
        frameMajorityStep 4 innerFrameTriples * frameMajorityStep 3 innerFrameTriples *
        frameMajorityStep 2 innerFrameTriples * frameMajorityStep 1 innerFrameTriples *
        frameMajorityStep 0 innerFrameTriples = _
      simp only [mul_assoc]
    _ = frameDecoder := by rw [hi,ho,←frameRootHadamard_eq_product,←frameRowsHadamard_eq_product]; rfl

/-- The physical 16-layer decoder equals the product of the exact
correcting operators, with no assumption on the input. -/
theorem shorDecLevel_operator_eq {L lv r : ℕ} (hlv : lv+1+r=L) :
    abnLayerUnitary (shorDecLevelLayer hlv 15) * abnLayerUnitary (shorDecLevelLayer hlv 14) *
    abnLayerUnitary (shorDecLevelLayer hlv 13) * abnLayerUnitary (shorDecLevelLayer hlv 12) *
    abnLayerUnitary (shorDecLevelLayer hlv 11) * abnLayerUnitary (shorDecLevelLayer hlv 10) *
    abnLayerUnitary (shorDecLevelLayer hlv 9) * abnLayerUnitary (shorDecLevelLayer hlv 8) *
    abnLayerUnitary (shorDecLevelLayer hlv 7) * abnLayerUnitary (shorDecLevelLayer hlv 6) *
    abnLayerUnitary (shorDecLevelLayer hlv 5) * abnLayerUnitary (shorDecLevelLayer hlv 4) *
    abnLayerUnitary (shorDecLevelLayer hlv 3) * abnLayerUnitary (shorDecLevelLayer hlv 2) *
    abnLayerUnitary (shorDecLevelLayer hlv 1) * abnLayerUnitary (shorDecLevelLayer hlv 0) =
      allFrameLift hlv frameDecoder := by
  simp only [shorDecLevelLayer_wireLift,←allFrameLift_mul]
  change allFrameLift hlv frameDecodeOperator=_
  rw [frameDecodeOperator_eq]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
