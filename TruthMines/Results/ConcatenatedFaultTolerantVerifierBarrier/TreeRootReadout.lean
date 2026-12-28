module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalLeafStage

/-! Readout at the retained root. Composing an arbitrary two-by-two
operator on that root before or after the entire physical hierarchy
is exactly composition on its effective matrix, with all other
environment coordinates held fixed. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem wireSingle_mul_row {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (ABNOut n) (ABNOut n) ℂ) (x y : ABNOut n) :
    (B*wireSingleOperator i A) x y =
      ∑ z : ABNOut 1, B x (Function.update y i (z 0))*A (z 0) (y i) := by
  unfold wireSingleOperator
  rw [wireLift_mul_row]
  simp only [wirePatch_single_update,singleQubitOperator,Matrix.of_apply,wireSlice]
  rfl

def oneBitEquiv : ABNOut 1 ≃ Fin 2 :=
  ⟨fun z => z 0,fun b _ => b,
    fun z => funext fun i => by have hi : i=0 := Subsingleton.elim _ _; subst i; rfl,
    fun b => rfl⟩

theorem treeEffective_rootPost {r : ℕ}
    (B : Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ABNOut (treeWireCount r)) :
    treeEffective (wireSingleOperator (treeRoot r) A*B) x y=A*treeEffective B x y := by
  classical
  ext b a
  unfold treeEffective
  rw [Matrix.of_apply,wireSingleOperator_mulVec_col,Matrix.mul_apply]
  simp only [Matrix.of_apply,treeSetRoot,Function.update_idem]
  exact Fintype.sum_equiv oneBitEquiv _ _ (fun _ => rfl)

theorem treeEffective_rootPre {r : ℕ}
    (B : Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ABNOut (treeWireCount r)) :
    treeEffective (B*wireSingleOperator (treeRoot r) A) x y=treeEffective B x y*A := by
  classical
  ext b a
  unfold treeEffective
  rw [Matrix.of_apply,wireSingle_mul_row,Matrix.mul_apply]
  simp only [Matrix.of_apply,treeSetRoot,Function.update_idem]
  exact Fintype.sum_equiv oneBitEquiv _ _ (fun _ => rfl)

/-- The standard H-Z-H bit transform, applied to the actual recovered
logical root. -/
theorem hadamard_frameIdealZ_hadamard (z : Fin 2) :
    hadamard1Q*frameIdealZ z*hadamard1Q=if z=0 then 1 else pauliXMat := by
  fin_cases z
  · simp [frameIdealZ,hadamard1Q_mul_self]
  · change hadamard1Q*ABNBellLabel.bZ.pauliMat*hadamard1Q=pauliXMat
    rw [hadamard_mul_bellPauli]
    have h : bellHadamardPhase .bZ=1 := rfl
    rw [h,one_smul,mul_assoc,hadamard1Q_mul_self,mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

def rootReadoutOperator {r : ℕ}
    (B : Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ :=
  wireSingleOperator (treeRoot r) hadamard1Q * B * wireSingleOperator (treeRoot r) hadamard1Q

theorem HierarchicalCircuit.rootReadout_good {Ω : Type*} (F : Ω→Prop) (z : Fin 2)
    {r : ℕ} {T : FaultRectangle Ω 9 r} (d : HierarchicalCircuit T)
    (x y : ABNOut (treeWireCount r)) (hc : d.cleanCompatible F z x y) (hg : ¬T.bad F)
    (h : y (treeRoot r)≠x (treeRoot r)+z) :
    rootReadoutOperator d.operator y x=0 := by
  obtain ⟨c,hc'⟩ := d.operator_good F z x y hc hg
  have he : treeEffective (rootReadoutOperator d.operator) x y =
      c • (if z=0 then 1 else pauliXMat) := by
    unfold rootReadoutOperator
    rw [treeEffective_rootPre,treeEffective_rootPost,hc',Matrix.mul_smul,Matrix.smul_mul,
      hadamard_frameIdealZ_hadamard]
  have hx : treeSetRoot x (x (treeRoot r))=x := by
    funext k; by_cases hk : k=treeRoot r
    · subst k; exact treeSetRoot_at x _
    · exact Function.update_of_ne hk _ _
  have hy : treeSetRoot y (y (treeRoot r))=y := by
    funext k; by_cases hk : k=treeRoot r
    · subst k; exact treeSetRoot_at y _
    · exact Function.update_of_ne hk _ _
  have hh := congrFun (congrFun he (y (treeRoot r))) (x (treeRoot r))
  change rootReadoutOperator d.operator (treeSetRoot y (y (treeRoot r))) (treeSetRoot x (x (treeRoot r))) = _ at hh
  rw [hx,hy,Matrix.smul_apply,smul_eq_mul] at hh
  have hzero : (if z=0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXMat)
      (y (treeRoot r)) (x (treeRoot r))=0 := by
    rcases fin2_eq_zero_or_one z with hz|hz
    · rw [hz,add_zero] at h
      simp [hz,Matrix.one_apply_ne h]
    · rw [hz] at h
      rcases fin2_eq_zero_or_one (x (treeRoot r)) with hx'|hx' <;>
        rcases fin2_eq_zero_or_one (y (treeRoot r)) with hy'|hy' <;>
        rw [hx',hy'] at h ⊢ <;> first | exact False.elim (h rfl) | simp [hz,pauliXMat,SinglePauli.mat]
  rw [hzero,mul_zero] at hh
  exact hh

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
