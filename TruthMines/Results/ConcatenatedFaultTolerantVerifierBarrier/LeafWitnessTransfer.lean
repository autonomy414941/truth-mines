module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RegisterSingleGrouping

/-! Exact environment-conditioned leaf transfer on the physical
data/witness pair, both for the canceled NO reflection and the YES
populated magic-eigenstate witness. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def magicWitnessPrep (z : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x y => if y=0 then magicEigenVec z x else 0

theorem magicWitnessPrep_ket (z : Fin 2) :
    magicWitnessPrep z *ᵥ qubitKet 0=magicEigenVec z := by
  funext x
  simp [Matrix.mulVec,dotProduct,magicWitnessPrep,qubitKet]

def leafWitness : Fin (treeWireCount 0) := ⟨1,by decide⟩

theorem leafWitness_ne_root : leafWitness≠treeRoot 0 := by decide

theorem treeSetRoot_leafWitness (x : ABNOut (treeWireCount 0)) (b : Fin 2) :
    treeSetRoot x b leafWitness=x leafWitness :=
  Function.update_of_ne leafWitness_ne_root _ _

theorem leafEffective_no (x y : ABNOut (treeWireCount 0)) :
    ∃ c : ℂ, treeEffective (1 : Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ)
      x y=c • frameIdealZ 0 := by
  classical
  refine ⟨if y leafWitness=x leafWitness then 1 else 0,?_⟩
  ext b a
  unfold treeEffective frameIdealZ
  simp only [Matrix.of_apply,↓reduceIte,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have he : treeSetRoot y b=treeSetRoot x a ↔ b=a ∧ y leafWitness=x leafWitness := by
    constructor
    · intro h
      exact ⟨by simpa only [treeSetRoot_at] using congrFun h (treeRoot 0),
        by simpa only [treeSetRoot_leafWitness] using congrFun h leafWitness⟩
    · rintro ⟨h0,h1⟩
      funext k
      have hk : k=treeRoot 0 ∨ k=leafWitness := by
        fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hk with rfl|rfl
      · simpa only [treeSetRoot_at] using h0
      · simpa only [treeSetRoot_leafWitness] using h1
  simp only [he]
  split_ifs <;> simp_all

theorem leafMagicOperator_entry (x y : ABNOut (treeWireCount 0)) :
    leafMagicOperator x y =
      if x (treeRoot 0)=y (treeRoot 0) then
        condMat magicRefl1Q (y (treeRoot 0)) (x leafWitness) (y leafWitness) else 0 := by
  have hgen (x y : ABNOut 2) :
      (@pairCtrlOperator 2 magicRefl1Q (0,1)) x y =
      if x 0=y 0 then condMat magicRefl1Q (y 0) (x 1) (y 1) else 0 := by
    have hn : (0:Fin 2)≠1 := by decide
    unfold pairCtrlOperator
    change (if h : (0:Fin 2)≠1 then abnGateUnitary ⟨0,1,h,gateCtrl1 magicRefl1Q⟩ else 1) x y=_
    rw [dite_eq_left hn]
    unfold abnGateUnitary
    rw [Matrix.of_apply]
    have h : ∀ w : Fin 2,w≠0 → w≠1 → x w=y w := by
      intro w h0 h1
      fin_cases w <;> contradiction
    rw [ite_eq_left h]
    change gateCtrl1 magicRefl1Q (x 0,x 1) (y 0,y 1)=_
    unfold gateCtrl1 condMat
    rw [Matrix.of_apply]
    by_cases he : x 0=y 0
    · simp only [he,↓reduceIte]
      split_ifs <;> simp_all [Matrix.one_apply]
    · simp [he]
  exact hgen x y

/-- The single real YES magic reflection, after preparing the
specified magic eigenstate on the witness from |0>, acts by the
desired logical phase regardless of the retained input bit. -/
theorem leafEffective_yes (z : Fin 2) (x y : ABNOut (treeWireCount 0)) (hx : x leafWitness=0) :
    treeEffective (leafMagicOperator*wireSingleOperator leafWitness (magicWitnessPrep z)) x y =
      magicEigenVec z (y leafWitness) • frameIdealZ z := by
  classical
  ext b a
  unfold treeEffective
  rw [Matrix.of_apply,wireSingle_mul_row]
  have he (q : ABNOut 1) :
      leafMagicOperator (treeSetRoot y b) (Function.update (treeSetRoot x a) leafWitness (q 0)) =
      if b=a then condMat magicRefl1Q a (y leafWitness) (q 0) else 0 := by
    rw [leafMagicOperator_entry,Function.update_of_ne leafWitness_ne_root.symm,Function.update_self,
      treeSetRoot_at,treeSetRoot_at,treeSetRoot_leafWitness]
  simp only [he,treeSetRoot_leafWitness,hx,magicWitnessPrep,Matrix.of_apply,↓reduceIte,
    Matrix.smul_apply,smul_eq_mul]
  rw [show (∑ q : ABNOut 1, (if b=a then condMat magicRefl1Q a (y leafWitness) (q 0) else 0) *
      magicEigenVec z (q 0)) =
      ∑ q : Fin 2, (if b=a then condMat magicRefl1Q a (y leafWitness) q else 0)*magicEigenVec z q from
      Fintype.sum_equiv oneBitEquiv _ _ (fun _ => rfl)]
  rw [frameIdealZ_apply]
  by_cases h : b=a
  · simp only [h,↓reduceIte]
    have hh := congrFun (condMat_magicRefl1Q_mulVec_magicEigenVec a z) (y leafWitness)
    change (∑ q, condMat magicRefl1Q a (y leafWitness) q*magicEigenVec z q) =
      (if a=1 ∧ z=1 then (-1:ℂ) else 1)*magicEigenVec z (y leafWitness) at hh
    rw [hh]
    have hz : (if a=1 ∧ z=1 then (-1:ℂ) else 1)=framePhaseOnBit z a := by
      fin_cases a <;> fin_cases z <;> simp [framePhaseOnBit]
    rw [hz,mul_comm]
  · simp [h]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
