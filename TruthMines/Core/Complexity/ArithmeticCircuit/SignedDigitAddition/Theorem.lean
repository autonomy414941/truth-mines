module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Readout

/-!
# A physical realization of Parhami's signed-digit adder

The published exact domain of the two-stage rule is proved in
Classification. The fixed representation can be built on the existing
arithmetic DAG with linear work and depth independent of the number
of supplied digits. All output positions, including the top one, are
read from the same underlying circuit.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
open Brent

/-- The published classification, directly on the set of supplied
digit pairs rather than on an enlarged numerical interval. -/
theorem parhamiSuppliedDigits (r a b : ℤ) (hr : 2≤r) (ha : 0≤a) (hb : 0≤b) (hab : r≤a+b) :
    (∃ (l u : ℤ) (t : ℤ→ℤ), TwoStageOnDigits r a b l u t) ↔
      2<r ∧ 2≤redundancy r a b ∧ (a=1 ∨ b=1 → 3≤redundancy r a b) := by
  rw [← parhamiTwoStage r a b hr ha hb hab]
  exact ⟨
    fun ⟨l,u,t,h⟩ => ⟨l,u,t,(twoStage_iff_supplied_pairs ha hb).mpr h⟩,
    fun ⟨l,u,t,h⟩ => ⟨l,u,t,(twoStage_iff_supplied_pairs ha hb).mp h⟩⟩

/-- One physical signed-digit adder per width. The size and global
horizon are bounds on actual gates, including intermediate gates. -/
theorem canonicalAdderBound (r a b : ℤ) (n : ℕ) :
    ∃ C : MultiCircuit ℤ (Inputs n a b) (Fin (n+1)),
      C.size≤(localBudget a b+1)*n+1 ∧ horizon C.dag≤localBudget a b+1 ∧
      ∀ (x y : Fin n → Digit a b) (i : Fin (n+1)),
        MvPolynomial.eval (inputValues x y) (C.eval i) =
          output r (canonical r a b) (fun j => (x j).val+(y j).val) i := by
  obtain ⟨P⟩ := pack n r a b n le_rfl
  obtain ⟨R⟩ := finish P (n+1) le_rfl
  let C : MultiCircuit ℤ (Inputs n a b) (Fin (n+1)) :=
    ⟨R.ext.size,R.ext.dag,fun i => R.wire i i.isLt⟩
  refine ⟨C,?_,R.clock,?_⟩
  · change R.ext.size≤(localBudget a b+1)*n+1
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (localBudget a b) n]
    have hp := P.work
    have hr := R.work
    omega
  · intro x y i
    change MvPolynomial.eval _ (evalWire R.ext.dag (R.wire i i.isLt))=_
    rw [R.evalWire_eq,map_add,eval_interimWire,eval_incomingWire]
    rfl

/-- The quantitative circuit specification on the published admissible
representations. The explicit constants are given by canonicalAdderBound. -/
theorem carryFreeCircuit : CarryFreeCircuit := by
  intro r a b _ _ _ _ _
  exact ⟨localBudget a b+1,localBudget a b+1,canonicalAdderBound r a b⟩

/-- The actual physical outputs are legal signed digits. Evaluating
them with the original radix weights yields the ordinary integer sum
without wraparound, including for negative supplied values. -/
theorem canonicalAdderSum (r a b : ℤ) (hr : 2<r) (ha : 0≤a) (hb : 0≤b)
    (hρ : 2≤redundancy r a b) (hs : a=1 ∨ b=1 → 3≤redundancy r a b) (n : ℕ) :
    ∃ C : MultiCircuit ℤ (Inputs n a b) (Fin (n+1)),
      C.size≤(localBudget a b+1)*n+1 ∧ horizon C.dag≤localBudget a b+1 ∧
      ∀ x y : Fin n → Digit a b,
        let out := fun i => MvPolynomial.eval (inputValues x y) (C.eval i)
        (∀ i, out i∈Set.Icc (-a) b) ∧
          value r out = value r (fun i => (x i).val)+value r (fun i => (y i).val) := by
  obtain ⟨C,hw,ht,he⟩ := canonicalAdderBound r a b n
  refine ⟨C,hw,ht,?_⟩
  intro x y
  let h := canonical_twoStage hr ha hb hρ hs
  let z := addWords h x y
  have agree : (fun i => MvPolynomial.eval (inputValues x y) (C.eval i)) =
      (fun i => (z i).val) := funext (he x y)
  constructor
  · intro i
    change MvPolynomial.eval (inputValues x y) (C.eval i)∈Set.Icc (-a) b
    rw [congrFun agree i]
    exact (z i).property
  · rw [agree]
    exact addWords_value h x y

/-- An interface that only needs a width-independent rather than an
explicit resource constant; the same physical circuit supplies the digits. -/
theorem circuit_outputs_sum (r a b : ℤ) (hr : 2<r) (ha : 0≤a) (hb : 0≤b)
    (hρ : 2≤redundancy r a b) (hs : a=1 ∨ b=1 → 3≤redundancy r a b) :
    ∃ W T : ℕ, ∀ n : ℕ, ∃ C : MultiCircuit ℤ (Inputs n a b) (Fin (n+1)),
      C.size≤W*n+1 ∧ horizon C.dag≤T ∧
      ∀ x y : Fin n → Digit a b,
        let out := fun i => MvPolynomial.eval (inputValues x y) (C.eval i)
        (∀ i, out i∈Set.Icc (-a) b) ∧
          value r out = value r (fun i => (x i).val)+value r (fun i => (y i).val) :=
  ⟨localBudget a b+1,localBudget a b+1,canonicalAdderSum r a b hr ha hb hρ hs⟩

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
