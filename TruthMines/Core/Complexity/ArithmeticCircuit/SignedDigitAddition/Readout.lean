module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Batch
import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Theorem

/-!
# Connecting each interim digit to its single incoming transfer

The second stage reads the first-stage array only. The appended
additions cannot feed one another and all finish in one more physical
tick. The first incoming transfer and the last interim are the
ordinary zero constants of the arithmetic circuit model.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
open Brent

variable {n : ℕ} {r a b : ℤ}

def interimWire (P : Packed n r a b n) (i : Fin (n+1)) :
    WireRef ℤ (Inputs n a b) P.size :=
  Fin.lastCases (motive := fun _ => WireRef ℤ (Inputs n a b) P.size) (.inr (.inl 0))
    (fun j => P.wire j j.isLt false) i

def incomingWire (P : Packed n r a b n) (i : Fin (n+1)) :
    WireRef ℤ (Inputs n a b) P.size :=
  Fin.cases (motive := fun _ => WireRef ℤ (Inputs n a b) P.size) (.inr (.inl 0))
    (fun j => P.wire j j.isLt true) i

theorem eval_interimWire (P : Packed n r a b n) (x y : Fin n → Digit a b) (i : Fin (n+1)) :
    MvPolynomial.eval (inputValues x y) (evalWire P.dag (interimWire P i)) =
      interimAt r (canonical r a b) (fun j => (x j).val+(y j).val) i := by
  induction i using Fin.lastCases with
  | last => simp [interimAt,interimWire]
  | cast j =>
    simp only [interimAt,interimWire,Fin.lastCases_castSucc,P.evalWire_eq]
    exact lane_eval r j false x y

theorem eval_incomingWire (P : Packed n r a b n) (x y : Fin n → Digit a b) (i : Fin (n+1)) :
    MvPolynomial.eval (inputValues x y) (evalWire P.dag (incomingWire P i)) =
      incomingAt (canonical r a b) (fun j => (x j).val+(y j).val) i := by
  induction i using Fin.cases with
  | zero => simp [incomingAt,incomingWire]
  | succ j =>
    simp only [incomingAt,incomingWire,Fin.cases_succ,P.evalWire_eq]
    exact lane_eval r j true x y

structure Finished (P : Packed n r a b n) (k : ℕ) where
  ext : ClockExt P.dag
  work : ext.size≤P.size+k
  clock : horizon ext.dag≤localBudget a b+1
  wire : ∀ i : Fin (n+1), i.val<k → WireRef ℤ (Inputs n a b) ext.size
  evalWire_eq : ∀ i h, evalWire ext.dag (wire i h) =
    evalWire P.dag (interimWire P i) + evalWire P.dag (incomingWire P i)

/-- Read all requested output slots with one extra shared physical layer. -/
theorem finish (P : Packed n r a b n) (k : ℕ) (hk : k≤n+1) :
    Nonempty (Finished P k) := by
  induction k with
  | zero =>
    refine ⟨⟨ClockExt.ident P.dag,by simp [ClockExt.ident,DagExt.refl],?_,?_,?_⟩⟩
    · exact P.clock.trans (by omega)
    · intro i h; exact False.elim (by omega)
    · intro i h; exact False.elim (by omega)
  | succ k ih =>
    obtain ⟨R⟩ := ih (by omega)
    let j : Fin (n+1) := ⟨k,by omega⟩
    let L := R.ext.lift (interimWire P j)
    let U := R.ext.lift (incomingWire P j)
    let E := R.ext.follow (ClockExt.append R.ext.dag .add (by decide) L U)
    have depth : horizon E.dag≤localBudget a b+1 := by
      change max (horizon R.ext.dag) (max (arrival R.ext.dag L) (arrival R.ext.dag U)+1)≤_
      have h₁ : arrival R.ext.dag L≤localBudget a b := calc
        _ = arrival P.dag (interimWire P j) := R.ext.liftTime _
        _ ≤ _ := (Prefix.arrival_le_end _ _).trans P.clock
      have h₂ : arrival R.ext.dag U≤localBudget a b := calc
        _ = arrival P.dag (incomingWire P j) := R.ext.liftTime _
        _ ≤ _ := (Prefix.arrival_le_end _ _).trans P.clock
      have h₃ := R.clock
      omega
    have cost : E.size≤P.size+(k+1) := by
      change R.ext.size+1≤_
      have h := R.work
      omega
    let wire (i : Fin (n+1)) (_ : i.val<k+1) : WireRef ℤ (Inputs n a b) E.size :=
      if h : i.val<k then WireRef.weaken (R.wire i h) else .inr (.inr (Fin.last R.ext.size))
    refine ⟨⟨E,cost,depth,wire,?_⟩⟩
    intro i hi
    change evalWire (.snoc R.ext.dag .add L U) (wire i hi)=_
    dsimp only [wire,E,ClockExt.follow,ClockExt.append,DagExt.snocGate,DagExt.refl]
    by_cases h : i.val<k
    · rw [dite_eq_left h,evalWire_weaken,R.evalWire_eq]
    · rw [dite_eq_right h,evalWire_last]
      have eq : i=j := Fin.ext (by dsimp [j]; omega)
      subst i
      change evalWire R.ext.dag L + evalWire R.ext.dag U=_
      dsimp only [L,U]
      rw [R.ext.lift_eval,R.ext.lift_eval]

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
