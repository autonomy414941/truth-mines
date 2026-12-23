module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Basis
public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Timing

/-!
# The first stage of all positions on one physical array

Independent local adders read the original encoded digits. Appending a
lane to the physical array keeps older outputs without copying them.
The clock bound measures the maximum over these independent blocks,
not their sum.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
open Brent

/-- The reserved work of one alphabet-specific lane. -/
noncomputable abbrev localBudget (a b : ℤ) : ℕ := 5*pairCount a b

structure Packed (n : ℕ) (r a b : ℤ) (k : ℕ) where
  size : ℕ
  dag : CircuitDag ℤ (Inputs n a b) size
  work : size≤k*localBudget a b
  clock : horizon dag≤localBudget a b
  wire : ∀ i : Fin n, i.val<k → Bool → WireRef ℤ (Inputs n a b) size
  evalWire_eq : ∀ i h z, evalWire dag (wire i h z)=(lane r i).eval z

theorem pack (n : ℕ) (r a b : ℤ) (k : ℕ) (hk : k≤n) :
    Nonempty (Packed n r a b k) := by
  induction k with
  | zero =>
    refine ⟨⟨0,.nil,by simp,Nat.zero_le _,?_,?_⟩⟩
    · intro i h; exact False.elim (by omega)
    · intro i h; exact False.elim (by omega)
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega)
    let j : Fin n := ⟨k,by omega⟩
    have hsize : (lane (a:=a) (b:=b) r j).size=localBudget a b := lane_size r j
    generalize he : lane (a:=a) (b:=b) r j = L at hsize
    let S := spliceDag P.dag (fun v : Inputs n a b => .inl v) L.dag
    have bound : horizon S.ext.dag ≤ max (horizon P.dag) (0+horizon L.dag) :=
      (splice_clock P.dag (fun v : Inputs n a b => .inl v) 0 (fun _ => le_rfl) L.dag).1
    have hL : horizon L.dag≤localBudget a b := (horizon_le_gates L.dag).trans hsize.le
    have ew : S.ext.size ≤ (k+1)*localBudget a b := calc
      S.ext.size = P.size+L.size := S.size_eq
      _ ≤ k*localBudget a b+localBudget a b := Nat.add_le_add P.work hsize.le
      _ = _ := (Nat.succ_mul ..).symm
    let wire (i : Fin n) (_ : i.val<k+1) (z : Bool) : WireRef ℤ (Inputs n a b) S.ext.size :=
      if h : i.val<k then S.ext.lift (P.wire i h z) else S.mapWire (L.outs z)
    refine ⟨⟨S.ext.size,S.ext.dag,ew,
      bound.trans (by simp only [Nat.zero_add]; exact max_le P.clock hL),wire,?_⟩⟩
    intro i hi z
    by_cases h : i.val<k
    · dsimp only [wire]
      rw [dite_eq_left h,S.ext.lift_eval,P.evalWire_eq]
    · have e : i=j := Fin.ext (by dsimp [j]; omega)
      subst i
      dsimp only [wire]
      rw [dite_eq_right h,S.mapWire_eval]
      change MvPolynomial.bind₁ MvPolynomial.X (L.eval z) = (lane r j).eval z
      rw [MvPolynomial.bind₁_X_left,he]
      rfl

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
