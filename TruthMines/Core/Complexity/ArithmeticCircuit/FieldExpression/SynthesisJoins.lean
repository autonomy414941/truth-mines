module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.SynthesisPorts

/-!
# Rethreading independent blocks through the shared prefix

This module wraps the two exact local assembly operations in the ordinary
and marked syntax identities. The second operation keeps both orders of
division distinct and charges all four output entries on one array.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

theorem plug_pack (p : Path V) (x : Term V) {w v t s : ℕ}
    (N : VPack D x w t) (P : CPack N.ext.dag p v s) (hn : occurrences (plug p x) ≠ 1) :
    Nonempty (VPack D (plug p x) (w+v+6) (max t s+2)) := by
  let A := fun i j => P.data.get (i,j)
  let X := fun i => (N.get i).keep P.data.ext
  obtain ⟨R⟩ := realize_mulVec A X (max t s)
    (fun i j => (P.data.ready (i,j)).trans (le_max_right _ _))
    (fun i => (Reg.keep_time _ _).le.trans ((N.ready i).trans (le_max_left _ _)))
  have hvA : (fun i j => (A i j).value) = contextMatrix (input (K:=K)) p :=
    funext (fun i => funext (fun j => P.data.value (i,j)))
  have hvX : (fun i => (X i).value) = asVec (x.realize (input (K:=K))) :=
    funext (fun i => (Reg.keep_value _ _).trans (N.value i))
  have hv := contextMatrix_plug (input (K:=K)) p x
  rw [← hvA,← hvX] at hv
  let S := R.relabel (l := valueTag (occurrences (plug p x))) (congrFun hv) (fun i => by exact (ite_eq_right (fun h : i=1 ∧ occurrences (plug p x)=1 => hn h.2)).symm)
  let H := N.withPrefix (P.data.withPrefix S)
  exact ⟨H.relax (by omega) (by omega)⟩

/-- The two alternatives in the time estimate can both be important: the
uniform split keeps four early and two late ticks, whereas small contexts
use the exact gate count after literal folding. -/
theorem join_context (inner outer : Path V) (f : Frame V) {wi wj wo ti tj to' W T : ℕ}
    (I : CPack D inner wi ti) (S : VPack I.data.ext.dag f.side wj tj)
    (O : CPack S.ext.dag outer wo to')
    (htotal : 3 ≤ sideCount (inner ++ f :: outer)+1)
    (hw : wi+wj+wo+fourCost f.pathOp O.shape I.shape (decide (occurrences f.side=1)) ≤ W)
    (hprev : max (max ti tj) to' ≤ T)
    (ht : min (max (max ti to'+4) (tj+2))
       (max (max ti to') tj + fourCost f.pathOp O.shape I.shape (decide (occurrences f.side=1))) ≤ T) :
    Nonempty (CPack D (inner ++ f :: outer) W T) := by
  let A := fun i j => O.data.get (i,j)
  let B := fun i j => ((I.data.get (i,j)).keep S.ext).keep O.data.ext
  let a := (S.get 0).keep O.data.ext
  let b := (S.get 1).keep O.data.ext
  let atom := decide (occurrences f.side=1)
  obtain ⟨R⟩ := realize_four f.pathOp A B a b O.shape I.shape atom (max ti to') tj
    (fun i j => O.data.kind (i,j)) (fun i j => I.data.kind (i,j))
    (by simpa [a,valueTag] using S.kind 0)
    (by simpa [b,atom,valueTag] using S.kind 1)
    (fun i j => (O.data.ready (i,j)).trans (le_max_right _ _))
    (fun i j => (Reg.keep_time _ _).le.trans
      ((Reg.keep_time _ _).le.trans ((I.data.ready (i,j)).trans (le_max_left _ _))))
    ((Reg.keep_time _ _).le.trans (S.ready 0)) ((Reg.keep_time _ _).le.trans (S.ready 1))
  have hvA : regMatrix A = contextMatrix (input (K:=K)) outer :=
    funext (fun i => funext (fun j => O.data.value (i,j)))
  have hvB : regMatrix B = contextMatrix (input (K:=K)) inner :=
    funext (fun i => funext (fun j =>
      (Reg.keep_value _ _).trans ((Reg.keep_value _ _).trans (I.data.value (i,j)))))
  have hvS : (a.value,b.value) = f.side.realize (input (K:=K)) :=
    Prod.ext ((Reg.keep_value _ _).trans (S.value 0)) ((Reg.keep_value _ _).trans (S.value 1))
  let H := I.data.withPrefix (S.withPrefix (O.data.withPrefix R))
  refine ⟨⟨.general, (min_eq_right htotal).symm, ?_⟩⟩
  exact (H.relax (by dsimp [atom] at *; omega) (by dsimp [atom] at *; omega)).relabel
    (fun ij => by simp [pathForm, contextMatrix, hvA,hvB,hvS]) (fun _ => rfl)

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
