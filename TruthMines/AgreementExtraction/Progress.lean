module

public import TruthMines.AgreementExtraction.Steps

/-!
# Wait-freedom and register access width
-/

@[expose] public noncomputable section

namespace TruthMines.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.LinearizableObjects

variable {P V I D : Type} [Fintype I] {f : Table P V} {t : Test P V I} {w y : W f I D}
    {p q : I}

def cost : Local I D → ℕ
  | .start _ => Fintype.card I + 3
  | .ready _ => Fintype.card I + 2
  | .withdraw _ => Fintype.card I + 1
  | .seek _ l => l.length
  | _ => 0

theorem Move.shorter (a : Move t w p y) (ha : (algorithm f t D).Active w p) :
    cost (y.pc p) < cost (w.pc p) := by
  cases a with
  | post e => simp only [write,update_self,e]; split <;> simp [cost]
  | get e => simp only [issue,update_self,e]; split <;> simp [cost]
  | drop e => simp [write,e,cost]
  | found e _ => simp [advance,e,cost]
  | pass e _ => simp [advance,e,cost]
  | stop h => exact (ha _ (done.mpr h)).elim

theorem progress (f : Table P V) (t : Test P V I) (D : Type) :
    (algorithm f t D).WaitFree :=
  (algorithm f t D).waitFree_of_measure cost fun w p ha => (moves t w p).shorter ha

/-- Each read uses exactly one specified location. -/
abbrev Narrow (M : System I (kit f I D) (Local I D) D) : Prop := M.Narrow

theorem width (f : Table P V) (t : Test P V I) (D : Type) : Narrow (algorithm f t D) := by
  intro p x g h
  cases x with
  | seek d xs =>
    cases xs with
    | nil => contradiction
    | cons q qs =>
      simp only [algorithm] at h
      cases h
      exact ⟨q,fun a b e => by simp [e]⟩
  | _ => cases h

theorem ordinary (f : Table P V) (t : Test P V I) (D : Type) :
    (algorithm f t D).Ordinary := by
  intro u l p q v g hh
  generalize ((algorithm f t D).run u l).pc p = x at hh
  cases x with
  | seek _ xs => cases xs <;> cases hh
  | _ => cases hh

end TruthMines.AgreementExtraction
