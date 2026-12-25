module

public import TruthMines.Results.Nonrobust.Tables

/-!
# State commutation away from the first mark
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {K : Kind} {a : Actor} {m s : Marks} {c : Book}

def Marked : State → Prop
  | .fresh | .poll => False
  | _ => True

theorem commute (k : Kind) (z : State) (hz : Marked z) (u v : Op) :
    (applyOp k v (applyOp k u z).1).1 = (applyOp k u (applyOp k v z).1).1 := by
  cases z with
  | fresh | poll => exact hz.elim
  | broken => simp [fail]
  | voting w t =>
    cases u <;> cases v <;> simp only [applyOp,fail] <;> split_ifs <;>
      simp [Set.insert_comm] at * <;> grind
  | live a m c s =>
    cases u <;> cases v <;>
      simp only [applyOp,fail] <;> split_ifs <;>
      simp [Set.insert_comm] at * <;> grind

def IsMark (o : Op) : Prop := ∃ a : Actor, o = .mark a

theorem initial (K : Kind) {z : State} (h : ¬Marked z) {o : Op} (ho : ¬ IsMark o) :
    (applyOp K o z).1 = z := by
  cases z <;> cases o <;> simp_all [IsMark,Marked,applyOp]

theorem offer_regular (k : Kind) {r : Actor} (h : square r = none)
    (a b : Actor) (he : a.rest.2.1 = b.rest.2.1 ∨ k = .X) : offer k a r = offer k b r := by
  cases k
  · simp [offer,h]
  · have eq := he.resolve_right (by decide)
    simp [offer,h,eq]

theorem answer_regular (k : Kind) {r : Actor} (h : square r = none) (a b : Actor)
    (hw : a.win = b.win ∨ k = .Y) (m : Marks) (c : Book) (u : Label) (d t : Bool) :
    answer k a m c r u d t = answer k b m c r u d t := by
  cases k
  · have eq := hw.resolve_right (by decide)
    simp [answer,h,eq,Accept,face]
  · simp [answer,h]

theorem sameMark (k : Kind) (b : Actor) (m : Marks) (c : Book) (s : Marks) :
    (applyOp k (.mark b) (.live a m c s)).2 = (false,0) := by
  simp only [applyOp]; split <;> rfl

end TruthMines.Results.Nonrobust
