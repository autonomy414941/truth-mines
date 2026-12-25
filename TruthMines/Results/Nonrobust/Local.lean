module

public import TruthMines.Results.Nonrobust.Exchange

/-!
# Changing a single instance in a computation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}
variable {Z : Kit} {z z' : State}

/-- Two worlds have disjoint possible bits. -/
def Apart (x y : Config Actor Z Bool) :=
  ∀ d, x.Possible d → y.Possible d → False

theorem Apart.flip {x y : Config Actor Z Bool} (h : Apart x y) : Apart y x :=
  fun d a b => h d b a

theorem back {x : Config Actor Z Bool} {l : List Actor} {d : Bool}
    (h : (x.run l).Possible d) : x.Possible d := by
  obtain ⟨u,i,hi⟩ := h
  exact ⟨l ++ u,i,by rwa [run_append]⟩

theorem Apart.run {x y : Config Actor Z Bool} (h : Apart x y) (l t : List Actor) :
    Apart (x.run l) (y.run t) := fun d a b => h d (back a) (back b)

theorem Apart.next {x y : Config Actor Z Bool} (h : Apart x y) (p q : Actor) :
    Apart (x.move p) (y.move q) := fun d a b => h d a.of_next b.of_next

theorem Apart.not_same {x y : Config Actor Z Bool} (h : Apart x y) (hx : x.Bound n)
    (hm : x.mem = y.mem) (hp : x.pc p = y.pc p) : False := by
  obtain ⟨d,a,b⟩ := common hm hp (hx p)
  exact h d a b

def get (x : Run K I R V) (i : I) : State := x.mem.cells i

def put (x : Run K I R V) (i : I) (z : State) : Run K I R V :=
  ⟨{x.mem with cells := update x.mem.cells i z},x.pc⟩

@[simp] theorem get_put (x : Run K I R V) (i : I) (z : State) : get (put x i z) i = z :=
  update_self _ _ _

@[simp] theorem put_get (x : Run K I R V) (i : I) : put x i (get x i) = x := by
  simp [get,put]

@[simp] theorem put_put (x : Run K I R V) (i : I) (z z' : State) :
    put (put x i z) i z' = put x i z' := by
  simp only [put,hom,bank,device,update_idem]
  rfl

@[simp] theorem put_pc (x : Run K I R V) (i : I) (z : State) :
    (put x i z).pc = x.pc := rfl

theorem put_moved {o : Op} {f : Reply → Words K I R V} (h : x.pc p = .ask (.use i o) f)
    (z : State) :
    (put x i z).move p =
      put {x with pc := update x.pc p (f (applyOp K o z).2)} i (applyOp K o z).1 := by
  rw [moved (show (put x i z).pc p = _ from h)]
  simp only [Call.eval,put,hom,bank,device,update_self,update_idem]

theorem put_other {g : Call Actor (hom K I R V)} {f : g.Result → Words K I R V}
    (h : x.pc p = .ask g f) (hn : ¬g.Here i) (z : State) :
    (put x i z).move p = put (x.move p) i z := by
  rw [moved (show (put x i z).pc p = _ from h),moved h]
  cases g with
  | read | write => rfl
  | post e v => simp only [Call.eval]; split <;> rfl
  | use j o =>
    have ne : j ≠ i := by rintro rfl; exact hn ⟨o,rfl⟩
    simp only [put,Call.eval,hom,bank,device,update_of_ne ne,update_comm ne.symm]

theorem fixed_other {g : Call Actor (hom K I R V)} {f : g.Result → Words K I R V}
    (h : x.pc p = .ask g f) (hn : ¬g.Here i) : get (x.move p) i = get x i := by
  have v := put_other h hn (get x i)
  rw [put_get] at v
  exact (congrArg (fun y => get y i) v).trans (get_put _ _ _)

end TruthMines.Results.Nonrobust
