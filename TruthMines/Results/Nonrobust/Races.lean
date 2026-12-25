module

public import TruthMines.Results.Nonrobust.Poll

/-!
# Every separating pair must contend on fresh marks
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}
variable {Z : Kit} {u : Config Actor Z Bool} {g h : Call Actor Z}

/-- Pairwise separation suffices. Different pairs may be tested by
different continuations of the same first instructions. -/
theorem apart_target {f : g.Result → Tree Actor Z Bool} {f' : h.Result → Tree Actor Z Bool}
    (hu : u.Bound n) (hp : u.pc p = .ask g f) (hq : u.pc q = .ask h f')
    (ne : p ≠ q) (bad : Apart (u.move p) (u.move q)) :
    g.genuine p ∧ h.genuine q ∧ g.target = h.target ∧ g.target ≠ none := by
  have hp' := (other (x := u) ne).trans hp
  have hq' := (other (x := u) ne.symm).trans hq
  rcases Call.classify u.mem p g q h with w | w | ⟨w,z⟩ | he
  · have no : Apart ((u.move p).move q) (u.move q) := fun d a b => bad d a.of_next b
    refine (no.not_same (p := q) ((hu.next p).next q) ?_ ?_).elim
    · rw [moved hq',moved hq,moved hp]; exact congrArg Prod.fst w
    · rw [moved hq',moved hq,moved hp]; simp only [update_self]; exact congrArg f' (congrArg Prod.snd w)
  · have no : Apart ((u.move q).move p) (u.move p) := fun d a b => bad d b a.of_next
    refine (no.not_same (p := p) ((hu.next q).next p) ?_ ?_).elim
    · rw [moved hp',moved hp,moved hq]; exact congrArg Prod.fst w
    · rw [moved hp',moved hp,moved hq]; simp only [update_self]; exact congrArg f (congrArg Prod.snd w)
  · refine ((bad.next q p).not_same (p := q) ((hu.next p).next q) ?_ ?_).elim
    · rw [moved hq',moved hp',moved hq,moved hp]; exact w
    · rw [other ne.symm,moved hq',moved hq,moved hp]
      simp only [update_self]; exact congrArg f' z
  · exact he

theorem need_mark {o v : Op} {f g : Reply → Words K I R V}
    (hp : x.pc p = .ask (.use i o) f) (hq : x.pc q = .ask (.use i v) g)
    (pq : p ≠ q) (hx : x.Bound n) (bad : Apart (x.move p) (x.move q)) :
    ¬Marked (get x i) ∧ IsMark o := by
  let z := get x i
  have rwx : put x i z = x := put_get _ _
  rw [← rwx] at bad
  obtain ⟨k,hk,hk'⟩ := third p q
  have hy : (put x i z).Bound n := hx
  have init : ¬Marked z := by
    intro hz
    refine (bad.next q p).not_same (p := k) ((hy.next p).next q) ?_ ?_
    · rw [swap_ops x hp hq pq,swap_ops x hq hp pq.symm,commute K z hz]
      rfl
    · rw [other hk',other hk,other hk,other hk']
  refine ⟨init,?_⟩
  by_contra ho
  have no : Apart (((put x i z).move p).move q) ((put x i z).move q) :=
    fun d a b => bad d a.of_next b
  refine no.not_same (p := k) ((hy.next p).next q) ?_ ?_
  · rw [swap_ops x hp hq pq,put_moved hq,initial K init ho]; rfl
  · rw [other hk',other hk,other hk']

theorem fresh_marks {o v : Op} {f g : Reply → Words K I R V}
    (hp : x.pc p = .ask (.use i o) f) (hq : x.pc q = .ask (.use i v) g)
    (pq : p ≠ q) (hx : x.Bound n) (bad : Apart (x.move p) (x.move q)) :
    get x i = .fresh ∧ IsMark o := by
  obtain ⟨init,ho⟩ := need_mark hp hq pq hx bad
  refine ⟨?_,ho⟩
  obtain ⟨a,rfl⟩ := ho
  obtain ⟨b,rfl⟩ := (need_mark hq hp pq.symm hx bad.flip).2
  cases e : get x i with
  | fresh => rfl
  | poll =>
    have eq := put_get x i
    rw [e] at eq
    exact (no_poll hp hq pq hx (by rwa [eq])).elim
  | _ => rw [e] at init; exact (init trivial).elim

end TruthMines.Results.Nonrobust
