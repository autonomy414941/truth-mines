module

public import TruthMines.Results.Nonrobust.Charge

/-!
# A simultaneous set of proposed payments specifies a label
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

theorem Gap.different (h : Gap x i d c) (hx : x.Bound n)
    {f g : Reply → Words .X I R V} {j k j' k' : Bool} {v : Label}
    (hp : x.pc p = .ask (.use i (.redeem r u j k)) f)
    (hq : x.pc q = .ask (.use i (.redeem r v j' k')) g) : p = q := by
  by_contra ne
  have bad := h.bad.next p p |>.next q q
  have ht := ((show (put x i (here (name false d 0) c)).Bound n from hx).next p).next q
  rw [swap_ops x hp hq ne] at ht
  rw [swap_ops x hp hq ne,swap_ops x hp hq ne] at bad
  simp only [applyOp,Set.notMem_empty,ite_false,Set.mem_insert_iff,true_or,ite_true,fail] at ht bad
  exact bad.not_same (p := q) ht rfl (by simp only [put_pc,update_self])

structure Payments (x : Run .X I R V) (i : I) where
  role : Actor → Actor
  val : Actor → Label
  ready : ∀ p, ∃ d k f, x.pc p = .ask (.use i (.redeem (role p) (val p) d k)) f

theorem uniq {l l' : Label} (hc : Reserved c normal) (a : Fits c l) (b : Fits c l') :
    l = l' := by
  obtain ⟨v,hv⟩ := hc
  have eq := (a _ hv).trans (b _ hv).symm
  simpa [block] using eq

theorem Gap.paid (h : Gap x i d c) (hx : x.Bound n) (E : Payments x i) :
    (∀ r, Reserved c r) ∧ ∃ l, Fits c l ∧ ∀ p, face (E.role p) d l = E.val p := by
  have hinj : Injective E.role := by
    intro p q eq
    obtain ⟨_,_,_,hp⟩ := E.ready p
    obtain ⟨_,_,_,hq⟩ := E.ready q
    rw [eq] at hp
    exact h.different hx hp hq
  have ok (p : Actor) : Accept Set.univ c d (E.role p) (E.val p) := by
    obtain ⟨_,_,_,hp⟩ := E.ready p
    exact h.valid hx hp
  have all (r : Actor) : Reserved c r := by
    obtain ⟨p,rfl⟩ := Finite.surjective_of_injective hinj r
    exact (ok p).1
  obtain ⟨a,_,ha,_⟩ := (ok normal).2
  refine ⟨all,a.rest.2.1,ha,fun p => ?_⟩
  obtain ⟨b,_,hb,he⟩ := (ok p).2
  rwa [uniq (all normal) ha hb]

structure Position (x : Run .X I R V) (i : I) (d : Bool) (c : Book) : Prop where
  gap : Gap x i d c
  start : get x i = here (name false d 0) c

theorem startAt (h : Gap x i d c) : Position (put x i (here (name false d 0) c)) i d c := by
  refine ⟨fun a b ha hb he hf => ?_,get_put _ _ _⟩
  rw [put_put,put_put]; exact h a b ha hb he hf

theorem Gap.away (h : Gap x i d c) {g : Call Actor (hom .X I R V)}
    {f : g.Result → Words .X I R V} (hp : x.pc p = .ask g f)
    (hg : ¬g.Here i) : Gap (x.move p) i d c := by
  intro a b ha hb he hf
  rw [←put_other hp hg,←put_other hp hg]
  exact (h a b ha hb he hf).next p p

theorem Position.add (h : Position x i d c) (hx : x.Bound n)
    {f : Reply → Words .X I R V} (hp : x.pc p = .ask (.use i (.reserve r u)) f) :
    Position (x.move p) i d (insert (r,u) c) := by
  have hn := h.gap.reserve hx hp
  have fro : put x i (here (name false d 0) c) = x := h.start ▸ put_get _ _
  have m : x.move p = put {x with pc := update x.pc p (f (offer .X (name false d 0) r))}
      i (here (name false d 0) (insert (r,u) c)) := by
    conv => lhs; rw [←fro,put_moved hp]
    simp only [applyOp,ite_eq_right hn]
  rw [m]
  apply startAt
  intro a b ha hb he hf
  have adv := (h.gap a b ha hb he hf).next p p
  rw [put_moved hp,put_moved hp] at adv
  simp only [applyOp,ite_eq_right hn,offer_x (b := name false d 0) he,
    offer_x (b := name false d 0) hf] at adv
  exact adv

end Verify

end TruthMines.Results.Nonrobust
