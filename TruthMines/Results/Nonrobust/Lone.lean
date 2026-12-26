module

public import TruthMines.Results.Nonrobust.Descent

/-!
# Delaying the other marks through one process's payment
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify
variable {f : Actor ≃ Actor} {o : Opening x i f}

structure Lone (o : Opening x i f) (p : Actor) (y : Run .X I R V) (c : Book) : Prop where
  pos : Position y i (f p).rest.1 c
  others : ∀ q, q ≠ p → y.pc q = o.next q (false,0)
  bad : Apart (o.partialRun y p {p} c ∅) y

theorem pending_one (o : Opening x i f) (y : Run .X I R V) (p : Actor) (c : Book) (s : Marks) :
    o.partialRun y p {p} c s = put (o.held y {p}) i (.live (f p) {f p} c s) := by
  simp [Opening.partialRun,Opening.stage]

theorem held_self (o : Opening x i f) (p : Actor) (y : Run .X I R V) :
    (o.held y {p}).pc p = y.pc p := by simp [Opening.held]

theorem held_update (o : Opening x i f) (p : Actor) (y : Run .X I R V)
    (w : Words .X I R V) :
    ({o.held y {p} with pc := update (o.held y {p}).pc p w} : Run .X I R V) =
    o.held {y with pc := update y.pc p w} {p} := by
  simp only [Opening.held,Config.mk.injEq,true_and]
  funext j
  by_cases h : j = p
  · subst j; simp
  · simp [h]

theorem held_put (o : Opening x i f) (p : Actor) (y : Run .X I R V) (z : State) :
    o.held (put y i z) {p} = put (o.held y {p}) i z := rfl

theorem Lone.away (h : Lone o p y c) {g : Call Actor (hom .X I R V)}
    {t : g.Result → Words .X I R V} (hp : y.pc p = .ask g t) (hg : ¬g.Here i) :
    Lone o p (y.move p) c := by
  refine ⟨⟨h.pos.gap.away hp hg,(fixed_other hp hg).trans h.pos.start⟩,
    fun j hj => (other hj).trans (h.others _ hj),?_⟩
  have he := (held_self o p y).trans hp
  have bad := h.bad.next p p
  rw [pending_one,put_other he hg] at bad
  rw [pending_one]
  have eq : o.held (y.move p) {p} = (o.held y {p}).move p := by
    rw [moved hp,moved he]
    simp only [Opening.held,Config.mk.injEq,true_and]
    funext j
    by_cases hj : j = p
    · subst j; simp
    · simp [hj]
  rwa [eq]

theorem Lone.add (h : Lone o p y c) (hy : y.Bound n) {t : Reply → Words .X I R V}
    (hp : y.pc p = .ask (.use i (.reserve r u)) t) :
    Lone o p (y.move p) (insert (r,u) c) := by
  refine ⟨h.pos.add hy hp,fun j hj => (other hj).trans (h.others _ hj),?_⟩
  have he := (held_self o p y).trans hp
  have bad := h.bad.next p p
  have hn := h.pos.gap.reserve hy hp
  rw [pending_one,put_moved he] at bad
  rw [pending_one]
  have eq : y.move p =
      put {y with pc := update y.pc p (t (offer .X (f p) r))}
        i (here (name false (f p).rest.1 0) (insert (r,u) c)) := by
    have fro := put_get y i
    rw [h.pos.start] at fro
    conv => lhs; rw [←fro,put_moved hp]
    simp only [applyOp,ite_eq_right hn,offer_x (a := name false (f p).rest.1 0) (b := f p) rfl]
  conv => lhs; rw [eq,held_put,put_put]
  simp only [applyOp,ite_eq_right hn,held_update] at bad
  exact bad

theorem Lone.valid (h : Lone o p y c) (hy : y.Bound n)
    {t : Reply → Words .X I R V} {j k : Bool}
    (hp : y.pc p = .ask (.use i (.redeem r u j k)) t) :
    face r (f p).rest.1 (f p).rest.2.1 = u := by
  by_contra hn
  have falseCheck : ¬ Accept {f p} c (f p).rest.1 r u := by
    rintro ⟨_,a,ha,_,he⟩
    rw [Set.mem_singleton_iff.mp ha] at he
    exact hn he
  let z := {y with pc := update y.pc p (t (false,0))}
  have adv := h.bad.next p p
  have he := (held_self o p y).trans hp
  rw [pending_one,put_moved he] at adv
  have fro := put_get y i
  rw [h.pos.start] at fro
  have eq : y.move p = put z i (.live (name false (f p).rest.1 0) Set.univ c {r}) := by
    conv => lhs; rw [←fro,put_moved hp]
    simp [applyOp,answer,name,z,h.pos.gap.valid hy hp]
  rw [eq] at adv
  simp only [applyOp,Set.notMem_empty,ite_false,answer,falseCheck,held_update,
    show insert r (∅ : Set Actor) = {r} by ext; simp] at adv
  have bad : Apart (o.partialRun z p {p} c {r})
      (put z i (.live (name false (f p).rest.1 0) Set.univ c {r})) := by
    rw [pending_one]; exact adv
  have others (q : Actor) (ne : q ≠ p) : z.pc q = o.next q (false,0) :=
    (update_of_ne ne _ _).trans (h.others q ne)
  obtain ⟨l,hl⟩ := o.complete z others c {r}
  rw [ite_eq_left f.injective] at hl
  have ht := bad.run l []
  rw [hl,run_nil] at ht
  have hz : z.Bound n := by
    have hh := hy.next p; rw [eq] at hh; exact hh
  exact unpaid (a := f p) (b := name false (f p).rest.1 0) hz rfl r c ht

end Verify

end TruthMines.Results.Nonrobust
