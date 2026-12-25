module

public import TruthMines.Results.Nonrobust.Radius

/-!
# A last split of early labels would itself yield shorter consensus
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

def Outside (x : Run .X I R V) (i : I) := ∀ p : Actor,
  ∃ (g : Call Actor (hom .X I R V)) (f : g.Result → Words .X I R V),
    x.pc p = .ask g f ∧ ¬g.Here i

variable {L : Actor → Label}

theorem Outside.same (ho : Outside x i) (d : Bool) (D : Decoder) :
    SameStart x (expect x i d D) := by
  constructor
  · intro p g he
    obtain ⟨f,hf⟩ := he
    obtain ⟨j,k,hk,hj⟩ := ho p
    have e := (Tree.ask.inj (hk.symm.trans hf)).1
    subst g
    exact ⟨_,yes_call (show (base x i d).pc p = _ from hk) (no_pay hj)⟩
  · rintro p j o ⟨f,hf⟩
    obtain ⟨t,k,hk,ht⟩ := ho p
    have e := (Tree.ask.inj (hk.symm.trans hf)).1
    subst t
    have ne : j ≠ i := by rintro rfl; exact ht ⟨o,rfl⟩
    exact update_of_ne ne _ _

theorem Outside.step (ho : Outside x i) (h : Early x i) (p : Actor) (d : Bool) (D : Decoder) :
    Early (x.move p) i ∧ (expect x i d D).move p = expect (x.move p) i d D := by
  obtain ⟨_,_,e,ne⟩ := ho p
  exact ⟨h.advance e ne,expect_away e ne⟩

theorem last_fork (hx : x.Bound n) (st : Stable I R V n) (h : Early x i) (ho : Outside x i)
    (branch : ∀ p, Fixed (x.move p) i (L p)) (diff : ∃ p q, L p ≠ L q) : Fork x L := by
  refine ⟨fun p => (h false).active p,diff,fun p q ne => ?_⟩
  obtain ⟨d,far⟩ := separate ne
  let D := reading d (L p)
  refine ⟨_,_,expect_bound hx i d D,ho.same _ _,fun b a c => ?_⟩
  obtain ⟨hp,ep⟩ := ho.step h p d D
  obtain ⟨hq,eq⟩ := ho.step h q d D
  rw [ep] at a
  rw [eq] at c
  have ht := read_near (branch p) (hx.next p) st hp a
  have hf := read_far (branch q) (hx.next q) st hq far c
  simp [ht] at hf

theorem split_impossible {g : Actor → Bool} (hx : x.Bound n) (st : Stable I R V n)
    (split : x.Split g) : False := by
  have both : x.Both := by
    intro b
    obtain ⟨p,hp⟩ := split.onto b
    obtain ⟨d,hd⟩ := solo _ p (hx.next p p)
    have hh : (x.move p).Possible d := ⟨_,_,hd⟩
    rw [←hp,←split.fixed p d hh]
    exact hh.of_next
  apply st x hx _ both
  rintro (_|⟨p,l⟩) i j a b ha hb
  · obtain ⟨_,_,he⟩ := split.active i
    rw [run_nil,he] at ha; contradiction
  · exact (split.fixed p a ⟨l,i,ha⟩).trans (split.fixed p b ⟨l,j,hb⟩).symm

theorem last_impossible (hx : x.Bound n) (st : Stable I R V n) (h : Early x i) (ho : Outside x i)
    (branch : ∀ p, Fixed (x.move p) i (L p)) (diff : ∃ p q, L p ≠ L q) : False := by
  obtain ⟨j,f,g,_,hne,e⟩ := binary (last_fork hx st h ho branch diff)
  obtain ⟨d,far⟩ := separate hne
  let D := reading d (g false)
  refine split_impossible (g := fun p => !(f p).win) (expect_bound hx i d D) st ⟨?_,?_⟩
  · intro b
    refine ⟨f.symm (name (!b) false 0),?_⟩
    simp [name]
  · intro p b hb
    obtain ⟨hp,ep⟩ := ho.step h p d D
    rw [ep] at hb
    have u := branch p
    rw [e p] at u
    cases he : (f p).win with
    | false =>
      rw [he] at u
      exact read_near u (hx.next p) st hp hb
    | true =>
      rw [he] at u
      exact read_far u (hx.next p) st hp far hb

theorem uniform (hx : x.Bound n) (st : Stable I R V n) (h : Early x i) :
    ∃ l, Fixed x i l := by
  obtain ⟨k,hk⟩ := fuel hx
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases pending : ∃ p, Pending x i p
    · obtain ⟨p,hp⟩ := pending
      obtain ⟨l,hl⟩ := h.has_front hx
      exact ⟨l,fun _ e => e.unique hl h hx st hp⟩
    have ho : Outside x i := fun p => (h.must hx p).resolve_left fun hp => pending ⟨p,hp⟩
    have child (p : Actor) : ∃ l, Fixed (x.move p) i l := by
      obtain ⟨_,_,e,ne⟩ := ho p
      obtain ⟨j,hj,hf⟩ := hk.step e
      exact ih _ hj (hx.next p) (h.advance e ne) hf
    choose L branch using child
    refine ⟨L normal,fun l hl => ?_⟩
    cases hl with
    | ready E _ => exact (pending ⟨normal,_,_,_,E.ready normal⟩).elim
    | @earlier _ p _ _ _ _ rest =>
      rw [branch p l rest]
      by_contra ne
      exact last_impossible hx st h ho branch ⟨_,_,ne⟩

end Verify

end TruthMines.Results.Nonrobust
