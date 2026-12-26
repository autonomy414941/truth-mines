module

public import TruthMines.Results.Nonrobust.Front

/-!
# A constant early label controls every attainable payment
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

def expect (x : Run .X I R V) (i : I) (d : Bool) (D : Decoder) := test (base x i d) i D
def Fixed (x : Run .X I R V) (i : I) (l : Label) := ∀ v, Front i v x → v = l

def Allows (d : Bool) (l : Label) (r : Actor) (u : Label) :=
  ∃ v, Near d l v ∧ face r d v = u

variable {l l' : Label} {D : Decoder} {g : Call Actor (hom .X I R V)}
  {f : g.Result → Words .X I R V} {bit : Bool}

theorem expect_bound (hx : x.Bound n) (i : I) (d : Bool) (D : Decoder) :
    (expect x i d D).Bound n := testing hx i D

theorem expect_away (hp : x.pc p = .ask g f) (hg : ¬g.Here i) :
    (expect x i d D).move p = expect (x.move p) i d D := by
  unfold expect base
  rw [test_move (show (put x i (full (name false d 0))).pc p = _ from hp) (no_pay hg)]
  rw [put_other hp hg]

theorem Fixed.allows (h : Fixed x i l) (hx : x.Bound n) (st : Stable I R V n) (he : Early x i)
    (out : (expect x i d D).Possible bit) :
    ∃ r u, Allows d l r u ∧ D r u = bit := by
  obtain ⟨w,q,hq⟩ := out
  induction w generalizing x with
  | nil =>
    obtain ⟨r,u,f,e⟩ | ⟨g,f,e,hg⟩ := he.must hx q
    · have hq' := yes_call (D := D) (show (base x i d).pc q = _ from e)
        (at_res (R := R) (V := V) i r u)
      rw [run_nil,expect,hq'] at hq; contradiction
    · have hq' := yes_call (D := D) (show (base x i d).pc q = _ from e) (no_pay hg)
      rw [run_nil,expect,hq'] at hq; contradiction
  | cons p w ih =>
    rw [run_cons] at hq
    obtain ⟨r,u,f,e⟩ | ⟨g,f,e,hg⟩ := he.must hx p
    · obtain ⟨v,hv⟩ := he.has_front hx
      obtain rfl : v = l := h _ hv
      obtain ⟨hb,real⟩ := hv.observer he hx e d
      have ht : (base x i d).Bound n := hx
      have ep : (base x i d).pc p = _ := e
      have pos := (he.basePos d).add ht ep
      rw [expect,test_move ep (at_res ..)] at hq
      obtain ⟨z,hz,hreal,j,hj⟩ := pos.extend (ht.next p)
        (D := D) (b := bit) ⟨w,q,hq⟩
      have lock := pos.locked (ht.next p) st (r := r) ⟨u,.inl rfl⟩ real hreal
        (by rintro t (rfl | hh); exact hb; contradiction) hz
      exact ⟨j,_,⟨z,((face_eq ..).mp lock).2,rfl⟩,hj⟩
    · rw [expect_away e hg] at hq
      exact ih (fun v hv => h v (.earlier e hg hv)) (hx.next p) (he.advance e hg) hq

def reading (d : Bool) (l : Label) : Decoder := fun r u => decide (Allows d l r u)

theorem read_near (h : Fixed x i l) (hx : x.Bound n) (st : Stable I R V n) (he : Early x i)
    (out : (expect x i d (reading d l)).Possible bit) : bit = true := by
  obtain ⟨_,_,a,rfl⟩ := h.allows hx st he out
  exact decide_eq_true a

theorem read_far (h : Fixed x i l') (hx : x.Bound n) (st : Stable I R V n) (he : Early x i)
    (far : ¬Wide d (l-l')) (out : (expect x i d (reading d l)).Possible bit) :
    bit = false := by
  obtain ⟨r,u,⟨v,near,eq⟩,rfl⟩ := h.allows hx st he out
  refine decide_eq_false ?_
  rintro ⟨w,nw,ew⟩
  exact far (three d l w v l' nw ((face_eq ..).mp (ew.trans eq.symm)).2 near.symm)

end Verify

end TruthMines.Results.Nonrobust
