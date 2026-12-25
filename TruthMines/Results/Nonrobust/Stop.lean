module

public import TruthMines.Results.Nonrobust.Payments

/-!
# Observing the proposed payments before their responses are known
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

abbrev Decoder := Actor → Label → Bool

def charge (i : I) (g : Call Actor (hom .X I R V)) : Option (Actor × Label) :=
  match g.query i with
  | some (.redeem r u _ _) => some (r,u)
  | _ => none

@[simp] theorem at_pay (i : I) (r : Actor) (u : Label) (j k : Bool) :
    charge (R := R) (V := V) i (.use i (.redeem r u j k)) = some (r,u) := by
  erw [charge,Call.use_query]

@[simp] theorem at_res (i : I) (r : Actor) (u : Label) :
    charge (R := R) (V := V) i (.use i (.reserve r u)) = none := by
  erw [charge,Call.use_query]

theorem no_pay {g : Call Actor (hom .X I R V)} (h : ¬g.Here i) : charge i g = none := by
  simp [charge,Call.query,h]

def stop (i : I) (D : Decoder) : Words .X I R V → Words .X I R V
  | .done d => .done d
  | .ask g f => match charge i g with
    | some (r,u) => .done (D r u)
    | none => .ask g fun v => stop i D (f v)

def test (x : Run .X I R V) (i : I) (D : Decoder) : Run .X I R V :=
  ⟨x.mem,fun p => stop i D (x.pc p)⟩

variable {g : Call Actor (hom .X I R V)} {f : g.Result → Words .X I R V} {D : Decoder}

theorem testing (hx : x.Bound n) (i : I) (D : Decoder) : (test x i D).Bound n := by
  intro p
  have hp := hx p
  change (stop _ _ _).Short n
  clear hx
  generalize x.pc p = w at *
  induction w generalizing n with
  | done b => exact trivial
  | ask g f ih =>
    rw [stop]; split
    · exact trivial
    · obtain ⟨j,hj,hf⟩ := hp
      exact ⟨j,hj,fun r => ih r (hf r)⟩

theorem yes_call (hp : x.pc p = .ask g f) (hg : charge i g = none) :
    (test x i D).pc p = .ask g (fun z => stop i D (f z)) := by
  simp only [test,hp,stop,hg]

theorem test_move (hp : x.pc p = .ask g f) (hg : charge i g = none) :
    (test x i D).move p = test (x.move p) i D := by
  rw [moved (yes_call hp hg),moved hp]
  simp only [test,Config.mk.injEq,true_and]
  funext j
  by_cases e : j = p
  · subst j; simp
  · simp [e]

theorem Position.advance (h : Position x i d c) (hx : x.Bound n) (p : Actor) :
    ∃ (y : Run .X I R V) (c' : Book), Position y i d c' ∧ y.Bound n ∧ c ⊆ c' ∧
      ∀ D, (test x i D).move p = test y i D := by
  obtain ⟨g,f,hp⟩ := h.gap.active p
  by_cases hg : g.Here i
  · obtain ⟨o,rfl⟩ := hg
    change Op at o
    cases o with
    | mark a => exact (h.gap.mark hx hp).elim
    | reserve r u =>
      exact ⟨_,_,h.add hx hp,hx.next _,Set.subset_insert _ _,fun _ => test_move hp (at_res ..)⟩
    | redeem r u j k =>
      exact ⟨_,_,h,hx,Set.Subset.rfl,fun D => frozen (show (test x i D).pc p = .done (D r u) by
        simp only [test,hp,stop,at_pay])⟩
  exact ⟨_,_,⟨h.gap.away hp hg,(fixed_other hp hg).trans h.start⟩,hx.next _,Set.Subset.rfl,
    fun _ => test_move hp (no_pay hg)⟩

theorem Position.trace (h : Position x i d c) (hx : x.Bound n) (l : List Actor) :
    ∃ (y : Run .X I R V) (c' : Book), Position y i d c' ∧ y.Bound n ∧ c ⊆ c' ∧
      ∀ D, (test x i D).run l = test y i D := by
  induction l generalizing x c with
  | nil => exact ⟨_,_,h,hx,Set.Subset.rfl,fun _ => rfl⟩
  | cons p l ih =>
    obtain ⟨z,k,hz,hb,hc,he⟩ := h.advance hx p
    obtain ⟨y,c',hy,hb',hs,eq⟩ := ih hz hb
    exact ⟨_,_,hy,hb',hc.trans hs,fun _ => by rw [run_cons,he,eq]⟩

theorem Position.endpoints (h : Position x i d c) (hx : x.Bound n) (ht : (test x i D).Finished) :
    ∃ E : Payments x i, ∀ (D : Decoder) (p : Actor), (test x i D).pc p = .done (D (E.role p) (E.val p)) := by
  have existsPay (p : Actor) : ∃ (r : Actor) (u : Label) (j k : Bool) (f : Reply → Words .X I R V),
      x.pc p = .ask (.use i (.redeem r u j k)) f := by
    obtain ⟨g,f,hp⟩ := h.gap.active p
    obtain ⟨b,hb⟩ := ht p
    by_cases hg : g.Here i
    · obtain ⟨o,rfl⟩ := hg
      change Op at o
      cases o with
      | mark a => exact (h.gap.mark hx hp).elim
      | reserve r u => rw [yes_call hp (at_res ..)] at hb; contradiction
      | redeem r u j k => exact ⟨_,_,_,_,_,hp⟩
    rw [yes_call hp (no_pay hg)] at hb; contradiction
  choose r u j k f he using existsPay
  refine ⟨⟨r,u,fun p => ⟨_,_,_,he p⟩⟩,fun D p => ?_⟩
  have leaf {z : Call Actor (hom .X I R V)} {a : z.Result → Words .X I R V}
      (hp : x.pc p = .ask z a) (hz : charge i z = some (r p,u p)) :
      (test x i D).pc p = .done (D (r p) (u p)) := by simp only [test,hp,stop,hz]
  exact leaf (he p) (at_pay ..)

end Verify

end TruthMines.Results.Nonrobust
