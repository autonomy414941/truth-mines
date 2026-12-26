module

public import TruthMines.Results.CycleLibrary.Alignment

/-!
# Stopping each actor just before its source reservation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : Queries S I R V} {s : Trials} {w : Keys} {g : Pt → Pt}

def Approach (i : I) (o : Request Reader S I R V) := ∃ r t, o = .use i (.job (.reserve r t))

def preview (i : I) (o : Request Reader S I R V) : Tag :=
  if h : Approach i o then h.choose_spec.choose else ⟨0,0⟩

def shorten (i : I) : Words Reader S I R V (Slip S I R V) → Words Reader S I R V Tag
  | .done _ => .done ⟨0,0⟩
  | .ask o f => if Approach i o then .done (preview i o) else .ask o fun v => shorten i (f v)

def crop (x : Queries S I R V) (i : I) : Run Reader S I R V Tag :=
  ⟨x.mem,fun p => shorten i (x.pc p)⟩

theorem shorten_ready {r : Reader} {t : Tag} {f : Output → Words Reader S I R V (Slip S I R V)}
    (he : x.pc p = .ask (.use i (.job (.reserve r t))) f) : (crop x i).pc p = .done t := by
  let o : Request Reader S I R V := .use i (.job (.reserve r t))
  have h : Approach i o := ⟨_,_,rfl⟩
  have ht : preview i o = t := by
    rw [preview,dite_eq_left h]
    have := h.choose_spec.choose_spec
    let readTag : Request Reader S I R V → Tag
      | .use _ (.job (.reserve _ v)) => v
      | _ => ⟨0,0⟩
    exact congrArg readTag this.symm
  simp only [crop,he,shorten]
  rw [ite_eq_left h,ht]

theorem crop_bound (hx : x.Bound k) (i : I) : (crop x i).Bound k := by
  intro p
  have h := hx p
  clear hx
  change (shorten i (x.pc p)).Short _
  generalize x.pc p = z at h ⊢
  induction z generalizing k with
  | done => exact trivial
  | ask o f ih =>
    rw [shorten]; split
    · exact trivial
    · obtain ⟨j,hj,hf⟩ := h
      exact ⟨j,hj,fun r => ih r (hf r)⟩

theorem crop_next {o : Request Reader S I R V} {f : o.Result → Words Reader S I R V (Slip S I R V)}
    (he : x.pc p = .ask o f) (hn : ¬Approach i o) :
    (crop x i).move p = crop (x.move p) i := by
  have hb : (crop x i).pc p = .ask o (fun v => shorten i (f v)) := by
    simp [crop,he,shorten,hn]
  rw [moved hb,moved he]
  simp only [crop,Config.mk.injEq,true_and]
  funext j
  by_cases hj : j = p
  · subst j; simp
  · simp [Function.update,hj]

theorem crop_run (hg : Varies g) (h : Wave (After e k g) x i s w) (l : List Reader) :
    ∃ y s' w', Wave (After e k g) y i s' w' ∧ (crop x i).run l = crop y i := by
  induction l generalizing x s w with
  | nil => exact ⟨_,_,_,h,rfl⟩
  | cons p l ih =>
    rw [run_cons]
    cases he : x.pc p with
    | done => exact (unopened hg h p _ he).elim
    | ask o f =>
      by_cases hn : Approach i o
      · obtain ⟨r,t,rfl⟩ := hn
        rw [frozen (shorten_ready he)]; exact ih h
      · have no : ¬Poised x i p := by
          rintro ⟨r,t,f',e'⟩
          exact hn ⟨_,_,(Tree.ask.inj (he.symm.trans e')).1⟩
        obtain ⟨_,_,h'⟩ := h.step (after_contrast e k hg) (mem_univ p) he no
        rw [crop_next he hn]; exact ih h'

theorem crop_finish (hg : Varies g) (h : Wave (After e k g) x i s w)
    (ht : ((crop x i).run l).Finished) :
    ∃ (y : Queries S I R V) (s' : Trials) (w' : Keys) (B : Bundle univ y i),
      Wave (After e k g) y i s' w' ∧ ∀ p, ((crop x i).run l).pc p = .done (B.vert p) := by
  obtain ⟨y,s',w',hy,eq⟩ := crop_run hg h l
  rw [eq] at ht
  have ready (p) (_ : p ∈ (univ : Finset Reader)) : Poised y i p := by
    obtain ⟨t,he⟩ := ht p
    cases ex : y.pc p with
    | done => exact (unopened hg hy p _ ex).elim
    | ask o f =>
      by_cases hn : Approach i o
      · obtain ⟨r,t,rfl⟩ := hn; exact ⟨_,_,_,ex⟩
      · simp [crop,ex,shorten,hn] at he
  obtain ⟨B⟩ := hy.bundle (after_contrast e k hg) ready
  refine ⟨_,_,_,B,hy,fun p => ?_⟩
  rw [eq]; exact shorten_ready (B.ready _ (mem_univ _))

end TruthMines.Results.CycleLibrary
