module

public import TruthMines.Results.CycleLibrary.Evidence

/-!
# A unique early label after any reservation returns
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : Queries S I R V} {s : Slip S I R V} {u v : Pt}

/-- A label in a run taken through all reservations before refinements. -/
def Reached (e : Test b) (x : Queries S I R V) (u : Pt) :=
  ∃ l, (x.run l).Finished ∧ ∀ p s, (x.run l).pc p = .done s → s.seen = e.coarseAt p u

theorem Legal.reached (h : Legal e x k) : ∃ u, Reached e x u := by
  obtain ⟨l,hl⟩ := Config.finish h.bound
  obtain ⟨r,hr,u,hu⟩ := (h.run l).finish [] 0
  refine ⟨u,l,hl,fun p s hs => ?_⟩
  obtain ⟨v,hv⟩ := hr p
  exact (seen hs hv).symm.trans (congrArg Prod.fst (hu p v hv))

theorem Reached.get (h : Reached e x u) (hs : x.pc p = .done s) :
    s.seen = e.coarseAt p u := by
  obtain ⟨l,_,hu⟩ := h
  exact hu _ _ (retain hs l)

theorem Reached.back (h : Reached e (x.run l) u) : Reached e x u := by
  obtain ⟨r,hr⟩ := h
  exact ⟨l++r,by rwa [run_append]⟩

theorem Reached.face (h : Legal e x k) (ha : Reached e x u) (hs : x.pc p = .done s)
    (d : Hue) : Emits (launch x d) univ (e.decode p s.seen d) (e.fineAt p d u) := by
  obtain ⟨B,hB⟩ := h.locked hs d
  have hb := ha.get hs
  obtain ⟨l,hl,hu⟩ := ha
  obtain ⟨t,_,ht⟩ := append_run x l (fun _ => respond d)
  have he : (launch x d).run t = launch (x.run l) d := ht
  obtain ⟨r,hr,v,hv⟩ := (h.run l).finish [] d
  have eq : u = v := by
    obtain ⟨z,hz⟩ := hl none
    obtain ⟨w,hw⟩ := hr none
    have e' := (hu _ _ hz).symm.trans ((seen hz hw).symm.trans (congrArg Prod.fst (hv _ _ hw)))
    simpa [Test.coarseAt,block] using e'
  subst v
  obtain ⟨w,hw⟩ := hr p
  have ef := (hB.run t)
  rw [he] at ef
  have eb := ef _ p (mem_univ _) _ hw
  rw [Test.decoded hb (congrArg Prod.snd (hv _ _ hw))] at eb
  rwa [eb]

theorem Reached.unique (ha : Reached e x u) (hb : Reached e x v) (h : Legal e x k)
    (hs : x.pc p = .done s) : u = v := by
  by_contra ne
  obtain ⟨d,hd⟩ := separate (e.line p) (e.vertex p).color ne
  exact hd ((ha.face h hs d).unique (hb.face h hs d) (h.lasts [] d) (mem_univ p))

def label (s : Slip S I R V) : Pt :=
  if h : ∃ u, s.seen = {u} then h.choose else 0

theorem label_of (hs : s.seen = {u}) : label s = u := by
  have h : ∃ v, s.seen = {v} := ⟨u,hs⟩
  rw [label,dite_eq_left h]
  simpa using h.choose_spec.symm.trans hs

def Fixed (e : Test b) (x : Queries S I R V) (u : Pt) :=
  Emits x e.plainReaders (fun _ => label) u

theorem Legal.fixed (h : Legal e x k) : ∃ u, Fixed e x u := by
  apply uniform more e.large h.bound
  rintro l ⟨p,s,hs⟩
  obtain ⟨u,hu⟩ := (h.run l).reached
  refine ⟨u,fun r j hj z hz => ?_⟩
  obtain ⟨v,hv⟩ := ((h.run l).run r).reached
  rw [hu.unique hv.back (h.run l) hs]
  apply label_of
  simpa only [Test.coarseAt,(e.plain_iff j).mp hj,block] using hv.get hz

theorem Fixed.run (hf : Fixed e x u) (l : List Reader) : Fixed e (x.run l) u :=
  Emits.run hf l

theorem Fixed.reached (hf : Fixed e x u) (h : Legal e x k) : Reached e x u := by
  obtain ⟨v,l,hl,hv⟩ := h.reached
  obtain ⟨s,hs⟩ := hl none
  have he := hf l none (by simp) _ hs
  have eq : label s = v := label_of (by simpa [Test.coarseAt,block] using hv _ _ hs)
  rw [he.symm.trans eq]; exact ⟨l,hl,hv⟩

end TruthMines.Results.CycleLibrary
