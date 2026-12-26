module

public import TruthMines.Results.CycleLibrary.Coupling

/-!
# Following only markers through the gate for the extra reader
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}
variable {x : Scene S I R V U} {y : OpeningPlay S I R V}

inductive FrontCode (M : Library S I R V U) (N : ℕ) (p : Reader) (k : ℕ) :
    Phase U → Words Reader S I R V (Next S I R V) → Prop
  | working (z) : FrontCode M N p k (.marking z) (M.markTree N p k z)
  | ready (a : U × Output) :
      FrontCode M N p k (.reserving (.idle a.1)) (.done (M.onward N p a))

abbrev Front (M : Library S I R V U) (e : Test b) (d : Hue) (N : ℕ) :=
  Tracks M e d N (M.FrontCode N)

theorem begin (h : (M.machine e d).Depth (M.play e d []) m) (hm : m ≤ N) :
    M.Front e d N (M.play e d []) (M.plan N) := by
  refine ⟨rfl,m,hm,h,fun p => ⟨N,hm,?_⟩⟩
  change M.FrontCode N p N (M.start p) (M.front N p)
  unfold start front
  split
  · exact .ready (M.init p,0,false,∅)
  · exact .working _

theorem front_step (h : M.Front e d N x y) (p : Reader) (ha : ∃ c f, y.pc p = .ask c f) :
    M.Front e d N ((M.machine e d).step x p) (y.move p) := by
  apply h.advance
  · obtain ⟨_,_,_,ht⟩ := h.local_ok
    obtain ⟨k,_,hp⟩ := ht p
    intro j hd
    unfold System.Decided at hd
    generalize x.pc p = z at hp hd
    generalize y.pc p = t at hp
    cases hp <;> simp [machine,perform] at hd
  intro k hk
  generalize x.pc p = z at hk ⊢
  generalize y.pc p = t at ha hk ⊢
  cases hk with
  | ready => obtain ⟨_,_,he⟩ := ha; contradiction
  | working u =>
    rw [markTree,cut]
    refine ⟨_,_,_,rfl,rfl,fun v => ?_⟩
    cases M.after p (firstJob p) u v with
    | inl z => exact .inl (.working z)
    | inr a => exact .inr (.ready a)

theorem delivered (h : M.Front e d N x y) (ho : Opened y) : HasMark x := by
  obtain ⟨p,hp,t,he⟩ := ho
  obtain ⟨n,_,hn,ht⟩ := h.local_ok
  obtain ⟨k,hk,hv⟩ := ht p
  refine ⟨p,hp,fun z hz => ?_⟩
  have act : (M.machine e d).Active x p := by
    intro j hd; simp [System.Decided,machine,hz,perform] at hd
  obtain ⟨_,_,_⟩ := hn.next act
  cases k with
  | zero => omega
  | succ k =>
    rw [hz,he] at hv
    cases hv

theorem open_full (h : M.Front e d N x y) :
    M.Full e d N x (launch (request y e) d) := by
  obtain ⟨n,hn,hs,ht⟩ := h.local_ok
  refine ⟨h.mem,n,hn,hs,fun p => ?_⟩
  obtain ⟨k,hk,hp⟩ := ht p
  simp only [launch,request,appendCode]
  generalize x.pc p = z at hp ⊢
  generalize y.pc p = t at hp ⊢
  cases hp with
  | working => exact ⟨_,hk,rfl⟩
  | ready => exact ⟨_,hn,rfl⟩

theorem delayed (h : (M.machine e d).Depth (M.play e d []) m) (hm : m ≤ N)
    (l : List Reader) :
    ∃ r, Only l.toFinset r ∧ M.Front e d N (M.play e d r) ((M.plan N).run l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[],Only.nil _,begin h hm⟩
  | append_singleton l p ih =>
    obtain ⟨r,hr,hf⟩ := ih
    have hrs : Only (l++[p]).toFinset r := by
      intro q hq; simpa using Or.inr (a := q = p) (List.mem_toFinset.mp (hr q hq))
    rw [run_append,run_cons,run_nil]
    cases he : ((M.plan N).run l).pc p with
    | done => exact ⟨r,hrs,by rwa [frozen he]⟩
    | ask =>
      refine ⟨r++[p],?_,?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hrs q hq
        · simp [List.mem_singleton.mp hq]
      · simpa only [play,System.run,List.foldl_append,List.foldl_cons,List.foldl_nil] using
          front_step hf p ⟨_,_,he⟩

end Library

end TruthMines.Results.CycleLibrary
