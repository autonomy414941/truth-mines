module

public import TruthMines.Results.CycleLibrary.Serial

/-!
# The trial responses in every permitted serialization
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {S T : Set ℕ} {a : Name} {b : ℕ} {e : Test b} {p q : Reader} {d : Hue}
  {m : Set Name} {c s : Set Reader} {l : Pt} {out : Reader → Report} {z : Cell}
namespace Test

theorem absent (h : e.line p = none) (d : Hue) (a : Name) (s : Set Reader) :
    e.tries d a (insert p s) = e.tries d a s := by
  have he (r : Pt) (j : Hue) : e.role.symm (copy r j) ≠ p := by
    rintro rfl; simp [line] at h
  ext ⟨⟨r,j⟩,d',k⟩
  simp [tries,he]

theorem present (h : e.line p = some l) (d : Hue) (a : Name) (s : Set Reader) :
    e.tries d a (insert p s) =
      insert ((l,slot (e.role p) l),d,a.key l) (e.tries d a s) := by
  have h' (r : Pt) (j : Hue) :
      e.role.symm (copy r j) = p ↔ r = l ∧ j = slot (e.role p) l := by
    rw [Equiv.symm_apply_eq]
    constructor
    · exact fun he => copy_eq (he.trans (slot_eq h))
    · rintro ⟨rfl,rfl⟩; exact (slot_eq h).symm
  ext ⟨⟨r,j⟩,d',k⟩
  simp [tries,h']
  grind

theorem preview (hp : p ∉ c) (T : Set ℕ) (d : Hue) (a : Name) (m : Set Name) (s : Set Reader) :
    transition T (secondJob (e.role p) (e.vertex p)) (e.model d a m c s) =
      (e.model d a m (insert p c) s,0,offer a (e.role p)) := by
  have no := mt (e.used c p).mp hp
  simp only [secondJob,transition,model,act,ite_eq_right no]
  simp [entries]

theorem third (hb : b ∈ T) (hp : p ∈ c) (hs : p ∉ s) (d : Hue) (a : Name) (m : Set Name) :
    let v : Output := (0,offer a (e.role p))
    let res := transition T (lastJob (e.role p) d v) (e.model d a m c s)
    res.1 = e.model d a m c (insert p s) ∧ display (e.role p) v res.2 = e.fineAt p d a.x := by
  cases h : e.line p with
  | none =>
    have he : patch (e.role p) = none := h
    simp [lastJob,he,model,absent h,display,fineAt,h,face,turn,transition,State.step,
      offer,block]
  | some l =>
    let j := slot (e.role p) l
    have he : patch (e.role p) = some l := h
    have hj : e.role p = copy l j := slot_eq he
    have no : ¬Spent (e.tries d a s) l j := by
      rintro ⟨_,_,ht⟩
      have hh : e.role.symm (copy l j) ∈ s := ht.1
      rw [←hj,Equiv.symm_apply_apply] at hh
      exact hs hh
    have ok := e.compatible hb c
    have res : Reserved (e.entries c) (copy l j) := by rw [←hj,e.used]; exact hp
    have eq : tag (e.entries c) l j = e.vertex p :=
      ok.same _ j j _ _ (tag_mem res) ⟨p,hp,by dsimp only; rw [hj]⟩
    have yes : Allows (e.tries d a s) l d (a.key l) := fun _ _ _ ht => ht.2
    have ans : answer T a (e.entries c) (e.tries d a s) l j d (a.key l) =
        (false,e.fineAt p d a.x) := by
      unfold answer fineAt
      rw [ite_eq_left ⟨ok,res,rfl,yes⟩,eq,h]
    unfold j at no ans
    simp only [lastJob,display,offer,he,Option.elim_some,transition,model,act,ite_eq_right no,
      ans,present h]
    simp

end Test

theorem Serial.model (h : Serial T e d out a m c s z) (hb : b ∈ T) :
    z = e.model d a m c s ∧
    (∀ p ∈ c, (out p).1 = (0,offer a (e.role p))) ∧
    ∀ p ∈ s, display (e.role p) (out p).1 (out p).2 = e.fineAt p d a.x := by
  induction h with
  | first =>
    have empty : e.tries d a ∅ = ∅ := by ext; simp [Test.tries]
    simp [Test.model,empty,Test.entries,firstJob,transition,act]
  | mark q _ hq ih =>
    rw [ih.1]
    exact ⟨by simp [firstJob,Test.model,transition,act,hq],ih.2⟩
  | reserve p _ hp hr ih =>
    rw [ih.1,Test.preview hp] at hr ⊢
    refine ⟨rfl,?_,ih.2.2⟩
    rintro q (rfl | hq)
    · exact hr.symm
    · exact ih.2.1 q hq
  | @trial m c s z p _ hp hs hr ih =>
    rw [ih.1,ih.2.1 p hp] at hr ⊢
    have hh := Test.third (e := e) hb hp hs d a m
    refine ⟨hh.1,ih.2.1,?_⟩
    rintro q (rfl | hq)
    · rw [ih.2.1 q hp,←hr]; exact hh.2
    · exact ih.2.2 q hq

theorem Complete.correct (h : Complete T e d out a) (hb : b ∈ T) (p : Reader) :
    evidence (e.role p) (out p) = (e.coarseAt p a.x,e.fineAt p d a.x) := by
  obtain ⟨_,hs⟩ := h
  obtain ⟨_,h₁,h₂⟩ := hs.model hb
  exact Prod.ext (congrArg (fun o : Output => o.2.2) (h₁ p trivial)) (h₂ p trivial)

end TruthMines.Results.CycleLibrary
