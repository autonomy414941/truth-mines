module

public import TruthMines.Results.SetAgreement.Space.Edge

/-!
# Recording which workers have been used in a cover

A mark records the address and the source of a write. At the lower
face we erase the mark. At the upper face the process is now fixed,
and keeps its mark even if another post hides the write. Forgetting
the marks commutes with the boundary.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

structure Marked (P A V S : Type) where
  disk : Disk P A V S
  tag : P → Option (A × S)

namespace Marked

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a b : Disk.Place P S} {T : Finset P} {u : Post A V S}

def blank (y : Disk P A V S) : Marked P A V S := ⟨y,fun _ => none⟩

def cut (x : Marked P A V S) (a : Disk.Place P S) : Marked P A V S :=
  ⟨x.disk.cut a,update x.tag a.1 ((x.tag a.1).filter (fun t => decide (a.2 = t.2)))⟩

def bd (T : Finset P) (x : Marked P A V S) : Ch (Marked P A V S) :=
  ∑ a ∈ x.disk.cuts T, pt (x.cut a)

def enter (x : Marked P A V S) (p : P) (v : Post A V S) : Marked P A V S :=
  ⟨x.disk.edge p v.src v.dst (some v),update x.tag p (some (v.slot,v.src))⟩

def forget (x : Marked P A V S) := pt x.disk

@[simp] theorem cut_disk (x : Marked P A V S) (a : Disk.Place P S) :
    (x.cut a).disk = x.disk.cut a := rfl

theorem tag_away (x : Marked P A V S) (h : i ≠ a.1) :
    (x.cut a).tag i = x.tag i := by simp [cut,h]

theorem tag_cut {q : A × S} :
    (x.cut a).tag i = some q ↔ x.tag i = some q ∧ (i = a.1 → a.2 = q.2) := by
  by_cases h : i = a.1
  · subst i
    cases he : x.tag a.1 <;> simp [cut,he,Option.filter]; grind
  simp [tag_away x h,h]

theorem unmarked (h : x.tag i = none) (a : Disk.Place P S) : (x.cut a).tag i = none := by
  by_cases e : i = a.1
  · subst i; simp [cut,h]
  rw [tag_away _ e,h]

theorem cut_blank (y : Disk P A V S) (a : Disk.Place P S) :
    (blank y).cut a = blank (y.cut a) := by
  simp [cut,blank,update_eq_self]

theorem swap (h : (x.disk.cut a).cut b = (x.disk.cut b).cut a) :
    (x.cut a).cut b = (x.cut b).cut a := by
  simp only [cut,h]
  congr 1
  by_cases he : a.1 = b.1
  · rw [he,update_self,update_self,update_idem,update_idem]
    congr 1
    cases hq : x.tag b.1 with
    | none => rfl
    | some q =>
      by_cases ha : a.2 = q.2 <;> by_cases hb : b.2 = q.2 <;>
        simp [Option.filter,ha,hb]
  simp only [update_of_ne he,update_of_ne (Ne.symm he),update_comm he]

theorem bd_on {Q : Marked P A V S → Prop} (h : ∀ a ∈ x.disk.cuts T, Q (x.cut a)) :
    On Q (bd T x) := .sum fun a ha => .atom (h a ha)

theorem bd_forget (T : Finset P) (x : Marked P A V S) :
    bind (bd T x) forget = Disk.bd T x.disk := by
  simp only [bd,Disk.bd,sum_bind,pt_bind,forget,cut_disk]

theorem bd_blank (T : Finset P) (y : Disk P A V S) :
    bd T (blank y) = bind (Disk.bd T y) (fun d => pt (blank d)) := by
  unfold bd Disk.bd
  rw [sum_bind]
  simp only [cut_blank,pt_bind]
  rfl

theorem bd_bd (h : W.Fit M x.disk) : bind (bd W.team x) (bd W.team) = 0 := by
  have H (a : Disk.Place P S) (ha : a ∈ x.disk.cuts W.team)
      (b : Disk.Place P S) (hb : b ∈ (x.disk.cut a).cuts W.team) :
      (x.cut a).cut b = (x.cut b).cut a := by
    obtain ⟨hi,_,hm⟩ := Disk.mem_cuts.mp ha
    obtain ⟨hj,hc,_⟩ := Disk.mem_cuts.mp hb
    apply swap
    apply Disk.swap_cut h.distinct hi hj
    intro e
    rw [← e,Disk.cut_box,card_erase_of_mem hm] at hc
    cases hp : x.disk.act a.1 with
    | none => rfl
    | some u => rw [h.card hi hp] at hc; omega
  unfold bd
  rw [sum_bind]
  simp only [pt_bind,cut_disk]
  rw [sum_sigma' (σ := fun _ => Disk.Place P S)]
  refine sum_involution (fun y _ => ⟨y.2,y.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    dsimp at *
    rw [H a ha b hb, cancel]
  · rintro ⟨a,b⟩ h _ e
    exact Disk.swap_ne (mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨a,b⟩ h
    exact mem_sigma.mpr (Disk.swap_mem (mem_sigma.mp h).1 (mem_sigma.mp h).2)

theorem enter_low (hs : x.disk.box p = {u.src}) (ha : x.disk.act p = none)
    (ht : x.tag p = none) (hn : u.src ≠ u.dst) :
    (x.enter p u).cut ⟨p,u.dst⟩ = x := by
  have hf : Post.fire u.dst (some u) = none := by simp [Post.fire,Ne.symm hn]
  have he : update x.tag p none = x.tag := by rw [← ht,update_eq_self]
  simp only [enter,cut,Disk.edge_low hs ha hn hf,update_self,update_idem]
  simp [Option.filter,Ne.symm hn,he]

theorem enter_cut (hn : a.1 ≠ p) (hv : Post.trim (x.disk.hit a) (some u) = some u) :
    (x.enter p u).cut a = (x.cut a).enter p u := by
  simp only [enter,cut,Disk.edge_cut a hn hv,update_of_ne hn,update_comm hn]

theorem bd_sum (T : Finset P) (x : Marked P A V S) :
    bd T x = ∑ i ∈ T, if 1 < (x.disk.box i).card then
      ∑ s ∈ x.disk.box i, pt (x.cut ⟨i,s⟩) else 0 := by
  unfold bd Disk.cuts
  rw [sum_sigma]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem enter_bd (hp : p ∈ T) (hs : x.disk.box p = {u.src})
    (ha : x.disk.act p = none) (ht : x.tag p = none) (hn : u.src ≠ u.dst)
    (high : ∀ a ∈ x.disk.cuts T, Post.trim (x.disk.hit a) (some u) = some u) :
    bd T (x.enter p u) =
      pt x + pt ((x.enter p u).cut ⟨p,u.src⟩) +
        bind (bd T x) (fun y => pt (y.enter p u)) := by
  rw [bd_sum,bd_sum,sum_bind,← sum_erase_add _ _ hp,← sum_erase_add T
    (fun i => bind (if 1 < (x.disk.box i).card then ∑ s ∈ x.disk.box i, pt (x.cut ⟨i,s⟩)
      else 0) (fun y => pt (y.enter p u))) hp]
  have he : (x.enter p u).disk.box p = {u.src,u.dst} := Disk.edge_box ..
  rw [he,card_pair hn,ite_eq_left (by decide : 1 < 2),sum_insert
    (by simpa using hn : u.src ∉ ({u.dst} : Finset S)),sum_singleton,
    enter_low hs ha ht hn,hs,card_singleton,ite_eq_right (lt_irrefl _),
    zero_bind,add_zero,add_comm,add_comm _ (pt x)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ej,hj⟩ := mem_erase.mp hj
  have eq : (x.enter p u).disk.box j = x.disk.box j := (x.disk.edge_away ej _ _ _).1
  rw [eq]
  split
  · rename_i hc
    rw [sum_bind]
    refine sum_congr rfl fun s hm => ?_
    have hh := high ⟨j,s⟩ (Disk.mem_cuts.mpr ⟨hj,hc,hm⟩)
    rw [enter_cut (a := ⟨j,s⟩) ej hh,pt_bind]
  exact rfl

end Marked

end TruthMines.Results.SetAgreement.Space
