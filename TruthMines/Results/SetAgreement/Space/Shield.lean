module

public import TruthMines.Results.SetAgreement.Space.Marks
public import TruthMines.Results.SetAgreement.Space.Exterior

/-!
# Invariant of marked posts

If an unmarked active writer is still present, any mark for that
address belongs to a higher priority active writer. In particular a
fixed mark at an address rules out all unmarked active writes there.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a : Disk.Place P S} {L : Finset P} {u : Post A V S} {b : ℕ}

structure Safe (W : Scene P A V S) (M : Protocol P A V S D) (x : Marked P A V S) : Prop where
  fit : W.Fit M x.disk
  inside : W.Inside x.disk
  marked : ∀ i q, x.tag i = some q → i ∈ W.team ∧ i ∉ W.probe ∧
    (x.disk.box i).card ≤ 2 ∧ ∀ u, x.disk.act i = some u → u.slot = q.1 ∧ u.src = q.2
  shield : ∀ i ∈ W.team, x.tag i = none → ∀ u, x.disk.act i = some u →
    ∀ j s, x.tag j = some (u.slot,s) →
      ∃ v, x.disk.act j = some v ∧ u.Below v

def Locked (x : Marked P A V S) (c : A) :=
  ∃ i s, x.tag i = some (c,s) ∧ (x.disk.box i).card = 1

def Witness (W : Scene P A V S) (M : Protocol P A V S D) (L : Finset P)
    (x : Marked P A V S) (c : A) :=
  x.Locked c ∨ ∃ i ∈ W.team, i ∉ W.probe ∧ i ∉ L ∧ RegisterDisk.Ready x.disk M i c

structure Progress (W : Scene P A V S) (M : Protocol P A V S D) (L : Finset P)
    (x : Marked P A V S) : Prop extends Safe W M x where
  labels : ∀ i, i ∉ L → x.tag i = none
  cover : ∀ c ∈ W.slots, Witness W M L x c

def At (W : Scene P A V S) (M : Protocol P A V S D) (L : Finset P)
    (b : ℕ) (x : Marked P A V S) := Progress W M L x ∧ x.disk.dim W.team ≤ b

omit [DecidableEq P] [DecidableEq A] in
theorem start {d : Disk P A V S} (h : W.Within M b (fun x => W.Match M x ∧ W.Inside x) d) :
    At W M ∅ b (blank d) := by
  refine ⟨⟨⟨h.1.1,h.2.2,by simp [blank],by simp [blank]⟩,fun _ _ => rfl,?_⟩,h.1.2⟩
  intro c hc
  obtain ⟨j,hj,hp,hr⟩ := h.2.1 c hc
  exact .inr ⟨j,hj,hp,notMem_empty _,hr⟩

theorem Safe.cut (h : Safe W M x) (g : W.Good M) (ha : a ∈ x.disk.cuts W.team) :
    Safe W M (x.cut a) := by
  refine ⟨h.fit.cut g ha,h.inside.cut _,?_,?_⟩
  · intro j q hj
    obtain ⟨ht,hp,hn,hu⟩ := h.marked _ _ (tag_cut.mp hj).1
    refine ⟨ht,hp,?_,fun u he => hu u (Disk.act_cut.mp he).2.1⟩
    rw [cut_disk]
    by_cases e : j = a.1
    · rw [e,Disk.cut_box]
      exact le_trans (card_le_card (erase_subset ..)) (e ▸ hn)
    rw [Disk.cut_away e]
    exact hn
  intro j hj ht u hu k s hk
  obtain ⟨hne,hau,hstay⟩ := Disk.act_cut.mp hu
  rw [tag_away _ hne] at ht
  obtain ⟨hk',hw⟩ := tag_cut.mp hk
  obtain ⟨v,hv,hl⟩ := h.shield j hj ht u hau k s hk'
  refine ⟨v,Disk.act_cut.mpr ⟨?_,hv,fun w he hlt => hstay w he (hl.trans hlt)⟩,hl⟩
  intro e
  have hs : v.src = s := ((h.marked _ _ hk').2.2.2 _ hv).2
  exact hstay v (Post.fire_some.mpr ⟨e ▸ hv,(hw e).trans hs.symm⟩) hl

theorem Locked.cut {c : A} (h : x.Locked c) (ha : a ∈ x.disk.cuts L) :
    (x.cut a).Locked c := by
  obtain ⟨j,s,hj,hc⟩ := h
  have hn : j ≠ a.1 := fun e => by
    have := (Disk.mem_cuts.mp ha).2.1
    rw [← e,hc] at this
    exact (lt_irrefl _ this)
  exact ⟨j,s,(tag_away _ hn).trans hj,by rw [cut_disk,Disk.cut_away hn,hc]⟩

theorem Witness.cut {c : A} (h : Witness W M L x c) (ha : a ∈ x.disk.cuts W.team) :
    Witness W M L (x.cut a) c := by
  rcases h with h | ⟨j,hj,hp,hl,hr⟩
  · exact .inl (h.cut ha)
  exact .inr ⟨j,hj,hp,hl,hr.cut ha⟩

theorem Progress.cut (h : Progress W M L x) (g : W.Good M) (ha : a ∈ x.disk.cuts W.team) :
    Progress W M L (x.cut a) :=
  ⟨h.toSafe.cut g ha,fun _ e => unmarked (h.labels _ e) _,fun _ e => (h.cover _ e).cut ha⟩

theorem At.cut (h : At W M L (b+1) x) (g : W.Good M) (ha : a ∈ x.disk.cuts W.team) :
    At W M L b (x.cut a) :=
  ⟨h.1.cut g ha,by rw [cut_disk]; have := Disk.dim_cut ha; have := h.2; omega⟩

theorem At.down (h : At W M L b x) (g : W.Good M) (ha : a ∈ x.disk.cuts W.team) :
    At W M L b (x.cut a) := At.cut ⟨h.1,Nat.le_succ_of_le h.2⟩ g ha

omit [DecidableEq P] [DecidableEq A] in
theorem Progress.locked (h : Progress W M W.team x) (c : A) (hc : c ∈ W.slots) :
    x.Locked c := (h.cover _ hc).resolve_right fun ⟨_,hj,_,he,_⟩ => he hj

omit [DecidableEq P] [DecidableEq A] in
theorem Progress.vertical (h : Progress W M W.team x)
    (hi : i ∈ W.team) (ht : x.tag i = none) : x.disk.act i = none := by
  cases hu : x.disk.act i with
  | none => rfl
  | some u =>
    obtain ⟨j,s,hj,hc⟩ := h.locked _ (h.inside i hi u hu)
    obtain ⟨v,hv,_⟩ := h.shield i hi ht u hu j s hj
    have hd := h.fit.card (h.marked _ _ hj).1 hv
    omega

end TruthMines.Results.SetAgreement.Space.Marked
