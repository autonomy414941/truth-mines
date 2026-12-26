module

public import TruthMines.Results.SetAgreement.Space.Faces

/-!
# Opening a fixed coordinate into an edge

This operation applies to both an inspection and a blind write.
When the new write has higher priority than the old active writes,
the operation commutes with all old cuts.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p i : P} {s t : S} {T : Finset P} {v : Option (Post A V S)}

namespace Disk

def edge (x : Disk P A V S) (p : P) (s t : S) (v : Option (Post A V S)) :
    Disk P A V S :=
  ⟨x.mem,update x.box p {s,t},update x.act p v⟩

omit [DecidableEq A] in
theorem edge_away (x : Disk P A V S) (h : i ≠ p) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).Same x i := ⟨by simp [edge,h],by simp [edge,h]⟩

omit [DecidableEq A] in
@[simp] theorem edge_box (x : Disk P A V S) (p : P) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).box p = {s,t} := by simp [edge]

omit [DecidableEq A] in
@[simp] theorem edge_act (x : Disk P A V S) (p : P) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).act p = v := by simp [edge]

omit [DecidableEq A] in
theorem edge_cuts (h : s ≠ t) (hp : p ∈ T) (x : Disk P A V S) (v : Option (Post A V S)) :
    (⟨p,s⟩ : Place P S) ∈ (x.edge p s t v).cuts T ∧
      (⟨p,t⟩ : Place P S) ∈ (x.edge p s t v).cuts T := by
  simp [mem_cuts,edge,h,hp]

omit [DecidableEq A] in
theorem edge_out (h : p ∉ T) (x : Disk P A V S) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).cuts T = x.cuts T := by
  ext a
  by_cases e : a.1 = p
  · simp [mem_cuts,e,h]
  simp only [mem_cuts,(edge_away x e s t v).1]

theorem edge_low (hs : x.box p = {s}) (hn : x.act p = none)
    (ht : s ≠ t) (hv : Post.fire t v = none) :
    (x.edge p s t v).cut ⟨p,t⟩ = x := by
  have he : ({s,t} : Finset S).erase t = {s} := by
    ext z
    simp [mem_erase]
    grind
  have hb : update x.box p {s} = x.box := by rw [← hs,update_eq_self]
  have ha : update x.act p none = x.act := by rw [← hn,update_eq_self]
  simp only [cut,edge,hit,Box.cut,update_self,hv,Post.none_apply,Post.none_trim,he,
    update_idem,hb,ha]

theorem edge_cut (a : Place P S) (hne : a.1 ≠ p)
    (hv : Post.trim (x.hit a) v = v) :
    (x.edge p s t v).cut a = (x.cut a).edge p s t v := by
  have h : (x.edge p s t v).hit a = x.hit a := by simp [hit,edge,hne]
  have ht : (fun i => Post.trim (x.hit a) (update x.act p v i)) =
      update (fun i => Post.trim (x.hit a) (x.act i)) p v := by
    funext j
    by_cases hj : j = p
    · simp [hj,hv]
    simp [hj]
  simp only [cut,h]
  simp only [edge,Box.cut,update_of_ne hne,ht,update_comm hne]

theorem edge_bd (hp : p ∈ T) (hs : x.box p = {s}) (hn : x.act p = none)
    (ht : s ≠ t) (hv : Post.fire t v = none)
    (high : ∀ a ∈ x.cuts T, Post.trim (x.hit a) v = v) :
    bd T (x.edge p s t v) =
      pt x + pt ((x.edge p s t v).cut ⟨p,s⟩) +
        bind (bd T x) (fun y => pt (y.edge p s t v)) := by
  have he : T.erase p ∪ {p} = T := by rw [union_singleton,insert_erase hp]
  have hd : Disjoint (T.erase p) {p} := disjoint_singleton_right.mpr (notMem_erase p T)
  have heq : x.cuts (T.erase p) = x.cuts T := by
    ext a
    by_cases ha : a.1 = p
    · simp [mem_cuts,ha,hs]
    simp [mem_cuts,ha]
  rw [← he,bd_union hd,he,add_comm]
  congr 1
  · rw [bd_sum,sum_singleton,edge_box,card_pair ht,ite_eq_left (by decide : 1 < 2),
      sum_insert (by simpa using ht : s ∉ ({t} : Finset S)),sum_singleton,
      edge_low hs hn ht hv,add_comm]
  · unfold bd
    rw [edge_out (notMem_erase p T),heq,sum_bind]
    refine sum_congr rfl fun a ha => ?_
    have hn' : a.1 ≠ p := fun e => by
      have := (mem_cuts.mp ha).2.1
      simp [e,hs] at this
    rw [edge_cut a hn' (high _ ha),pt_bind]

end Disk

namespace Scene

def LiveEdge (W : Scene P A V S) (M : Protocol P A V S D) (x : Disk P A V S)
    (p : P) (s t : S) (v : Option (Post A V S)) : Prop :=
  (v = none ∧ ∃ r, M.next s = .inspect r ∧ t = r x.mem) ∨
    ∃ u, v = some u ∧ u.src = s ∧ u.dst = t ∧ M.next s = .write u.slot u.val t ∧
      W.Allow p u.slot ∧ W.Rank p u ∧
      ∀ j ∈ W.team, ∀ w, x.act j = some w → w.slot = u.slot → w.rank < u.rank

omit [DecidableEq P] [DecidableEq A] in
theorem LiveEdge.lower (hv : W.LiveEdge M x p s t v) (ht : s ≠ t) : Post.fire t v = none := by
  rcases hv with ⟨rfl,_⟩ | ⟨u,rfl,hu,_⟩
  · rfl
  simp [Post.fire,hu,Ne.symm ht]

omit [DecidableEq P] in
theorem LiveEdge.higher (hv : W.LiveEdge M x p s t v) {a : Disk.Place P S}
    (ha : a ∈ x.cuts W.team) : Post.trim (x.hit a) v = v := by
  rcases hv with ⟨rfl,_⟩ | ⟨u,rfl,_,_,_,_,_,hu⟩
  · simp
  refine Post.trim_some.mpr ⟨rfl,fun w hw he => ?_⟩
  have hd := hu _ (Disk.mem_cuts.mp ha).1 _ (Post.fire_some.mp hw).1 he.1.symm
  exact (not_lt.mpr hd.le) he.2

theorem Fit.edge (g : W.Good M) (h : W.Fit M x) (hp : p ∈ W.team) (hs : x.box p = {s})
    (ht : s ≠ t) (hv : W.LiveEdge M x p s t v) : W.Fit M (x.edge p s t v) := by
  refine ⟨fun j hj => (x.edge_away (show j ≠ p from fun e => hj (e.symm ▸ hp)) s t v).trans
    (h.outside _ hj),?_,?_,?_,?_⟩
  · intro j hj
    by_cases he : j = p
    · subst j; simp
    rw [(x.edge_away he s t v).1]
    exact h.full _ hj
  · intro j hj w hw
    by_cases he : j = p
    · subst j
      rw [Disk.edge_act] at hw
      rcases hv with ⟨hf,_⟩ | ⟨u,hu,ha,hb,hc,hd,hr,_⟩
      · rw [hf] at hw; contradiction
      rw [hw] at hu
      cases hu
      subst s t
      exact ⟨hc,ht,Disk.edge_box ..,hd,hr⟩
    rw [(x.edge_away he s t v).2] at hw
    unfold Valid
    rw [(x.edge_away he s t v).1]
    exact h.valid j hj w hw
  · intro j hj k hk he w u hw hu eq
    by_cases ej : j = p
    · subst j
      rw [Disk.edge_act] at hw
      rw [(x.edge_away (Ne.symm he) s t v).2] at hu
      rcases hv with ⟨hf,_⟩ | ⟨z,hz,_,_,_,_,_,hr⟩
      · rw [hf] at hw; contradiction
      rw [hw] at hz
      cases hz
      exact (hr k hk u hu eq.symm).ne'
    rw [(x.edge_away ej s t v).2] at hw
    by_cases ek : k = p
    · subst k
      rw [Disk.edge_act] at hu
      rcases hv with ⟨hf,_⟩ | ⟨z,hz,_,_,_,_,_,hr⟩
      · rw [hf] at hu; contradiction
      rw [hu] at hz
      cases hz
      exact (hr j hj w hw eq).ne
    rw [(x.edge_away ek s t v).2] at hu
    exact h.distinct _ hj _ hk he _ _ hw hu eq
  intro f hf
  have ho : W.ok x.mem (update f p s) := by
    apply h.joint
    intro j hj
    by_cases e : j = p
    · subst j; rw [update_self]; exact (h.fixed hp hs _).mpr rfl
    rw [update_of_ne e]
    exact ((x.edge_away e s t v).select _).mp (hf j hj)
  have hh := hf p hp
  have original (he : f p = s) : W.ok x.mem f := by rwa [← he,update_eq_self] at ho
  change W.ok x.mem f
  rcases hv with ⟨rfl,r,hr,rfl⟩ | ⟨u,rfl,hu,_⟩
  · simp [Disk.select] at hh
    rcases hh with hh | hh
    · exact original hh
    have H := g.read _ _ ho p hp r (by rw [update_self,hr])
    rwa [update_idem,← hh,update_eq_self] at H
  exact original (by simpa [Disk.select,hu] using hh)

theorem Level.edge {b : ℕ} (g : W.Good M) (h : W.Level M b x) (hp : p ∈ W.team) (hs : x.box p = {s})
    (ht : s ≠ t) (hv : W.LiveEdge M x p s t v) : W.Level M (b+1) (x.edge p s t v) := by
  have he := Disk.dim_cut (Disk.edge_cuts ht hp x v).2
  rw [Disk.edge_low hs (h.1.inactive hp hs) ht (hv.lower ht)] at he
  exact ⟨h.1.edge g hp hs ht hv,he ▸ Nat.succ_le_succ h.2⟩

end Scene

end TruthMines.Results.SetAgreement.Space
