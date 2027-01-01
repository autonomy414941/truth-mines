module

public import TruthMines.Results.SetAgreement.Space.Shield

/-!
# Activating the write of a fixed ordinary worker

Opening a coordinate preserves the protection of the unmarked writers.
The upper face makes the new mark permanent. If the mark is unnecessary
for coverage, even the whole new edge preserves the required witnesses.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a : Disk.Place P S} {L : Finset P} {u : Post A V S} {b : ℕ}

structure Opens (W : Scene P A V S) (M : Protocol P A V S D)
    (x : Marked P A V S) (p : P) (u : Post A V S) : Prop where
  mem : p ∈ W.team
  ordinary : p ∉ W.probe
  start : x.disk.box p = {u.src}
  untagged : x.tag p = none
  post : M.next u.src = .write u.slot u.val u.dst
  slot : u.slot ∈ W.slots
  rank : W.floor < u.rank ∧ u.rank < W.cap u.slot
  high : ∀ i ∈ W.team, ∀ v, x.disk.act i = some v → v.slot = u.slot → v.rank < u.rank

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem Opens.live (o : Opens W M x p u) :
    W.LiveEdge M x.disk p u.src u.dst (some u) :=
  .inr ⟨u,rfl,rfl,rfl,o.post,.inl o.slot,⟨fun h => (o.ordinary h).elim,fun _ => o.rank⟩,
    o.high⟩

theorem Opens.cut (o : Opens W M x p u) (ha : a ∈ x.disk.cuts W.team) :
    Opens W M (x.cut a) p u :=
  ⟨o.mem,o.ordinary,Disk.fixed_away ha o.start,unmarked o.untagged _,o.post,o.slot,o.rank,
    fun _ hi _ hv => o.high _ hi _ (Disk.act_cut.mp hv).2.1⟩

theorem Opens.level (o : Opens W M x p u) (g : W.Good M) (h : W.Level M b x.disk) :
    W.Level M (b+1) (x.enter p u).disk :=
  h.edge g o.mem o.start (g.fresh _ _ _ _ o.post) o.live

theorem Opens.safe (o : Opens W M x p u) (g : W.Good M) (h : Safe W M x) :
    Safe W M (x.enter p u) := by
  have he : (x.enter p u).disk.act p = some u := Disk.edge_act ..
  have hg (j) (hj : j ≠ p) : (x.enter p u).disk.Same x.disk j := x.disk.edge_away hj _ _ _
  have ht (j) (hj : j ≠ p) : (x.enter p u).tag j = x.tag j := by simp [enter,hj]
  have hf : W.Fit M (x.enter p u).disk :=
    h.fit.edge g o.mem o.start (g.fresh _ _ _ _ o.post) o.live
  refine ⟨hf,?_,?_,?_⟩
  · intro j hj v hv
    by_cases hn : j = p
    · subst j; rw [he] at hv; cases hv; exact o.slot
    exact h.inside _ hj _ ((hg _ hn).2.symm.trans hv)
  · intro j q hj
    by_cases hn : j = p
    · subst j
      simp only [enter,update_self,Option.some.injEq] at hj
      subst q
      refine ⟨o.mem,o.ordinary,(hf.card o.mem he).le,?_⟩
      intro v hv
      rw [he] at hv
      cases hv
      exact ⟨rfl,rfl⟩
    rw [ht _ hn] at hj
    obtain ⟨ha,hb,hc,hd⟩ := h.marked _ _ hj
    exact ⟨ha,hb,by rw [(hg _ hn).1]; exact hc,fun v hv => hd v ((hg _ hn).2.symm.trans hv)⟩
  intro j hj hjt v hv k s hk
  have hn : j ≠ p := fun e => by simp [enter,e] at hjt
  rw [ht _ hn] at hjt
  have hv' := (hg _ hn).2.symm.trans hv
  by_cases hk' : k = p
  · subst k
    simp only [enter,update_self,Option.some.injEq,Prod.mk.injEq] at hk
    exact ⟨u,he,hk.1.symm,o.high _ hj _ hv' hk.1.symm⟩
  rw [ht _ hk'] at hk
  obtain ⟨w,hw,hl⟩ := h.shield j hj hjt v hv' k s hk
  exact ⟨w,(hg _ hk').2.trans hw,hl⟩

omit [DecidableEq A] in
theorem Opens.locks (o : Opens W M x p u) {c : A} (h : x.Locked c) :
    (x.enter p u).Locked c := by
  obtain ⟨j,s,hj,hc⟩ := h
  have hn : j ≠ p := fun e => by rw [e,o.untagged] at hj; contradiction
  exact ⟨j,s,by simp [enter,hn,hj],by simp [enter,Disk.edge,hn,hc]⟩

omit [DecidableEq A] in
theorem Opens.labels (_o : Opens W M x p u) (h : Progress W M L x) :
    ∀ j, j ∉ insert p L → (x.enter p u).tag j = none := by
  intro j hj
  obtain ⟨hn,hl⟩ := not_or.mp (mt mem_insert.mpr hj)
  simp [enter,hn,h.labels _ hl]

omit [DecidableEq A] in
theorem Opens.witness (o : Opens W M x p u) {c : A} (h : Witness W M (insert p L) x c) :
    Witness W M (insert p L) (x.enter p u) c := by
  rcases h with h | ⟨j,hj,hp,hl,s,hs,hq⟩
  · exact .inl (o.locks h)
  have hn : j ≠ p := fun e => hl (mem_insert.mpr (.inl e))
  exact .inr ⟨j,hj,hp,hl,s,by simp [enter,Disk.edge,hn,hs],hq⟩

theorem Opens.progress (o : Opens W M x p u) (g : W.Good M)
    (h : Progress W M (insert p L) x) :
    Progress W M (insert p L) (x.enter p u) := by
  have ht := o.labels h
  rw [insert_idem] at ht
  exact ⟨o.safe g h.toSafe,ht,fun _ hc => o.witness (h.cover _ hc)⟩

def commit (x : Marked P A V S) (p : P) (u : Post A V S) :=
  (x.enter p u).cut ⟨p,u.src⟩

theorem Opens.commit (o : Opens W M x p u) (g : W.Good M) (h : Progress W M L x) :
    Progress W M (insert p L) (x.commit p u) := by
  have hn := g.fresh _ _ _ _ o.post
  have hc : (⟨p,u.src⟩ : Disk.Place P S) ∈ (x.enter p u).disk.cuts W.team :=
    (Disk.edge_cuts hn o.mem _ _).1
  refine ⟨(o.safe g h.toSafe).cut g hc,fun j hj => unmarked (o.labels h _ hj) _,?_⟩
  intro c he
  by_cases ec : c = u.slot
  · subst c
    left
    refine ⟨p,u.src,?_,?_⟩
    · exact tag_cut.mpr ⟨by simp [enter],fun _ => rfl⟩
    change (((x.enter p u).disk.cut ⟨p,u.src⟩).box p).card = 1
    rw [Disk.cut_box (a := ⟨p,u.src⟩)]
    simp only [enter,Disk.edge_box]
    rw [card_erase_of_mem (mem_insert_self ..),card_pair hn]
  have H : Witness W M (insert p L) x c := by
    rcases h.cover _ he with h | ⟨j,hj,hp,hl,s,hs,v,t,hq⟩
    · exact .inl h
    have hjp : j ≠ p := by
      rintro rfl
      rw [o.start] at hs
      cases singleton_inj.mp hs
      rw [o.post] at hq
      exact ec (Instruction.write.inj hq).1.symm
    exact .inr ⟨j,hj,hp,by simp [hjp,hl],s,hs,v,t,hq⟩
  exact (o.witness H).cut hc

omit [DecidableEq A] in
theorem Opens.dead (o : Opens W M x p u) (h : W.Dead M x.disk) :
    W.Dead M (x.enter p u).disk := by
  obtain ⟨j,hj,s,hs,ht⟩ := h
  have hn : j ≠ p := by
    rintro rfl
    rw [o.start] at hs
    cases singleton_inj.mp hs
    rcases ht with ⟨d,hd⟩ | ⟨a,⟨v,t,hv⟩,ha⟩
    · rw [o.post] at hd; contradiction
    rw [o.post] at hv
    exact ha (.inl ((Instruction.write.inj hv).1 ▸ o.slot))
  exact ⟨j,hj,s,(x.disk.edge_away hn _ _ _).1.trans hs,ht⟩

theorem Opens.boundary (o : Opens W M x p u) (g : W.Good M) (h : W.Fit M x.disk) :
    bd W.team (x.enter p u) =
      pt x + pt (x.commit p u) + bind (bd W.team x) (fun y => pt (y.enter p u)) :=
  enter_bd o.mem o.start (h.inactive o.mem o.start) o.untagged (g.fresh _ _ _ _ o.post)
    (fun _ ha => o.live.higher ha)

end TruthMines.Results.SetAgreement.Space.Marked
