module

public import TruthMines.Results.SetAgreement.Space.Activate
public import TruthMines.Results.SetAgreement.Space.Priority

/-!
# Processing one worker

The only cells which need changing have the new worker fixed at a
write needed for coverage. Group these terms by the worker's source
state. On one group a single priority can be chosen above the finitely
many existing posts. The boundary of its prism leaves the committed
terms and prisms on faces which already have other witnesses.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a : Disk.Place P S} {L : Finset P} {b : ℕ}

def Target (W : Scene P A V S) (M : Protocol P A V S D) (L : Finset P)
    (x : Marked P A V S) := W.Dead M x.disk ∨ Progress W M L x

def Degree (W : Scene P A V S) (M : Protocol P A V S D) (b : ℕ) (x : Marked P A V S) :=
  W.Level M b x.disk

theorem Target.cut (g : W.Good M) (h : Target W M L x) (ha : a ∈ x.disk.cuts W.team) :
    Target W M L (x.cut a) := h.imp (fun hd => hd.cut ha) (fun hp => hp.cut g ha)

omit [DecidableEq A] in
theorem needed (h : Progress W M L x) (hn : ¬ Target W M (insert p L) x) :
    p ∈ W.team ∧ p ∉ W.probe ∧ ∃ c ∈ W.slots, RegisterDisk.Ready x.disk M p c := by
  by_contra he
  apply hn
  right
  refine ⟨h.toSafe,fun j hj => h.labels _ fun h => hj (mem_insert_of_mem h),?_⟩
  intro c hc
  rcases h.cover _ hc with h | ⟨j,hj,hp,hl,hr⟩
  · exact .inl h
  have hne : j ≠ p := fun e => he (e ▸ (show j ∈ W.team ∧ j ∉ W.probe ∧
    ∃ c ∈ W.slots, RegisterDisk.Ready x.disk M j c from ⟨hj,hp,c,hc,hr⟩))
  exact .inr ⟨j,hj,hp,by simp [hne,hl],hr⟩

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
private theorem fresh_rank (W : Scene P A V S) (c : A) (s : Finset (Marked P A V S))
    (h : W.floor < W.cap c) :
    ∃ r, W.floor < r ∧ r < W.cap c ∧
      ∀ x ∈ s, ∀ i ∈ W.team, ∀ v, x.disk.act i = some v →
        v.rank < W.cap c → v.rank < r := by
  classical
  let val (a : Marked P A V S × P) := ((a.1.disk.act a.2).map Post.rank).getD W.floor
  let bound a := if val a < W.cap c then val a else W.floor
  have H (a) : bound a < W.cap c := by unfold bound; split <;> assumption
  obtain ⟨t,ht,hu⟩ := Scene.between_all (s ×ˢ W.team) (-(W.cap c))
    (fun a => -(bound a)) (fun a _ => neg_lt_neg (H a))
  have he : -t < W.cap c := neg_lt.mp ht
  obtain ⟨r,hl,hr⟩ := exists_between (max_lt h he)
  refine ⟨r,(max_lt_iff.mp hl).1,hr,?_⟩
  intro x hx j hj v hv he
  have hc := hu (x,j) (mem_product.mpr ⟨hx,hj⟩)
  have hn : v.rank < -t := by
    have := neg_lt_neg hc
    simpa [bound,val,hv,he] using this
  exact lt_trans hn (max_lt_iff.mp hl).2

theorem step_piece (g : W.Good M) (hp : p ∉ L) (hp' : p ∈ W.team) (ho : p ∉ W.probe)
    {c : A} (hc : c ∈ W.slots) {s t : S} {v : V} (hs : M.next s = .write c v t) :
    Move (bd W.team)
      (fun x => At W M L b x ∧ ¬ Target W M (insert p L) x ∧ x.disk.box p = {s})
      (Degree W M (b+1)) (Target W M (insert p L)) := by
  intro z hz hd
  obtain ⟨l,hl⟩ := hz.finite
  obtain ⟨r,hr,hc',high⟩ := fresh_rank W c l (g.pos c)
  let u : Post A V S := ⟨s,t,c,v,r⟩
  let H (x : Marked P A V S) := pt (x.enter p u)
  let G (x : Marked P A V S) := pt (x.commit p u)
  have ha : On (fun x => At W M L b x ∧ Opens W M x p u) z := by
    apply hl.mono
    rintro x ⟨⟨hx,_,he⟩,hm⟩
    refine ⟨hx,hp',ho,he,hx.1.labels p hp,hs,hc,⟨hr,hc'⟩,?_⟩
    intro j hj w hw he
    apply high x hm j hj w hw
    have hq := (hx.1.fit.valid _ hj _ hw).2.2.2.2
    by_cases hjp : j ∈ W.probe
    · rw [hq.1 hjp]; exact g.pos _
    rw [show c = w.slot from he.symm]
    exact (hq.2 hjp).2
  have hh : On (Degree W M (b+1)) (bind z H) :=
    ha.subst fun _ h => .atom (h.2.level g ⟨h.1.1.fit,h.1.2⟩)
  have hb : On (Opens W M · p u) (bind z (bd W.team)) :=
    ha.subst fun _ h => bd_on fun _ hc => h.2.cut hc
  have hh' : On (Target W M (insert p L)) (bind (bind z (bd W.team)) H) :=
    (hd.both hb).subst fun _ h =>
      .atom (h.1.imp (fun ht => h.2.dead ht) (fun he => h.2.progress g he))
  have hg : On (Target W M (insert p L)) (bind z G) :=
    ha.subst fun _ h => .atom (.inr (h.2.commit g h.1.1))
  have he : bind (bind z H) (bd W.team) =
      bind z (fun x => pt x + G x + bind (bd W.team x) H) :=
    ha.cong fun _ h => h.2.boundary g h.1.1.fit
  refine ⟨_,hh,?_⟩
  rw [he,ha.distrib (fun x => pt x + G x),ha.distrib pt G,bind_pt,add_assoc z,cancel_left]
  exact hg.add hh'

theorem advance (g : W.Good M) (hp : p ∉ L) :
    Move (bd W.team) (At W M L b) (Degree W M (b+1)) (Target W M (insert p L)) := by
  apply Move.split (fun _ _ h => bd_on fun _ ha => h.cut g ha)
  intro x hx hn
  obtain ⟨hm,ho,c,hc,s,hs,v,t,hq⟩ := needed hx.1 hn
  refine ⟨fun y => y.disk.box p = {s},hs,?_,step_piece g hp hm ho hc hq⟩
  intro y hy
  apply bd_on
  intro a ha
  by_cases he : Target W M (insert p L) y
  · exact .inl (he.cut g ha)
  obtain ⟨_,_,_,_,z,hz,_⟩ := needed hy.1 he
  exact .inr ⟨he,by dsimp only; rw [cut_disk,Disk.fixed_away ha hz,hz]⟩

end TruthMines.Results.SetAgreement.Space.Marked
