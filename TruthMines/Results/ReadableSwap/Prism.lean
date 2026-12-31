module

public import TruthMines.Results.ReadableSwap.Faces

/-!
# Taking one step over a chain

A read opens a vertical pair. A swap opens an edge above all the
current competitors at that slot. It can keep its response when it
has no competitors. In either case its source face is the original
cell and its other old faces are the prisms on the original faces.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk Post pt bind)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

structure Job (P A V S D : Type) where
  who : P
  src : Tag D S
  dst : Local D S
  post : Option (Write A V S D)

namespace Job

variable (e : Job P A V S D) (J : Finset A)

def prism (x : Cell P A V S D) := x.edge e.who (some e.src) e.dst e.post

def finish (x : Cell P A V S D) := (e.prism x).cut ⟨e.who,some e.src⟩

structure Legal (M : Model P A V S D) (x : Cell P A V S D) : Prop where
  fixed : Fixed x e.who e.src
  diff : some e.src ≠ e.dst
  step : (e.post = none ∧ ∃ f, M.next e.src.2.2 = .read f ∧
            e.dst = some (advance e.src (f x.mem))) ∨
    ∃ u f, e.post = some u ∧ u.src = some e.src ∧ u.dst = e.dst ∧
      M.next e.src.2.2 = .swap u.slot u.val f ∧ u.slot ∈ J ∧
      (∀ j v, x.act j = some v → v.slot = u.slot → v.rank < u.rank) ∧
      (u.dst = none ∨ (u.dst = some (advance e.src (f (x.mem u.slot))) ∧
        ∀ j v, x.act j = some v → ¬ v.Below u))

variable {e J} {u : Write A V S D}

omit [Fintype P] [LinearOrder P] [DecidableEq S] [DecidableEq D] [DecidableEq A] in
theorem Legal.high (h : e.Legal J M x) (hu : e.post = some u) :
    u.slot ∈ J ∧ ∀ j v, x.act j = some v → v.slot = u.slot → v.rank < u.rank := by
  rcases h.step with ⟨hf,_⟩|⟨w,_,hw,_,_,_,ha,hb,_⟩
  · rw [hf] at hu; contradiction
  cases Option.some.inj (hw.symm.trans hu)
  exact ⟨ha,hb⟩

omit [Fintype P] [LinearOrder P] [DecidableEq A] in
theorem Legal.fire (h : e.Legal J M x) : Post.fire e.dst e.post = none := by
  rcases h.step with ⟨hf,_⟩|⟨u,_,hu,hs,_⟩
  · rw [hf,Post.none_fire]
  simp [Post.fire,hu,hs,Ne.symm h.diff]

omit [Fintype P] [LinearOrder P] in
theorem Legal.trim (h : e.Legal J M x) (c : Cut P D S) :
    Post.trim (x.hit c) e.post = e.post := by
  cases he : e.post with
  | none => exact Post.trim_none _
  | some u =>
    refine Post.trim_some.mpr ⟨rfl,fun w hw he' => ?_⟩
    exact (not_lt.mpr ((h.high he).2 _ _ (Post.fire_some.mp hw).1 he'.1.symm).le) he'.2

omit [DecidableEq A] in
theorem Legal.shape (h : e.Legal J M x) (hx : Shape x) : Shape (e.prism x) := by
  unfold prism
  constructor
  · intro j hj l hl he w u hw hu eq
    by_cases ej : j = e.who
    · subst j
      rw [Disk.edge_act] at hw
      rw [(x.edge_away (Ne.symm he) _ _ _).2] at hu
      exact ((h.high hw).2 _ _ hu eq.symm).ne'
    rw [(x.edge_away ej _ _ _).2] at hw
    by_cases el : l = e.who
    · subst l; rw [Disk.edge_act] at hu
      exact ((h.high hu).2 _ _ hw eq).ne
    rw [(x.edge_away el _ _ _).2] at hu
    exact hx.dist _ hj _ hl he w u hw hu eq
  intro j u hu
  by_cases ej : j = e.who
  · subst j; simp [h.diff]
  rw [(x.edge_away ej _ _ _).2] at hu
  rw [(x.edge_away ej _ _ _).1,hx.pair _ _ hu]

theorem Legal.fit (h : e.Legal J M x) (hx : Fits M B x) : Fits M B (e.prism x) := by
  refine ⟨h.shape hx.shape,?_,?_,?_⟩
  · intro j
    by_cases he : j = e.who
    · subst j; simp [prism]
    rw [prism,(x.edge_away he _ _ _).1]
    exact hx.full j
  · intro j u hu
    unfold prism at *
    by_cases he : j = e.who
    · subst j
      rw [Disk.edge_act] at hu
      rcases h.step with ⟨hf,_⟩|⟨w,f,hw,ha,hb,hc,_,_,ht⟩
      · rw [hf] at hu; contradiction
      cases Option.some.inj (hw.symm.trans hu)
      refine ⟨by rw [Disk.edge_box,ha,hb],by rw [ha,hb]; exact h.diff,e.src,f,ha,hc,
        ht.imp_right ?_⟩
      rintro ⟨hd,hlo⟩
      refine ⟨hd,fun i v hv => ?_⟩
      by_cases hi : i = e.who
      · subst i; rw [Disk.edge_act,hw] at hv; cases hv
        exact fun g => (lt_irrefl _) g.2
      rw [(x.edge_away hi _ _ _).2] at hv
      exact hlo _ _ hv
    rw [(x.edge_away he _ _ _).2] at hu
    obtain ⟨ha,hb,b,f,hc,hd,ht⟩ := hx.valid _ _ hu
    refine ⟨(x.edge_away he _ _ _).1.trans ha,hb,b,f,hc,hd,ht.imp_right ?_⟩
    rintro ⟨hr,hl⟩
    refine ⟨hr,fun i v hv => ?_⟩
    by_cases hi : i = e.who
    · subst i; rw [Disk.edge_act] at hv
      exact fun q => (not_lt.mpr ((h.high hv).2 _ _ hu q.1.symm).le) q.2
    rw [(x.edge_away hi _ _ _).2] at hv
    exact hl _ _ hv
  intro f hf
  have ho : Possible M B x.mem (update f e.who (some e.src)) := by
    apply hx.joint
    intro j
    by_cases ej : j = e.who
    · subst j
      simp only [Disk.select,hx.shape.inactive h.fixed,update_self]
      rw [show x.box e.who = _ from h.fixed]
      exact mem_singleton_self _
    rw [update_of_ne ej]
    exact ((x.edge_away ej _ _ _).select _).mp (hf j)
  have orig (he : f e.who = some e.src) : Possible M B x.mem f := by
    rwa [← he,update_eq_self] at ho
  have hh := hf e.who
  change Possible M B x.mem f
  rcases h.step with ⟨he,r,hr,ht⟩ | ⟨u,_,hu,hs,_⟩
  · simp [Disk.select,prism,he] at hh
    rcases hh with hh | hh
    · exact orig hh
    have H := ho.read (update_self ..) hr
    rwa [update_idem,← ht,← hh,update_eq_self] at H
  exact orig (by simpa [Disk.select,prism,hu,hs] using hh)

theorem Legal.bd (h : e.Legal J M x) (hx : Shape x) :
    Disk.bd univ (e.prism x) =
      pt x + pt (e.finish x) + bind (Disk.bd univ x) (fun y => pt (e.prism y)) :=
  Disk.edge_bd (mem_univ _) h.fixed (hx.inactive h.fixed) h.diff h.fire fun a _ => h.trim a

theorem Legal.dim (h : e.Legal J M x) (hx : Shape x) :
    (e.prism x).dim univ = x.dim univ + 1 := by
  have he := Disk.dim_cut (Disk.edge_cuts h.diff (mem_univ e.who) x e.post).2
  rw [Disk.edge_low h.fixed (hx.inactive h.fixed) h.diff h.fire] at he
  exact he.symm

omit [DecidableEq A] in
theorem Legal.cut (h : e.Legal J M x) :
    (⟨e.who,some e.src⟩ : Cut P D S) ∈ (e.prism x).cuts univ :=
  (Disk.edge_cuts h.diff (mem_univ e.who) x e.post).1

omit [Fintype P] in
theorem Legal.target (h : e.Legal J M x) :
    (e.finish x).box e.who = {e.dst} := by
  unfold finish
  rw [Disk.cut_box,prism,Disk.edge_box]
  ext z
  simp [mem_erase]
  have := h.diff
  grind

end Job

end TruthMines.Results.ReadableSwap
