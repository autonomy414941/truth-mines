module

public import TruthMines.Results.SetAgreement.Space.Edge
public import TruthMines.Core.Distributed.ExecutionCells.Homotopy
public import TruthMines.Results.SetAgreement.Space.IdleFactor

/-!
# Solo contraction after fixing the final coordinate

The other factors have only vertical faces. At a fixed private state
and bank the same solo path thus works over all their choices.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p : P} {b : ℕ} {m n : A → V} {s t : S}

namespace Idle

def At (W : Scene P A V S) (M : Protocol P A V S D) (p : P) (b : ℕ)
    (m : A → V) (s : S) (x : Disk P A V S) : Prop :=
  W.Level M b x ∧ x.mem = m ∧ x.box p = {s}

theorem face (e : W.Idle p) (g : W.Good M) (h : At W M p b m s x)
    {a : Disk.Place P S} (ha : a ∈ x.cuts W.team) : At W M p b m s (x.cut a) := by
  have hn : a.1 ≠ p := fun eq => by
    have := (Disk.mem_cuts.mp ha).2.1
    simp [eq,h.2.2] at this
  exact ⟨h.1.down g ha,(e.cut h.1.1 (Disk.mem_cuts.mp ha).1 hn).1.trans h.2.1,
    Disk.fixed_away ha h.2.2⟩

theorem done (e : W.Idle p) (hs : W.Stop M p s) :
    Move (Disk.bd W.team) (At W M p b m s) (W.Level M (b+1)) (W.Dead M) := by
  intro z hz _
  refine ⟨0,.zero,?_⟩
  rw [zero_bind,add_zero]
  exact hz.mono fun _ h => ⟨p,e.mem,s,h.2.2,hs⟩

theorem step (e : W.Idle p) (g : W.Good M) (hs : ¬ W.Stop M p s)
    (ht : s ≠ t) (v : Option (Post A V S))
    (hv : ∀ x, At W M p b m s x → W.LiveEdge M x p s t v)
    (hn : Post.apply (Post.fire s v) m = n)
    (later : Move (Disk.bd W.team) (At W M p b n t) (W.Level M (b+1)) (W.Dead M)) :
    Move (Disk.bd W.team) (At W M p b m s) (W.Level M (b+1)) (W.Dead M) := by
  intro z hz hd
  let H (x : Disk P A V S) := pt (x.edge p s t v)
  let G (x : Disk P A V S) := pt ((x.edge p s t v).cut ⟨p,s⟩)
  have he (x) (h : At W M p b m s x) := h.1.edge g e.mem h.2.2 ht (hv _ h)
  have hw : On (W.Level M (b+1)) (bind z H) := hz.subst fun _ h => .atom (he _ h)
  have hu : On (At W M p b n t) (bind z G) := by
    apply hz.subst
    intro x h
    apply On.atom
    refine ⟨(he x h).cut g (Disk.edge_cuts ht e.mem x v).1,?_,?_⟩
    · simpa only [Disk.cut,Disk.hit,Disk.edge,update_self,h.2.1] using hn
    rw [Disk.cut_box,Disk.edge_box]
    ext a
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have hd' := hd.both (hz.subst (F := Disk.bd W.team) (R := At W M p b m s)
    fun _ h => Disk.bd_on fun _ ha => e.face g h ha)
  have hrel : On (W.Dead M) ((z + bind (bind z H) (Disk.bd W.team)) + bind z G) := by
    apply hz.homotopy (F := pt) hd'
    · rintro x ⟨⟨j,hj,d,hbox,hstop⟩,hx⟩
      have hne : j ≠ p := by
        rintro rfl
        rw [hx.2.2] at hbox
        cases singleton_inj.mp hbox
        exact hs hstop
      exact .atom ⟨j,hj,d,(x.edge_away hne _ _ _).1.trans hbox,hstop⟩
    intro x h
    have hh := hv _ h
    unfold H G
    rw [pt_bind,Disk.edge_bd e.mem h.2.2 (h.1.1.inactive e.mem h.2.2) ht
      (hh.lower ht) (fun _ ha => hh.higher ha),add_assoc (pt x) (pt _),cancel_left,cancel]
    exact .zero
  have hb : On (W.Dead M) (bind (bind z G) (Disk.bd W.team)) :=
    hrel.diff (by rw [Level.boundary hw]; exact hd) fun _ h => dead_bd h
  obtain ⟨w,hw',hw''⟩ := later _ hu hb
  exact ⟨bind z H + w,hw.add hw', by rw [add_bind,← add_assoc]; exact hrel.trans hw''⟩

theorem path (e : W.Idle p) (g : W.Good M) (h : Path M m s) :
    Move (Disk.bd W.team) (At W M p b m s) (W.Level M (b+1)) (W.Dead M) := by
  induction h with
  | done hd => exact e.done (.inl ⟨_,hd⟩)
  | @read m s r hr _ ih =>
    by_cases hn : W.Stop M p s
    · exact e.done hn
    by_cases ht : s = r m
    · rw [← ht] at ih
      exact ih
    exact e.step g hn ht none (fun x hx =>
      .inl ⟨rfl,r,hr,congrArg r hx.2.1.symm⟩) rfl ih
  | @post m s a v t hw _ ih =>
    by_cases hn : W.Stop M p s
    · exact e.done hn
    have ha : W.Allow p a := of_not_not fun h =>
      hn (.inr ⟨a,⟨v,t,hw⟩,h⟩)
    have hp : p ∈ W.probe := (ha.resolve_left (by simp [e.empty])).1
    let u : Post A V S := ⟨s,t,a,v,W.floor⟩
    refine e.step g hn (g.fresh _ _ _ _ hw) (some u) ?_ ?_ ih
    · intro x hx
      refine .inr ⟨u,rfl,rfl,rfl,hw,ha,⟨fun _ => rfl,fun h => (h hp).elim⟩,?_⟩
      intro j hj w he
      by_cases hjp : j = p
      · subst j; rw [hx.1.1.inactive e.mem hx.2.2] at he; contradiction
      rw [e.quiet hx.1.1 hj hjp] at he
      contradiction
    simp [Post.apply,Post.fire,Option.filter,u]

theorem fixed (e : W.Idle p) (g : W.Good M) :
    Move (Disk.bd W.team) (W.Within M b (fun x => (x.box p).card ≤ 1))
      (W.Level M (b+1)) (W.Dead M) := by
  apply Move.split (fun _ _ h => dead_bd h)
  intro x hx _
  have hc := card_pos.mpr (hx.1.1.full _ e.mem)
  obtain ⟨s,hs⟩ := card_eq_one.mp (le_antisymm hx.2 hc)
  let : Nonempty S := ⟨s⟩
  obtain ⟨f,hf⟩ := hx.1.1.choice
  have hpath := g.solo _ _ (hx.1.1.joint f hf) p e.mem
  rw [(hx.1.1.fixed e.mem hs _).mp (hf _ e.mem)] at hpath
  refine ⟨fun y => y.mem = x.mem ∧ y.box p = {s},⟨rfl,hs⟩,?_,?_⟩
  · intro y hy
    apply Disk.bd_on
    intro a ha
    by_cases hd : W.Dead M y
    · exact .inl (hd.cut ha)
    have hn : a.1 ≠ p := by
      intro he
      have H := (Disk.mem_cuts.mp ha).2.1
      rw [he] at H
      exact H.not_ge hy.2
    have he := e.cut hy.1.1 (Disk.mem_cuts.mp ha).1 hn
    exact .inr ⟨hd,by dsimp only; rw [he.1,he.2.1]⟩
  intro z hz hd
  exact e.path g hpath z (hz.mono fun _ h => ⟨h.1.1,h.2.2⟩) hd

end Idle

theorem empty_bank (g : W.Good M) (he : W.slots = ∅) (hb : b < W.team.card) :
    W.Vanish M b := by
  induction ht : W.team.card using Nat.strong_induction_on generalizing W b with
  | h n ih =>
    have hp : ∃ p, W.Idle p := by
      rcases W.probe.eq_empty_or_nonempty with h | ⟨p,hp⟩
      · obtain ⟨p,hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hb)
        exact ⟨p,hp,he,fun i hi => (notMem_empty i (h ▸ hi)).elim⟩
      exact ⟨p,g.subset hp,he,fun i hi => card_le_one.mp g.size _ hi _ hp⟩
    obtain ⟨p,e⟩ := hp
    refine finish g (e.remove g hb ?_) (e.fixed g)
    intro R gr hr lt d hd
    exact ih _ (lt.trans_eq ht) gr hr hd rfl

theorem empty_core (g : W.Good M) (he : W.slots = ∅) (hb : b < W.team.card) :
    W.Core M b := by
  intro z hz hd
  obtain ⟨w,hw,hw'⟩ := empty_bank g he hb z (hz.mono fun _ h => h.1) hd
  exact ⟨w,hw.mono fun _ h => ⟨h,by simp [Match,he]⟩,hw'⟩

end TruthMines.Results.SetAgreement.Space.Scene
