module

public import TruthMines.Results.SetAgreement.Space.Priority

/-!
# Reduction from arbitrary priorities to one lowest-priority worker
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p : P} {u : Post A V S} {b : ℕ}

omit [DecidableEq S] in
theorem above_restore (p : P) (hu : x.act p = some u) (hp : p ∈ W.team)
    (e : Follows x y (W.above p x))
    (h : ∀ i ∈ W.team \ W.above p x, ∀ v, y.act i = some v →
      v.rank < W.ceiling u v.slot) : W.above p y = W.above p x := by
  ext j
  have he := (e _ (above_self hp hu)).2.trans hu
  constructor
  · intro hj
    by_contra hn
    obtain ⟨ht,w,v,hw,hv,hs,hr⟩ := mem_above.mp hj
    rw [he] at hw
    cases hw
    have H := h _ (mem_sdiff.mpr ⟨ht,hn⟩) _ hv
    simp [ceiling,hs.symm] at H
    exact (not_lt.mpr hr) H
  intro hj
  obtain ⟨ht,w,v,hw,hv,hs,hr⟩ := mem_above.mp hj
  exact mem_above.mpr ⟨ht,w,v,(e _ (above_self hp hu)).2.trans hw,(e _ hj).2.trans hv,hs,hr⟩

theorem remove_active (g : W.Good M) (ho : W.probe = ∅) (hp : p ∈ W.team)
    (hb : b + W.slots.card ≤ W.team.card)
    (sub : ∀ R : Scene P A V S, R.Good M → R.probe = ∅ → R.slots = W.slots →
      R.team.card < W.team.card → ∀ d, d + R.slots.card ≤ R.team.card → R.Vanish M d) :
    Move (Disk.bd W.team) (W.Level M b) (W.Level M (b+1))
      (fun x => W.Dead M x ∨ x.act p = none) := by
  apply layers W.team (W.above p) (fun _ h => Level.bd g h) (fun _ h => h.1.square)
    _ (fun _ _ h => above_active h) (above_mono W p)
  · intro x hx hn
    obtain ⟨hn,ha⟩ := not_or.mp hn
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ha
    let F := W.above p x
    let R := W.freeze x F W.slots (W.ceiling u)
    have pin : W.Pins M x F :=
      ⟨hx.1,fun _ h => (mem_above.mp h).1,fun _ h => above_active h⟩
    have l := above_limits g ho hx.1 hp hu
    have gd : R.Good M := pin.good g l
    have er : R.probe = ∅ := by simp [R,freeze,ho]
    have ec : R.team.card = W.team.card - F.card := card_sdiff_of_subset pin.sub
    have hf := card_pos.mpr (show F.Nonempty from ⟨p,above_self hp hu⟩)
    have hk : F.card ≤ b := pin.bound (y := x) (fun _ _ => ⟨rfl,rfl⟩) hx.2
    have sol := sub R gd er rfl (by omega) (b - F.card) (by change _ + W.slots.card ≤ _; omega)
    have same (y : Disk P A V S) (hy : R.Fit M y) : W.above p y = F :=
      above_restore p hu hp (Pins.same hy) fun j hj v hv =>
        ((hy.valid j hj v hv).2.2.2.2.2 (by simp [er])).2
    apply pin.transfer g l hk sol.within
    · exact fun y h => ⟨above_lower ho h.1 hp hu pin h.2.2,trivial⟩
    · exact fun _ _ _ _ _ => trivial
    · exact fun y h => pin.back_level l g.size hk h.1
    · intro y hy _ a ha
      right
      have es := same y hy
      change _ < F.card
      rw [← es]
      exact loses (sel := W.above p) (fun _ h => above_active h) (above_mono W p y a)
        (es.symm ▸ (Disk.mem_cuts.mp ha).1)
    intro y hy _
    have ep := (Pins.same hy _ (above_self hp hu)).2.trans hu
    constructor
    · rintro ((hd|he)|hc)
      · exact pin.dead l (Pins.same hy) hd
      · rw [he] at ep; contradiction
      exact False.elim ((not_lt.mpr (card_le_card (same y hy).symm.le)) hc)
    exact fun h => .inl (.inl (back_dead g.contains h))
  intro x _ h a ha
  rcases h with h | h
  · exact .inl (h.cut ha)
  right
  by_cases e : p = a.1
  · rw [e,Disk.cut_self]
  rw [Disk.cut_other e,h,Post.trim_none]

theorem distinguish [Fintype A] (g : W.Good M) (ho : W.probe = ∅) (hp : p ∈ W.team)
    (hb : b + W.slots.card ≤ W.team.card)
    (sub : ∀ R : Scene P A V S, R.Good M → R.probe = ∅ → R.slots = W.slots →
      R.team.card < W.team.card → ∀ d, d + R.slots.card ≤ R.team.card → R.Vanish M d)
    (solve : ∀ r, (W.focus p r).Good M → (W.focus p r).Vanish M b) :
    W.Vanish M b :=
  finish g (remove_active g ho hp hb sub) (focus_kill g ho hp solve)

end TruthMines.Results.SetAgreement.Space.Scene
