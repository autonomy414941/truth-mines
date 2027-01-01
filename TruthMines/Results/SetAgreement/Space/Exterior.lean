module

public import TruthMines.Results.SetAgreement.Space.Footprint
public import TruthMines.Results.SetAgreement.Space.Relative

/-!
# Removing the exterior posts of a distinguished process

The differential on such a term, with the distinguished post kept
active, is exactly the matched differential for the smaller ordinary
team. Here the strict dimension inequality is essential.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {F : Finset P} {i : P} {b : ℕ}

def Inside (W : Scene P A V S) (x : Disk P A V S) : Prop :=
  ∀ i ∈ W.team, ∀ u, x.act i = some u → u.slot ∈ W.slots

noncomputable def far (W : Scene P A V S) (x : Disk P A V S) : Finset P := by
  classical
  exact W.team.filter fun i => ∃ u, x.act i = some u ∧ u.slot ∉ W.slots

omit [DecidableEq P] [DecidableEq S] in
theorem mem_far : i ∈ W.far x ↔ i ∈ W.team ∧ ∃ u, x.act i = some u ∧ u.slot ∉ W.slots := by
  classical exact mem_filter

omit [DecidableEq P] [DecidableEq S] in
theorem far_active (h : i ∈ W.far x) : ∃ v, x.act i = some v := by
  obtain ⟨_,u,hu,_⟩ := mem_far.mp h
  exact ⟨u,hu⟩

omit [DecidableEq P] in
theorem far_probe (h : W.Fit M x) : W.far x ⊆ W.probe := by
  intro j hj
  obtain ⟨ht,u,hu,hs⟩ := mem_far.mp hj
  exact ((h.valid _ ht _ hu).2.2.2.1.resolve_left hs).1

theorem far_mono (W : Scene P A V S) (x : Disk P A V S) (a : Disk.Place P S) :
    W.far (x.cut a) ⊆ W.far x := by
  intro j hj
  obtain ⟨ht,u,hu,hs⟩ := mem_far.mp hj
  exact mem_far.mpr ⟨ht,u,(Disk.act_cut.mp hu).2.1,hs⟩

theorem Inside.cut (h : W.Inside x) (a : Disk.Place P S) : W.Inside (x.cut a) :=
  fun _ hi _ hu => h _ hi _ (Disk.act_cut.mp hu).2.1

omit [DecidableEq P] [DecidableEq S] in
theorem inside_iff : W.Inside x ↔ W.far x = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨ht,u,hu,hs⟩ := mem_far.mp hj
    exact hs (h _ ht _ hu)
  intro h j hj v hv
  by_contra hn
  exact (notMem_empty j) (h ▸ mem_far.mpr ⟨hj,v,hv,hn⟩)

omit [DecidableEq A] in
theorem Inside.match_freeze (h : W.Pins M x F) (e : Follows x y F) :
    (W.freeze x F W.slots W.cap).Match M y ↔ W.Match M y :=
  ⟨fun hm _ ha => (h.cover e _).mp (hm _ ha),fun hm _ ha => (h.cover e _).mpr (hm _ ha)⟩

omit [DecidableEq S] in
theorem far_limits (g : W.Good M) (x : Disk P A V S) :
    W.Limits x (W.far x) W.slots W.cap := by
  refine ⟨Subset.rfl,g.pos,fun _ => le_rfl,?_⟩
  intro j hj v hv hs
  obtain ⟨_,u,hu,hn⟩ := mem_far.mp hj
  rw [hv] at hu
  cases hu
  exact (hn hs).elim

theorem far_lower (h : W.Level M b y) (pin : W.Pins M x (W.far x))
    (e : Piece W.far x y) :
    (W.freeze x (W.far x) W.slots W.cap).Level M (b - (W.far x).card) y := by
  apply pin.lower_level h e.2
  intro j hj v hv
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
  obtain ⟨_,_,_,ha,hr⟩ := h.1.valid _ ht _ hv
  have he : j ∈ W.probe ↔ j ∈ (W.freeze x (W.far x) W.slots W.cap).probe :=
    (freeze_probe hn).symm
  exact ⟨ha.imp_right (fun g => ⟨he.mp g.1,g.2⟩),fun h => hr.1 (he.mpr h),
    fun h => hr.2 fun hp => h (he.mp hp)⟩

theorem far_restore (h : (W.freeze x (W.far x) W.slots W.cap).Fit M y)
    (er : W.far x = W.probe) : W.far y = W.far x := by
  ext j
  constructor
  · intro hj
    by_contra hn
    obtain ⟨ht,v,hv,hs⟩ := mem_far.mp hj
    have H := (h.valid j (mem_sdiff.mpr ⟨ht,hn⟩) _ hv).2.2.2.1
    exact hn (er.symm ▸ (mem_sdiff.mp (H.resolve_left hs).1).1)
  intro hj
  obtain ⟨ht,v,hv,hs⟩ := mem_far.mp hj
  exact mem_far.mpr ⟨ht,v,(Pins.same h j hj).2.trans hv,hs⟩

theorem remove_far (g : W.Good M) (hb : b + W.slots.card < W.team.card)
    (sub : ∀ R : Scene P A V S, R.Good M → R.probe = ∅ → R.slots = W.slots →
      R.team.card < W.team.card → ∀ d, d + R.slots.card < R.team.card → R.Core M d) :
    Move (Disk.bd W.team) (W.Matched M b) (W.Matched M (b+1))
      (fun x => W.Dead M x ∨ W.Inside x) := by
  apply layers W.team W.far _ (fun _ h => h.1.1.square)
    (fun _ _ h a ha => h.imp (fun hd => hd.cut ha) (fun hi => hi.cut a))
    (fun _ _ h => far_active h) (far_mono W)
  · intro x hx hn
    let F := W.far x
    let R := W.freeze x F W.slots W.cap
    have hf : 0 < F.card := card_pos.mpr (nonempty_iff_ne_empty.mpr fun h =>
      hn (.inr (inside_iff.mpr h)))
    have eq : F = W.probe := eq_of_subset_of_card_le (far_probe hx.1.1) (le_trans g.size hf)
    have pin : W.Pins M x F :=
      ⟨hx.1.1,fun _ h => (mem_far.mp h).1,fun _ h => far_active h⟩
    have l := far_limits g x
    have gd : R.Good M := pin.good g l
    have er : R.probe = ∅ := by simp [R,freeze,eq]
    have ec : R.team.card = W.team.card - F.card := card_sdiff_of_subset pin.sub
    have hk : F.card ≤ b := pin.bound (y := x) (fun _ _ => ⟨rfl,rfl⟩) hx.1.2
    have sol := sub R gd er rfl (by omega) (b - F.card) (by change _ + W.slots.card < _; omega)
    apply pin.transfer (Q := R.Match M) g l hk sol
    · intro y h
      exact ⟨far_lower h.1.1 pin h.2.2,(Inside.match_freeze pin h.2.2.2).mpr h.1.2⟩
    · exact fun _ _ h _ ha => h.cut ha
    · exact fun _ h => ⟨pin.back_level l g.size hk h.1,
        (Inside.match_freeze pin (Pins.same h.1.1)).mp h.2⟩
    · intro y hy _ a ha
      right
      rw [← far_restore hy eq]
      exact loses (sel := W.far) (fun _ h => far_active h) (far_mono W y a)
        ((far_restore hy eq).symm ▸ (Disk.mem_cuts.mp ha).1)
    intro y hy _
    have es := far_restore hy eq
    constructor
    · rintro ((hd|he)|hc)
      · exact pin.dead l (Pins.same hy) hd
      · exact False.elim ((not_or.mp hn).2 (inside_iff.mpr (es.symm.trans (inside_iff.mp he))))
      rw [es] at hc
      exact (lt_irrefl _ hc).elim
    exact fun h => .inl (.inl (back_dead g.contains h))
  intro x hx
  exact Disk.bd_on fun _ ha => ⟨hx.1.cut g ha,hx.2.cut ha⟩

end TruthMines.Results.SetAgreement.Space.Scene
