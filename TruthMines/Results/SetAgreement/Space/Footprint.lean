module

public import TruthMines.Results.SetAgreement.Space.Layers

/-!
# Filtering by covered slots

The footprint records the slots with a fixed ordinary writer. It can
only grow along a face. With this footprint fixed we freeze the active
ordinary posts outside it. All other ordinary workers now operate on
a smaller bank, stopping at their first request for an exterior slot.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {F : Finset P} {i : P} {J : Finset A} {a : A} {b : ℕ}

noncomputable def foot (W : Scene P A V S) (M : Protocol P A V S D)
    (x : Disk P A V S) : Finset A := by
  classical
  exact W.slots.filter (W.Covers M x)

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem mem_foot : a ∈ W.foot M x ↔ a ∈ W.slots ∧ W.Covers M x a := by
  classical exact mem_filter

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem foot_sub (W : Scene P A V S) (M : Protocol P A V S D) (x : Disk P A V S) :
    W.foot M x ⊆ W.slots := fun _ h => (mem_foot.mp h).1

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem match_iff : W.Match M x ↔ W.foot M x = W.slots :=
  ⟨fun h => Subset.antisymm (foot_sub ..) (fun _ ha => mem_foot.mpr ⟨ha,h _ ha⟩),
   fun e _ h => (mem_foot.mp (e.symm ▸ h)).2⟩

theorem foot_cut {s : Disk.Place P S} (ha : s ∈ x.cuts W.team) :
    W.foot M x ⊆ W.foot M (x.cut s) := by
  intro j hj
  obtain ⟨hm,hc⟩ := mem_foot.mp hj
  exact mem_foot.mpr ⟨hm,hc.cut ha⟩

noncomputable def outer (W : Scene P A V S) (J : Finset A) (x : Disk P A V S) : Finset P := by
  classical
  exact W.team.filter fun i => i ∉ W.probe ∧ ∃ u, x.act i = some u ∧ u.slot ∉ J

omit [DecidableEq S] in
theorem mem_outer : i ∈ W.outer J x ↔
    i ∈ W.team ∧ i ∉ W.probe ∧ ∃ u, x.act i = some u ∧ u.slot ∉ J := by
  classical exact mem_filter

omit [DecidableEq S] in
theorem outer_active (h : i ∈ W.outer J x) : ∃ v, x.act i = some v := by
  obtain ⟨_,_,u,hu,_⟩ := mem_outer.mp h
  exact ⟨u,hu⟩

theorem outer_mono (W : Scene P A V S) (J : Finset A) (x : Disk P A V S)
    (s : Disk.Place P S) : W.outer J (x.cut s) ⊆ W.outer J x := by
  intro j hj
  obtain ⟨ht,hp,u,hu,hs⟩ := mem_outer.mp hj
  exact mem_outer.mpr ⟨ht,hp,u,(Disk.act_cut.mp hu).2.1,hs⟩

omit [DecidableEq S] in
theorem outer_limits (g : W.Good M) (hj : J ⊆ W.slots) (x : Disk P A V S) :
    W.Limits x (W.outer J x) J W.cap := by
  refine ⟨hj,g.pos,fun _ => le_rfl,?_⟩
  intro j h v hv hs
  obtain ⟨_,_,u,hu,hn⟩ := mem_outer.mp h
  rw [hv] at hu
  cases hu
  exact (hn hs).elim

theorem outer_lower (g : W.Good M) (h : W.Level M b y)
    (pin : W.Pins M x (W.outer J x)) (e : Piece (W.outer J) x y) :
    (W.freeze x (W.outer J x) J W.cap).Level M (b - (W.outer J x).card) y := by
  apply pin.lower_level h e.2
  intro j hj v hv
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
  obtain ⟨_,_,_,ha,hr⟩ := h.1.valid _ ht _ hv
  have he : j ∈ W.probe ↔ j ∈ (W.freeze x (W.outer J x) J W.cap).probe :=
    (freeze_probe hn).symm
  refine ⟨?_,fun h => hr.1 (he.mpr h),fun h => hr.2 fun hp => h (he.mp hp)⟩
  by_cases hp : j ∈ W.probe
  · exact .inr ⟨he.mp hp,ha.elim (fun h => g.contains h) (·.2)⟩
  left
  by_contra he
  exact hn (e.1 ▸ mem_outer.mpr ⟨ht,hp,v,hv,he⟩)

theorem outer_restore
    (h : (W.freeze x (W.outer J x) J W.cap).Fit M y) : W.outer J y = W.outer J x := by
  ext j
  constructor
  · intro hj
    by_contra hn
    obtain ⟨ht,hp,v,hv,hs⟩ := mem_outer.mp hj
    have H := (h.valid j (mem_sdiff.mpr ⟨ht,hn⟩) _ hv).2.2.2.1
    exact hs (H.resolve_right fun he => hp (mem_sdiff.mp he.1).1)
  intro hj
  obtain ⟨ht,hp,v,hv,hs⟩ := mem_outer.mp hj
  exact mem_outer.mpr ⟨ht,hp,v,(Pins.same h j hj).2.trans hv,hs⟩

omit [DecidableEq A] in
theorem Pins.match_iff (p : W.Pins M x F) (e : Follows x y F) (hj : J ⊆ W.slots) :
    (W.freeze x F J W.cap).Match M y ↔ J ⊆ W.foot M y := by
  constructor
  · exact fun h a ha => mem_foot.mpr ⟨hj ha,(p.cover e a).mp (h a ha)⟩
  exact fun h a ha => (p.cover e a).mpr (mem_foot.mp (h ha)).2

def Zone (W : Scene P A V S) (M : Protocol P A V S D) (J : Finset A)
    (b : ℕ) (x : Disk P A V S) := W.Level M b x ∧ J ⊆ W.foot M x

def Next (W : Scene P A V S) (M : Protocol P A V S D) (J : Finset A)
    (x : Disk P A V S) := W.Dead M x ∨ W.foot M x ≠ J

theorem Next.cut {s : Disk.Place P S} (h : W.Next M J x) (hj : J ⊆ W.foot M x)
    (ha : s ∈ x.cuts W.team) : W.Next M J (x.cut s) :=
  h.imp (fun hd => hd.cut ha) fun hn he =>
    hn (Subset.antisymm (he ▸ foot_cut ha) hj)

theorem outer_terms (g : W.Good M) (p : W.Pins M x (W.outer J x))
    (l : W.Limits x (W.outer J x) J W.cap)
    (h : (W.freeze x (W.outer J x) J W.cap).Fit M y)
    (hm : (W.freeze x (W.outer J x) J W.cap).Match M y) :
    (W.Next M J y ∨ (W.outer J y).card < (W.outer J x).card) ↔
      (W.freeze x (W.outer J x) J W.cap).Dead M y := by
  have e := Pins.same h
  constructor
  · rintro ((hd|hn)|hc)
    · exact p.dead l e hd
    · have hsub := (p.match_iff e l.slots).mp hm
      obtain ⟨a,ha,he⟩ := not_subset.mp (show ¬ W.foot M y ⊆ J from fun h =>
        hn (Subset.antisymm h hsub))
      obtain ⟨i,hi,hp,s,hs,hq⟩ := (mem_foot.mp ha).2
      exact ⟨i,mem_sdiff.mpr ⟨hi,p.fixed e hs⟩,s,hs,.inr ⟨a,hq,
        fun h => h.elim he (fun g => hp (mem_sdiff.mp g.1).1)⟩⟩
    rw [outer_restore h] at hc
    exact (lt_irrefl _ hc).elim
  intro hd
  left
  rcases escape g.contains hd with hd | ⟨a,ha,he,hq⟩
  · exact .inl hd
  exact .inr fun eq => he (eq ▸ mem_foot.mpr ⟨ha,hq⟩)

end TruthMines.Results.SetAgreement.Space.Scene
