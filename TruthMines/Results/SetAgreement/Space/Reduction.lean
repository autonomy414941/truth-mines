module

public import TruthMines.Results.SetAgreement.Space.Footprint

/-!
# Reduction to a full matching

The strict inequality in the smaller matched problem gains just enough
for a weak inequality in the full execution complex. We use this
reduction both for cycles and for primitives.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {J : Finset A} {b : ℕ}

def Smaller (W : Scene P A V S) (M : Protocol P A V S D) :=
  ∀ R : Scene P A V S, R.Good M → R.slots.card < W.slots.card →
    ∀ d, d + R.slots.card < R.team.card → R.Core M d

theorem zone_step (g : W.Good M) (hj : J ⊂ W.slots) (hb : b + W.slots.card ≤ W.team.card)
    (sub : W.Smaller M) :
    Move (Disk.bd W.team) (W.Zone M J b) (W.Zone M J (b+1)) (W.Next M J) := by
  apply layers W.team (W.outer J) _ (fun _ h => h.1.1.square)
    (fun _ h hd _ ha => hd.cut h.2 ha)
    (fun _ _ h => outer_active h) (outer_mono W J)
  · intro x hx hn
    let F := W.outer J x
    let R := W.freeze x F J W.cap
    have pin : W.Pins M x F :=
      ⟨hx.1.1,fun _ h => (mem_outer.mp h).1,fun _ h => outer_active h⟩
    have l := outer_limits g hj.1 x
    have gd : R.Good M := pin.good g l
    have ec : R.team.card = W.team.card - F.card := card_sdiff_of_subset pin.sub
    have hk : F.card ≤ b := pin.bound (y := x) (fun _ _ => ⟨rfl,rfl⟩) hx.1.2
    have hc : R.slots.card < W.slots.card := card_lt_card hj
    have sol := sub R gd hc (b-F.card) (by omega)
    apply pin.transfer (Q := R.Match M) g l hk sol
    · intro y h
      exact ⟨outer_lower g h.1.1 pin h.2.2,(pin.match_iff h.2.2.2 hj.1).mpr h.1.2⟩
    · exact fun _ _ h _ ha => h.cut ha
    · intro y h
      exact ⟨pin.back_level l g.size hk h.1,(pin.match_iff (Pins.same h.1.1) hj.1).mp h.2⟩
    · intro y hy _ a ha
      right
      rw [← outer_restore hy]
      exact loses (sel := W.outer J) (fun _ h => outer_active h) (outer_mono W J y a)
        ((outer_restore hy).symm ▸ (Disk.mem_cuts.mp ha).1)
    exact fun _ hy hm => outer_terms g pin l hy hm
  intro x hx
  exact Disk.bd_on fun _ ha => ⟨hx.1.cut g ha,hx.2.trans (foot_cut ha)⟩

noncomputable def gap (W : Scene P A V S) (M : Protocol P A V S D) (x : Disk P A V S) :=
  W.slots.card - (W.foot M x).card

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem gap_eq (e : W.gap M x = W.gap M y) (h : W.foot M x ⊆ W.foot M y) :
    W.foot M x = W.foot M y := by
  have := card_le_card (W.foot_sub M y)
  unfold gap at e
  exact eq_of_subset_of_card_le h (by omega)

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem gap_lt (h : W.foot M x ⊆ W.foot M y) (ne : W.foot M y ≠ W.foot M x) :
    W.gap M y < W.gap M x := by
  have := card_le_card h
  have hn := mt (fun e => (gap_eq e h).symm) ne
  unfold gap at *
  omega

theorem reduce (g : W.Good M) (hb : b + W.slots.card ≤ W.team.card)
    (sub : W.Smaller M) : W.Reduce M b := by
  apply Move.pieces (W.gap M) (fun _ h => Level.bd g h) (fun _ h => h.1.square)
  · intro x _
    apply Disk.bd_on
    intro a ha
    by_cases h : W.Dead M x ∨ W.Match M x
    · exact .inl (h.imp (fun hd => hd.cut ha) (fun hm => hm.cut ha))
    exact .inr ⟨h,Nat.sub_le_sub_left (card_le_card (foot_cut ha)) _⟩
  intro x hx hn
  have he : ¬ W.Match M x := fun h => hn (.inr h)
  have hj : W.foot M x ⊂ W.slots :=
    ⟨W.foot_sub M x,fun h => he (match_iff.mpr (Subset.antisymm (W.foot_sub M x) h))⟩
  refine ⟨fun y => W.foot M y = W.foot M x,rfl,?_,?_⟩
  · intro y _
    apply Disk.bd_on
    intro a ha e _ _
    dsimp only
    rw [gap_eq e.symm (foot_cut ha)]
  intro z hz hd
  have hu : On (W.Zone M (W.foot M x) b) z :=
    hz.mono fun _ h => ⟨h.1,h.2.2.2.symm.le⟩
  have hh : On (W.Next M (W.foot M x)) (bind z (Disk.bd W.team)) := by
    apply hd.mono
    rintro y ((hy|hy)|hy)
    · exact .inl hy
    · exact .inr fun eq => he (match_iff.mpr (eq.symm.trans (match_iff.mp hy)))
    exact .inr fun eq => (ne_of_lt hy) (congrArg (fun s : Finset A => W.slots.card - s.card) eq)
  obtain ⟨w,hw,hw'⟩ := zone_step g hj hb sub z hu hh
  have hzone : On (W.Zone M (W.foot M x) b) (z + bind w (Disk.bd W.team)) :=
    hu.add (hw.subst fun _ h => Disk.bd_on fun _ ha => ⟨h.1.cut g ha,h.2.trans (foot_cut ha)⟩)
  refine ⟨w,hw.mono fun _ h => h.1,(hw'.both hzone).mono ?_⟩
  rintro y ⟨hy,hz⟩
  exact hy.imp (fun h => .inl h) (fun e => gap_lt hz.2 e)

end TruthMines.Results.SetAgreement.Space.Scene
