module

public import TruthMines.Results.SetAgreement.Space.Idle

/-!
# Removing a positive-dimensional distinguished factor on an empty bank
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene.Idle

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p : P} {b : ℕ}

theorem less {a : Disk.Place P S} (ha : a ∈ x.cuts {p}) :
    ((x.cut a).box p).card < (x.box p).card := by
  obtain ⟨hp,_,hm⟩ := Disk.mem_cuts.mp ha
  rw [← mem_singleton.mp hp,Disk.cut_box]
  exact card_erase_lt_of_mem hm

def Small (W : Scene P A V S) (M : Protocol P A V S D) (p : P) (y : Disk P A V S) :=
  W.Dead M y ∨ (y.box p).card ≤ 1

theorem remove_piece (e : W.Idle p) (g : W.Good M) (h : W.Level M b x)
    (hc : 1 < (x.box p).card)
    (sol : (W.rest p x).Vanish M (b - ((x.box p).card - 1))) :
    Move (Disk.bd W.team)
      (fun y => W.Level M b y ∧ ¬ Small W M p y ∧
        (y.box p).card = (x.box p).card ∧ x.Same y p)
      (W.Level M (b+1))
      (fun y => Small W M p y ∨ (y.box p).card < (x.box p).card) := by
  let R := W.rest p x
  let d := b - ((x.box p).card - 1)
  let B y := Small W M p y ∨ (y.box p).card < (x.box p).card
  have gd := e.good g h.1
  have hb : (x.box p).card - 1 ≤ b := by have := h.2; have := e.dim x; omega
  have drop {z : Ch (Disk P A V S)} (hz : On (R.Fit M) z) :
      On B (bind z (Disk.bd {p})) := by
    apply hz.subst
    intro y hy
    apply Disk.bd_on
    intro a ha
    right
    have := less ha
    rwa [(same_rest hy).1] at this
  have term (y) (hy : R.Fit M y) : B y ↔ R.Dead M y := by
    rw [show R.Dead M y ↔ W.Dead M y from (e.dead hc (same_rest hy)).symm]
    unfold B Small
    rw [(same_rest hy).1]
    simp [hc.not_ge]
  intro z hz hd
  have hu : On (R.Level M d) z := by
    apply hz.mono
    rintro y ⟨hy,_,he,hs⟩
    refine ⟨e.lower h.1 hy.1 hs.symm,?_⟩
    have := hy.2
    have := e.dim y
    change y.dim (W.team.erase p) ≤ b - ((x.box p).card - 1)
    omega
  have hv := hu.mono (Q := R.Fit M) fun _ he => he.1
  rw [e.split hz,add_comm] at hd
  have hc' : On (R.Fit M) (bind z (Disk.bd (W.team.erase p))) :=
    hv.subst fun _ he => Disk.bd_on fun _ ha => he.cut gd ha
  obtain ⟨w,hw,hw'⟩ := sol z hu (((drop hv).elim hd).both hc' |>.mono
    fun _ hy => (term _ hy.2).mp hy.1)
  refine ⟨w,hw.mono ?_,?_⟩
  · intro y hy
    refine ⟨e.lift h.1 hy.1,?_⟩
    rw [e.dim y,(same_rest hy.1).1]
    have hi : y.dim (W.team.erase p) ≤ b - ((x.box p).card - 1) + 1 := hy.2
    omega
  have hr := Level.after gd hu hw
  rw [e.split hw,← add_assoc]
  exact .add ((hw'.both hr).mono fun _ hy => (term _ hy.2.1).mpr hy.1)
    (drop (hw.mono fun _ hy => hy.1))

theorem remove (e : W.Idle p) (g : W.Good M) (hb : b < W.team.card)
    (sub : ∀ R : Scene P A V S, R.Good M → R.slots = ∅ →
      R.team.card < W.team.card → ∀ d, d < R.team.card → R.Vanish M d) :
    Move (Disk.bd W.team) (W.Level M b) (W.Level M (b+1))
      (fun x => W.Dead M x ∨ (x.box p).card ≤ 1) := by
  apply Move.pieces (fun x => (x.box p).card) (fun _ h => Level.bd g h)
    (fun _ h => h.1.square)
  · intro x _
    apply Disk.bd_on
    intro a ha
    by_cases h : a.1 = p
    · have hlt : ((x.cut a).box p).card < (x.box p).card :=
        less (Disk.mem_cuts.mpr ⟨mem_singleton.mpr h,(Disk.mem_cuts.mp ha).2⟩)
      by_cases he : W.Dead M x
      · exact .inl (.inl (he.cut ha))
      exact .inr ⟨not_or.mpr ⟨he,not_le.mpr (h ▸ (Disk.mem_cuts.mp ha).2.1)⟩,hlt.le⟩
    rw [Disk.cut_away (Ne.symm h)]
    by_cases he : W.Dead M x ∨ (x.box p).card ≤ 1
    · exact .inl (he.imp_left fun hd => hd.cut ha)
    exact .inr ⟨he,le_rfl⟩
  intro x hx hn
  refine ⟨fun y => x.Same y p,⟨rfl,rfl⟩,?_,?_⟩
  · intro y hy
    apply Disk.bd_on
    intro a ha he _ _
    have hne : a.1 ≠ p := fun h =>
      (less (x := y) (a := a) (Disk.mem_cuts.mpr
        ⟨mem_singleton.mpr h,(Disk.mem_cuts.mp ha).2⟩)).ne he
    have hs := (e.cut hy.1 (Disk.mem_cuts.mp ha).1 hne).2
    exact ⟨fun h => h.trans hs.symm,fun h => h.trans hs⟩
  have hc := lt_of_not_ge (not_or.mp hn).2
  have hr : (W.rest p x).team.card = W.team.card - 1 := card_erase_of_mem e.mem
  have hw := e.dim x
  have he := hx.2
  exact e.remove_piece g hx hc (sub _ (e.good g hx.1) rfl (by omega) _ (by omega))

end TruthMines.Results.SetAgreement.Space.Scene.Idle
