module

public import TruthMines.Results.SetAgreement.Space.Distinguish
public import TruthMines.Results.SetAgreement.Space.Exterior
public import TruthMines.Results.SetAgreement.Space.IdleSolo
public import TruthMines.Results.SetAgreement.Space.Reduction

/-!
# Induction on the number of slots and the size of the team

For the unrestricted complex the boundary case is included. For the
matched subcomplex we need only strict inequality. This permits an
exterior active post to be removed there before applying the erasure
argument. A full cover will use only the ordinary workers, a strictly
smaller team because the distinguished worker is still present.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x : Disk P A V S} {b : ℕ}

def Fewer (W : Scene P A V S) (M : Protocol P A V S D) :=
  ∀ R : Scene P A V S, R.Good M → R.probe = ∅ → R.slots = W.slots →
    R.team.card < W.team.card → ∀ d, d + R.slots.card ≤ R.team.card → R.Vanish M d

def Cleared (W : Scene P A V S) (M : Protocol P A V S D) (b : ℕ) :=
  Move (Disk.bd W.team) (W.Within M b (fun x => W.Match M x ∧ W.Inside x))
    (W.Level M (b+1)) (W.Dead M)

def Erasure (M : Protocol P A V S D) :=
  ∀ W : Scene P A V S, W.Good M → W.slots.Nonempty → W.probe.Nonempty →
    W.Fewer M → ∀ b, W.Cleared M b

theorem clear_focus (g : W.Good M) (he : W.extra = W.slots)
    (hb : b + W.slots.card ≤ W.team.card) (sm : W.Smaller M)
    (c : W.Cleared M b) : W.Vanish M b := by
  apply finish g (reduce g hb sm)
  intro z hz hd
  refine c z (hz.mono ?_) hd
  intro x hx
  refine ⟨hx.1,hx.2,?_⟩
  intro i hi u hu
  exact (hx.1.1.valid _ hi _ hu).2.2.2.1.elim id fun h => he ▸ h.2

theorem clear_core (g : W.Good M) (hb : b + W.slots.card < W.team.card)
    (sm : W.Smaller M) (c : W.Cleared M b)
    (sub : ∀ R : Scene P A V S, R.Good M → R.probe = ∅ → R.slots = W.slots →
      R.team.card < W.team.card → ∀ d, d + R.slots.card < R.team.card → R.Core M d) :
    W.Core M b := by
  intro z hz hd
  obtain ⟨v,hv,hv'⟩ := remove_far g hb sub z hz (hd.mono fun _ h => .inl h)
  let a := z + bind v (Disk.bd W.team)
  have ha : On (W.Matched M b) a := hz.add
    (hv.subst fun _ h => Disk.bd_on fun _ hc => ⟨h.1.cut g hc,h.2.cut hc⟩)
  have he : On (W.Dead M) (bind a (Disk.bd W.team)) := by
    unfold a
    rw [Level.boundary (hv.mono fun _ h => h.1)]
    exact hd
  have hk : On (W.Dead M) (keep (W.Dead M) a) := (ha.kept _).mono fun _ h => h.2
  have hu : On (W.Within M b (fun x => W.Match M x ∧ W.Inside x))
      (a + keep (W.Dead M) a) :=
    ((ha.both hv').rest _).mono fun _ h => ⟨h.1.1.1,h.1.1.2,h.1.2.resolve_left h.2⟩
  obtain ⟨w,hw,hw'⟩ := c _ hu (he.add (hk.subst fun _ h => dead_bd h))
  have red := reduce (b := b+1) g (by omega) sm
  refine red.core g hz ⟨v+w,(hv.mono fun _ h => h.1).add hw,?_⟩
  rw [add_bind,← add_assoc]
  have H := hw'.add hk
  rw [add_assoc a,add_assoc a,add_right_comm _ (bind w _),cancel,zero_add] at H
  exact H

variable [Fintype A]

theorem ordinary (er : Erasure M) (g : W.Good M) (ho : W.probe = ∅)
    (hc : W.slots.Nonempty) (sm : W.Smaller M) (f : W.Fewer M)
    (hb : b + W.slots.card ≤ W.team.card) : W.Vanish M b := by
  have hpos := card_pos.mpr hc
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < W.team.card by omega)
  apply distinguish g ho hp hb f
  intro r gr
  exact clear_focus gr rfl hb sm (er _ gr hc (singleton_nonempty p) f b)

private structure Claims (W : Scene P A V S) (M : Protocol P A V S D) : Prop where
  vanish : W.probe = ∅ → ∀ b, b + W.slots.card ≤ W.team.card → W.Vanish M b
  core : ∀ b, b + W.slots.card < W.team.card → W.Core M b

private theorem fixed_bank (er : Erasure M) (g : W.Good M) (hc : W.slots.Nonempty)
    (sm : W.Smaller M) : Claims W M := by
  induction ht : W.team.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    have prev (R : Scene P A V S) (gr : R.Good M) (hs : R.slots = W.slots)
        (lt : R.team.card < W.team.card) : Claims R M := by
      have sr : R.Smaller M := by
        intro L gl hl
        rw [hs] at hl
        exact sm _ gl hl
      exact ih _ (lt.trans_eq ht) gr (hs.symm ▸ hc) sr rfl
    have f : W.Fewer M := fun R gr hr hs lt => (prev R gr hs lt).vanish hr
    refine ⟨fun ho _ => ordinary er g ho hc sm f,?_⟩
    intro d hd
    rcases W.probe.eq_empty_or_nonempty with ho | hp
    · exact (ordinary er g ho hc sm f hd.le).core (reduce g (by omega) sm) g
    exact clear_core g hd sm (er _ g hc hp f d) fun R gr _ hs lt => (prev R gr hs lt).core

theorem all_core (er : Erasure M) (g : W.Good M)
    (hb : b + W.slots.card < W.team.card) : W.Core M b := by
  induction ht : W.slots.card using Nat.strong_induction_on generalizing W b with
  | h n ih =>
    rcases W.slots.eq_empty_or_nonempty with he | hc
    · exact empty_core g he (by omega)
    have sm : W.Smaller M := fun R gr hr _ hd => ih _ (hr.trans_eq ht) gr hd rfl
    exact (fixed_bank er g hc sm).core _ hb

/-- Relative acyclicity up to and including the register threshold. -/
theorem acyclic (er : Erasure M) (g : W.Good M) (ho : W.probe = ∅)
    (hc : W.slots.Nonempty) (hb : b + W.slots.card ≤ W.team.card) : W.Vanish M b :=
  (fixed_bank er g hc (fun _ gr _ _ hd => all_core er gr hd)).vanish ho b hb

end TruthMines.Results.SetAgreement.Space.Scene
