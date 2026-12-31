module

public import TruthMines.Results.SetAgreement.Space.Layers

/-!
# Relative chains and the matched subcomplex

A reduction can be applied either to a cycle or to a primitive whose
boundary already lies in the prescribed subcomplex. In the latter use
we need the reduction one dimension higher.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x : Disk P A V S} {b : ℕ}

theorem dead_bd (h : W.Dead M x) : On (W.Dead M) (Disk.bd W.team x) :=
  Disk.bd_on fun _ ha => h.cut ha

theorem Level.after {z w : Ch (Disk P A V S)} (g : W.Good M)
    (hz : On (W.Level M b) z) (hw : On (W.Level M (b+1)) w) :
    On (W.Level M b) (z + bind w (Disk.bd W.team)) :=
  hz.add (hw.subst fun _ h => Level.bd g h)

theorem Level.boundary {z w : Ch (Disk P A V S)}
    (hw : On (W.Level M (b+1)) w) :
    bind (z + bind w (Disk.bd W.team)) (Disk.bd W.team) = bind z (Disk.bd W.team) := by
  rw [add_bind,bind_bind,hw.vanish (fun _ h => h.1.square),add_zero]

theorem finish {Q : Disk P A V S → Prop} (g : W.Good M)
    (move : Move (Disk.bd W.team) (W.Level M b) (W.Level M (b+1))
      (fun x => W.Dead M x ∨ Q x))
    (kill : Move (Disk.bd W.team) (W.Within M b Q) (W.Level M (b+1)) (W.Dead M)) :
    W.Vanish M b := by
  intro z hz hd
  obtain ⟨w,hw,hw'⟩ := move z hz (hd.mono fun _ h => .inl h)
  let a := z + bind w (Disk.bd W.team)
  let v := a + keep (W.Dead M) a
  have ha := (Level.after g hz hw).both hw'
  have hv : On (W.Within M b Q) v :=
    (ha.rest (W.Dead M)).mono fun _ h => ⟨h.1.1,h.1.2.resolve_left h.2⟩
  have hk : On (W.Dead M) (keep (W.Dead M) a) := (ha.kept _).mono fun _ h => h.2
  have hb : On (W.Dead M) (bind v (Disk.bd W.team)) := by
    unfold v a
    rw [add_bind,Level.boundary hw]
    exact hd.add (hk.subst fun _ h => dead_bd h)
  obtain ⟨u,hu,hu'⟩ := kill v hv hb
  refine ⟨w+u,hw.add hu,?_⟩
  rw [add_bind,← add_assoc]
  have hh := hu'.add hk
  unfold v at hh
  rw [add_assoc a,add_assoc a,add_right_comm _ (bind u _),cancel,zero_add] at hh
  exact hh

theorem Reduce.core (red : W.Reduce M (b+1)) (g : W.Good M) {z : Ch (Disk P A V S)}
    (hz : On (W.Matched M b) z)
    (sol : ∃ w, On (W.Level M (b+1)) w ∧ On (W.Dead M) (z + bind w (Disk.bd W.team))) :
    ∃ w, On (W.Matched M (b+1)) w ∧ On (W.Dead M) (z + bind w (Disk.bd W.team)) := by
  obtain ⟨w,hw,hw'⟩ := sol
  have hd : On (fun x => W.Dead M x ∨ W.Match M x) (bind w (Disk.bd W.team)) := by
    apply On.elim (hz.mono fun _ h => .inr h.2)
    exact hw'.mono fun _ h => .inl h
  obtain ⟨u,hu,hu'⟩ := red w hw hd
  let a := w + bind u (Disk.bd W.team)
  have ha := (Level.after g hw hu).both hu'
  have hk : On (W.Dead M) (keep (W.Dead M) a) := (ha.kept _).mono fun _ h => h.2
  refine ⟨a + keep (W.Dead M) a,(ha.rest (W.Dead M)).mono fun _ h =>
    ⟨h.1.1,h.1.2.resolve_left h.2⟩,?_⟩
  rw [add_bind,← add_assoc,show bind a (Disk.bd W.team) = _ from Level.boundary hu]
  exact hw'.add (hk.subst fun _ h => dead_bd h)

theorem Vanish.core (v : W.Vanish M b) (red : W.Reduce M (b+1)) (g : W.Good M) :
    W.Core M b := fun z hz hd => red.core g hz (v z (hz.mono fun _ h => h.1) hd)

end TruthMines.Results.SetAgreement.Space.Scene
