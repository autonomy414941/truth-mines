module

public import TruthMines.Results.SetAgreement.Space.Advance
public import TruthMines.Results.SetAgreement.Space.Induction

/-!
# Passing a matched cycle to a fully marked cycle

A projection of a marked chain forgets all the marks. We seek a
primitive of the projection, so after the final stage there is no
requirement that the primitive itself can be marked.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x : Marked P A V S}
  {p : P} {L : Finset P} {b : ℕ}

def Terminal (W : Scene P A V S) (M : Protocol P A V S D) (x : Marked P A V S) :=
  W.Dead M x.disk

def Fill (W : Scene P A V S) (M : Protocol P A V S D) (L : Finset P) (b : ℕ) : Prop :=
  ∀ z, On (At W M L b) z → On (Terminal W M) (bind z (bd W.team)) →
    ∃ w, On (W.Level M (b+1)) w ∧ On (W.Dead M) (bind z forget + bind w (Disk.bd W.team))

theorem terminal_bd (h : Terminal W M x) : On (Terminal W M) (bd W.team x) :=
  bd_on fun _ ha => Scene.Dead.cut h ha

theorem Fill.before (g : W.Good M) (hp : p ∉ L) (h : Fill W M (insert p L) b) :
    Fill W M L b := by
  intro z hz hd
  obtain ⟨v,hv,hv'⟩ := advance g hp z hz (hd.mono fun _ he => .inl he)
  let a := z + bind v (bd W.team)
  have ha : On (Degree W M b) a :=
    (hz.mono fun _ e => ⟨e.1.fit,e.2⟩).add
      (hv.subst fun _ he => bd_on fun _ hc => Scene.Level.cut he g hc)
  have he : On (Terminal W M) (bind a (bd W.team)) := by
    unfold a
    rw [add_bind,bind_bind,hv.vanish (fun _ h => bd_bd h.1),add_zero]
    exact hd
  have hk : On (Terminal W M) (keep (Terminal W M) a) := (ha.kept _).mono fun _ e => e.2
  have hu : On (At W M (insert p L) b) (a + keep (Terminal W M) a) :=
    ((ha.both hv').rest _).mono fun _ e => ⟨e.1.2.resolve_left e.2,e.1.1.2⟩
  obtain ⟨w,hw,hw'⟩ := h _ hu (he.add (hk.subst fun _ h => terminal_bd h))
  have hk' : On (W.Dead M) (bind (keep (Terminal W M) a) forget) :=
    hk.subst fun _ h => .atom h
  have hs : bind (bind v (bd W.team)) forget = bind (bind v forget) (Disk.bd W.team) :=
    hv.cong fun y _ => bd_forget _ y
  refine ⟨bind v forget + w,(hv.subst (F := forget) (R := W.Level M (b+1)) fun _ he => .atom he).add hw,?_⟩
  rw [add_bind,← add_assoc,← hs,← add_bind]
  rw [add_bind,add_right_comm] at hw'
  exact hk'.elim hw'.symm

theorem Fill.all (g : W.Good M) (h : Fill W M W.team b) : Fill W M ∅ b := by
  suffices ∀ L, Fill W M L b → Fill W M ∅ b from this _ h
  intro K
  induction K using Finset.induction_on with
  | empty => exact id
  | @insert j K hj ih => exact fun hh => ih (hh.before g hj)

theorem Fill.cleared (g : W.Good M) (h : Fill W M W.team b) : W.Cleared M b := by
  intro z hz hd
  let F (d : Disk P A V S) := pt (blank d)
  have hv : On (At W M ∅ b) (bind z F) := hz.subst fun _ he => .atom (start he)
  have hb : On (Terminal W M) (bind (bind z F) (bd W.team)) := by
    rw [bind_bind,hz.cong (F := fun x => bind (F x) (bd W.team)) (G := fun y => bind (Disk.bd W.team y) F) (fun _ _ => bd_blank ..),
      ← bind_bind]
    exact hd.subst fun _ he => .atom he
  exact h.all g _ hv hb

end TruthMines.Results.SetAgreement.Space.Marked
