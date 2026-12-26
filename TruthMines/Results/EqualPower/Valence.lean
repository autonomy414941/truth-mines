module

public import TruthMines.Results.EqualPower.Coupled

/-!
# Every pair of allowed first steps has a common possible outcome
-/

@[expose] public section

namespace TruthMines.Results.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

namespace Library

variable {I K V S : Type} {M : Library I K V S} {x y : Scene I K V S} {p q : Role} {n : ℕ}
  {c d : Request Role device I K V}

def Remedies (m : Store I K V) (p : Role) (c : Request Role device I K V)
    (q : Role) (d : Request Role device I K V) :=
  Call.Wipes m p c q d ∨ Call.Wipes m q d p c ∨ Exchange m p c q d

theorem same_cell (m : Store I K V) (p q : Role) (i : I) (a b : Op) :
    Remedies m p (.use i a) q (.use i b) := by
  have sil (o : Op) : State.Silent o ∨ ∀ s, (device.run o s).1 = s := by
    cases o <;> first | exact .inl trivial | exact .inr (fun _ => rfl)
  rcases sil a with ha | ha
  case inr => exact .inl (by unfold Call.Wipes; rw [passive ha])
  rcases sil b with hb | hb
  case inr => exact .inr (.inl (by unfold Call.Wipes; rw [passive hb]))
  have h := pulse_race ha hb m p q i
  exact .inr (.inr ⟨h.left,h.right,.inr ⟨i,h.close⟩⟩)

theorem target (m : Store I K V) (hp : ∀ j v, c ≠ .post j v)
    (e : c.target = d.target) (hn : c.target ≠ none) (p q : Role) : Remedies m p c q d := by
  cases c with
  | read | write => exact (hn rfl).elim
  | post j v => exact (hp j v rfl).elim
  | use i a =>
    cases d with
    | read | write | post => simp [Call.target] at e
    | use j b =>
      have he : i = j := Sum.inr.inj (Option.some.inj e)
      subst j
      exact same_cell m p q i a b

theorem alternatives (m : Store I K V) (hp : ∀ j v, c ≠ .post j v)
    (p q : Role) : Remedies m p c q d := by
  rcases Call.classify m p c q d with w | w | ⟨u,v⟩ | ⟨_,_,e,hn⟩
  · exact .inl w
  · exact .inr (.inl w)
  · rcases Call.classify m q d p c with w | w | ⟨_,z⟩ | ⟨_,_,e,hn⟩
    · exact .inr (.inl w)
    · exact .inl w
    · exact .inr (.inr ⟨z.symm,v,.inl u⟩)
    · exact target m hp e.symm (by rw [← e]; exact hn) p q
  · exact target m hp e hn p q

theorem meet (ep : ready (board x) p) (eq : ready (board x) q)
    (hf : M.machine.Depth x n) : M.Meet (M.machine.step x p) (M.machine.step x q) := by
  by_cases ne : p = q
  · subst q
    obtain ⟨_,_,hf'⟩ := hf.next (M.active ep)
    obtain ⟨d,h⟩ := live hf'
    exact ⟨d,h,h⟩
  obtain ⟨c,f,hp,hc⟩ := M.can_step ep
  obtain ⟨d,g,hq,_⟩ := M.can_step eq
  rcases alternatives (d := d) x.mem hc p q with w | w | w
  · exact wipe ne ep eq hp hq w hf
  · exact (wipe (Ne.symm ne) eq ep hq hp w hf).swap
  · exact exchange ne ep eq hp hq w hf

end Library

end TruthMines.Results.EqualPower.Client
