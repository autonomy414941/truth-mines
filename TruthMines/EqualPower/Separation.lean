module

public import TruthMines.EqualPower.Valence
public import TruthMines.EqualPower.Numbers

/-!
# Equal set agreement powers do not imply implementability
-/

@[expose] public section

namespace TruthMines.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

namespace Library

variable {I K V S : Type} {M : Library I K V S} {x : Scene I K V S}
  {l : List Role} {n : ℕ} {d e : Letter}

/-- Univalence follows by induction on the remaining active steps.
Every two successor states have at least one common possible answer. -/
theorem unique (hl : M.Linearizable) (hf : M.machine.Depth x n)
    (u : M.Legal l) (f : x = M.play l) (v : M.Possible x d) (w : M.Possible x e) : d = e := by
  induction n using Nat.strong_induction_on generalizing l x d e with
  | h n ih =>
    cases v with
    | here h => exact (fixed hl w u f h).symm
    | @next _ _ p ep hp =>
      cases w with
      | here h => exact fixed hl (.next ep hp) u f h
      | @next _ _ q eq hq =>
        subst x
        obtain ⟨a,ha,hb⟩ := meet ep eq hf
        obtain ⟨m,hm,hm'⟩ := hf.next (M.active ep)
        obtain ⟨k,hk,hk'⟩ := hf.next (M.active eq)
        exact (ih m hm hm' (u.next ep) (M.snoc l p).symm hp ha).trans
          (ih k hk hk' (u.next eq) (M.snoc l q).symm hb hq)

/-- Even this test with three fixed client scripts cannot be implemented.
Wait-freedom is required on the machine with no scheduling restrictions.
Safety is needed only for the schedules in `Legal`. -/
theorem impossible (M : Library I K V S) (h : M.machine.WaitFree) : ¬M.Linearizable := by
  intro hl
  obtain ⟨n,hf⟩ := h.depth (fun _ => ())
  have left : M.Possible (M.play []) 0 :=
    solo hl .nil (p := a) (by decide) hf rfl (fun _ _ => ⟨rfl,rfl⟩)
  have right : M.Possible (M.play []) 1 :=
    solo hl .nil (p := b) (by decide) hf rfl (fun _ _ => ⟨rfl,rfl⟩)
  exact (by decide : (0 : Letter) ≠ 1) (unique hl hf .nil rfl left right)

end Library

/-- Two finite total deterministic types without ports. Both have
set agreement numbers 1, ∞, ∞, …, yet no wait-free library built from
the first and registers can linearize the second, even for this client. -/
theorem separation : Profile device ∧ Profile product ∧
    ∀ (I K V S : Type) (M : Library I K V S), M.machine.WaitFree → ¬M.Linearizable :=
  ⟨profiles.1,profiles.2,fun _ _ _ _ M => M.impossible⟩

end TruthMines.EqualPower.Client
