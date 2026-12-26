module

public import TruthMines.Results.EqualPower.Statement
import TruthMines.Results.EqualPower.Valence
import TruthMines.Results.EqualPower.Numbers

/-!
# Solution for equal set agreement power concealing inequivalent deterministic objects
-/

namespace TruthMines.Results.EqualPower

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Client Client.Role Client.Phase

private theorem unique {I K V S : Type} {M : Client.Library I K V S} {x : Client.Scene I K V S}
    {l : List Role} {n : ℕ} {d e : Letter}
    (hl : M.Linearizable) (hf : M.machine.Depth x n)
    (u : M.Legal l) (f : x = M.play l) (v : M.Possible x d) (w : M.Possible x e) : d = e := by
  induction n using Nat.strong_induction_on generalizing l x d e with
  | h n ih =>
    cases v with
    | here h => exact (M.fixed hl w u f h).symm
    | @next _ _ p ep hp =>
      cases w with
      | here h => exact M.fixed hl (.next ep hp) u f h
      | @next _ _ q eq hq =>
        subst x
        obtain ⟨a,ha,hb⟩ := M.meet ep eq hf
        obtain ⟨m,hm,hm'⟩ := hf.next (M.active ep)
        obtain ⟨k,hk,hk'⟩ := hf.next (M.active eq)
        exact (ih m hm hm' (u.next ep) (M.snoc l p).symm hp ha).trans
          (ih k hk hk' (u.next eq) (M.snoc l q).symm hb hq)

private theorem impossible {I K V S : Type} (M : Client.Library I K V S) (h : M.machine.WaitFree) :
    ¬M.Linearizable := by
  intro hl
  obtain ⟨n,hf⟩ := h.depth (fun _ => ())
  have left : M.Possible (M.play []) 0 :=
    M.solo hl .nil (p := a) (by decide) hf rfl (fun _ _ => ⟨rfl,rfl⟩)
  have right : M.Possible (M.play []) 1 :=
    M.solo hl .nil (p := b) (by decide) hf rfl (fun _ _ => ⟨rfl,rfl⟩)
  exact (by decide : (0 : Letter) ≠ 1) (unique hl hf .nil rfl left right)

public theorem separation : Claim.separation :=
  ⟨profiles.1,profiles.2,fun _ _ _ _ M => impossible M⟩

end TruthMines.Results.EqualPower
