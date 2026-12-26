module

public import TruthMines.Results.SubConsensus.Statement
import TruthMines.Results.SubConsensus.Power

/-!
# Solution for a fixed finite type of consensus number one and infinite two-set agreement number
-/

namespace TruthMines.Results.SubConsensus

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

public theorem power : Claim.power := by
  have h := Reduce.solves (P := Unit) (D := Bool)
  refine ⟨⟨inferInstanceAs (Finite State),inferInstanceAs (Finite Op),
    inferInstanceAs (Finite Letter)⟩,⟨⟨h.live,h.valid,?_⟩,h.ordinary⟩,?_,fun _ _ _ _ => Reduce.solves⟩
  · intro u l p q d e hd he
    obtain ⟨i,hi⟩ := h.valid u l p d hd
    obtain ⟨j,hj⟩ := h.valid u l q e he
    rw [← hi,← hj,Subsingleton.elim i j]
  · intro P _ _ I K V S M hs
    obtain ⟨n,hn⟩ := hs.compile
    exact impossible _ hn

end TruthMines.Results.SubConsensus
