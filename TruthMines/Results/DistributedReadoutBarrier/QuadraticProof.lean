module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.PhaseGraph
public import TruthMines.Results.DistributedReadoutBarrier.OutgoingProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Arbitrary-completeness quadratic spectral obstruction on the whole physical space. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open SymmetricEnergy

public theorem quadratic_programs_verified : Claim.quadratic_programs := by
  intro α _ _ q r m H ends hq hg p hp hm
  have hc := total q hg.1 hp hm
  norm_num at hc
  exact ⟨hc,SymmetricEnergy.both hg hq hp⟩

public theorem quadratic_outgoing_verified : Claim.quadratic_outgoing := by
  intro α _ _ q r m H ends hq hc hs
  apply quadratic_programs_verified α q r m H ends hq
  refine ⟨hc,?_⟩
  intro j hj
  obtain ⟨β,fb,db,M,E,he,ht⟩ := hs j hj
  exact ⟨β,fb,db,M,E,Frame.cross he,ht⟩

open ParityCycle

public theorem quadratic_paths_verified : Claim.quadratic_paths := by
  intro n l m q _ hn hq α _ _ F ends h p hp hm
  let H j := F (stage n l j)
  have hs (j : ℕ) (hj : j < n) : outgoing q j (H j) (H (j+1)) ends := by
    obtain ⟨b,h1,h2,h3⟩ := stage_change (show l ≤ n by omega) hj
    exact h.2 _ _ ⟨j,hj⟩ b h1 h2 h3
  have hc (i : Fin m) : (ends i).card ≤ 2 := (h.1 i).trans (by decide)
  have hv := (quadratic_outgoing_verified α q n m H ends hq hc hs p hp hm).2
  simp only [H,ParityCycle.first,ParityCycle.last] at hv
  have he := total q h.1 hp hm
  rw [Nat.cast_one,one_mul] at he
  exact ⟨he,hv⟩

end
end TruthMines.Results.DistributedReadoutBarrier
