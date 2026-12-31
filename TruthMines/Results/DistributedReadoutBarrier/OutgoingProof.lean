module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.OutgoingCode
public import TruthMines.Results.DistributedReadoutBarrier.RootProof
public import TruthMines.Results.DistributedReadoutBarrier.RelayProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Physical comparison of programs that send their encoded data directly to other players. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


public theorem outgoing_verified : Claim.outgoing_programs := by
  intro α _ _ q r m H ends hq hc hs
  have hg : privateGraph q r H ends := by
    refine ⟨hc,?_⟩
    intro j hj
    obtain ⟨β,fb,db,M,E,he,ht⟩ := hs j hj
    exact ⟨β,fb,db,M,E,Frame.cross he,ht⟩
  obtain ⟨hδ,U,hl,hr,hv,hw⟩ := private_programs_verified α q r m H ends hq hg
  refine ⟨hδ,U,hl,hr,hv,?_⟩
  intro p hp hm
  refine ⟨hw p hp hm, ?_⟩
  intro hy hn
  have hpos : 0 < Real.sqrt 2 * Real.pi / q := by positivity
  apply FormNorm.unit_root hy hn hr hpos _ hp hm
  intro i
  apply FormNorm.crossed (hy i).1 (hn i).1 hpos
  intro v
  apply (hv i v).trans
  apply mul_le_mul_of_nonneg_right _ (vnorm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (show ((ends i).card : ℝ) ≤ 2 by exact_mod_cast hc i)
    (localError_nonneg q)).trans hδ

open ParityCycle

public theorem relay_amplifier_verified : Claim.relay_amplifier := by
  intro n l m D _ hn hm hd hdm hmd
  have he : l ≤ n := by omega
  refine ⟨executed he,zero_input l n,all_inputs he,?_,?_⟩
  · intro F r x z hr hz
    have ht := relay_verified n l m D hn hm (by omega) hdm hmd F
    exact (ht.2.2 r x z hr hz).2
  intro α _ _ k F ends h
  let H j := F (stage n l j)
  have hs (j : ℕ) (hj : j < n) : outgoing (D-1) j (H j) (H (j+1)) ends := by
    obtain ⟨b,h1,h2,h3⟩ := stage_change he hj
    exact h.2 _ _ ⟨j,hj⟩ b h1 h2 h3
  have hc (i : Fin k) : (ends i).card ≤ 2 := (h.1 i).trans (by decide)
  have hv := outgoing_verified α (D-1) n k H ends (by omega) hc hs
  simp only [H,ParityCycle.first,ParityCycle.last] at hv
  exact hv

end
end TruthMines.Results.DistributedReadoutBarrier
