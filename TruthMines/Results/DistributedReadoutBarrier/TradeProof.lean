module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.TradeAngles
public import TruthMines.Results.DistributedReadoutBarrier.OptimalProof
public import TruthMines.Results.DistributedReadoutBarrier.CornerProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The upper and lower values coincide for every length and both positive strength bounds. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Corner

public theorem angles_exist_verified : Claim.angles_exist := by
  intro n A B ha hb
  obtain ⟨p,q,r⟩ := Trade.roots ha hb
  obtain ⟨x,hx,s,hs,hs',he,hl⟩ := Trade.solve n r
  obtain ⟨θ,φ,ψ,G,h⟩ := Trade.construct r hx hs hs' he hl
  exact ⟨x,θ,φ,ψ,G,h,r.threshold hx⟩

public theorem trade_verified : Claim.trade := by
  intro n A B ha hb
  obtain ⟨x,θ,φ,ψ,G,h,hs⟩ := angles_exist_verified n A B ha hb
  obtain ⟨he,hr,hn⟩ := optimal_corner_verified n A B x θ φ ψ G h
  refine ⟨x,θ,φ,ψ,G,h,hr,fun hB => hn (hs hB),fun α _ _ S hm => ?_⟩
  obtain ⟨U,hu⟩ := corner_verified _ A B x θ φ ψ he α S hm
  exact ⟨U,fun C D X hw hc hf hx hk => hu C D X hw hc hf hx (Or.inr hk)⟩
end
end TruthMines.Results.DistributedReadoutBarrier
