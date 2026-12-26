module

public import TruthMines.Results.RecoveringLower.Statement
import TruthMines.Results.RecoveringLower.Selection
import TruthMines.Results.RecoveringLower.Encoding

/-!
# A binary rate of 0.25215 for recovering sets
-/

noncomputable section

namespace TruthMines.Results.RecoveringLower

open Finset Real
open scoped Classical BigOperators
open TruthMines.RecoveringLower TruthMines.RecoveringSets

/-- For every sufficiently large ground set there is a recovering family
of size at least 2^(0.25215 n). The powers express the inequality exactly. -/
public theorem recovering_lower : Claim.recovering_lower := by
  intro n hn
  let m := n / 200000
  have hm : 101000 ≤ m := by unfold m; omega
  have hi : Fintype.card (Site (31040*m) (137920*m)) ≤ Fintype.card (Fin n) := by
    simp only [Site,Fintype.card_sum,Fintype.card_fin]
    unfold m
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hi
  obtain ⟨S,hs,hf,hc⟩ := select hm
  refine ⟨S.image (encode f),encoded_recovering f hs hf,?_⟩
  rw [card_image_of_injective _ (encode_injective f)]
  calc
    _ ≤ 2^((50430*m+50430)*20000) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold m
      omega
    _ = (2^(50430*m+50430))^20000 := pow_mul _ _ _
    _ ≤ S.card^20000 := pow_le_pow_left₀ (Nat.zero_le _) hc 20000

end TruthMines.Results.RecoveringLower
