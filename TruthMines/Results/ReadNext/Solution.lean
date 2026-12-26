module

public import TruthMines.Results.ReadNext.Statement
import TruthMines.Results.ReadNext.Power

/-!
# Solutions for the exact set agreement power of write-and-read-next objects
-/

namespace TruthMines.Results.ReadNext

/-- Exact agreement threshold on an arbitrary directed graph of girth d. -/
public theorem sharp : Claim.sharp := by
  intro P A D E d k _ _ _ h many
  obtain ⟨C⟩ := h.attained
  have enough := upper P D C h.length (k := k)
  exact ⟨⟨necessary h many, fun b => (enough b).up⟩,
    ⟨fun f => necessary h many f.up, enough⟩⟩

/-- For unrestricted WRN_d and SRN_d the kth set agreement number is
k + ⌊k/(d−1)⌋. -/
public theorem power : Claim.power := by
  intro P D d k _ _ _ hd many
  have eq : Fintype.card P ≤ k + k / (d - 1) ↔
      Fintype.card P - Fintype.card P / d ≤ k := by
    rw [← round_down hd, ← Nat.sub_le_iff_le_add',
      Nat.le_div_iff_mul_le (show 0 < d - 1 by omega), Nat.sub_mul, Nat.mul_sub k, Nat.mul_one]
    have := Nat.le_mul_of_pos_right k (show 0 < d by omega)
    omega
  rw [eq]
  exact sharp (next_girth hd) many

end TruthMines.Results.ReadNext
