module

public import TruthMines.Results.TruncatedRank.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact G-stable rank of the k-fold product in K[x]/(x^(D+1)). -/

@[expose] public section


open Finset Module

namespace TruthMines.Results.TruncatedRank
noncomputable section


private theorem unit_bound (K : Type) [Field K] {m q r D : ℕ}
    (hm : 2 ≤ m) (he : 2*D = m*q+r) (hr : r < m) :
    stableRank K D (fun _ : Fin m => 1) = value m q r := by
  obtain ⟨hl,_,_,hp,ht⟩ := value_properties hm he hr
  have hn : 0 ≤ value m q r := (by positivity : 0 ≤ (q+1 : ℝ)).trans hl
  have hm' : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  let α : Fin m → ℝ := fun _ => 1
  have hα (i : Fin m) : 0 ≤ α i := zero_le_one
  have hlow : value m q r ≤ stableRank K D α :=
    (weighted_rank_iff_proof K hm' hα hn).mpr (unit_threshold hm he hr)
  have hc := (weighted_rank_iff_proof K hm' hα (hn.trans hlow)).mp le_rfl
  have hq : q ≤ D := by
    have := Nat.mul_le_mul_right q hm
    omega
  have hub := hc.2 (fun _ => q+1) (fun _ => Nat.succ_le_succ hq)
  simp only [α,Nat.cast_succ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul] at hub
  refine le_antisymm ?_ hlow
  change stableRank K D α ≤ _
  apply le_of_mul_le_mul_right _ hp
  linarith only [hub,ht]

/-- Equality in Chang–Gesmundo–Zuiddam, Theorem 3.5. Here d = D+1,
the number of tensor legs is k+1, and all basis choices are allowed. -/
theorem truncated_exact_proof (K : Type) [Field K] (k D : ℕ) (hk : 0 < k) :
    stableRank K D (fun _ : Fin (k+1) => 1) =
      value (k+1) (2*D / (k+1)) (2*D % (k+1)) := by
  exact unit_bound K (by omega) (Nat.div_add_mod _ _).symm (Nat.mod_lt _ (by omega))

end
end TruthMines.Results.TruncatedRank
