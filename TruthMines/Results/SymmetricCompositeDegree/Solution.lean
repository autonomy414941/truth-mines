module

public import TruthMines.Results.SymmetricCompositeDegree.Statement
import TruthMines.Results.SymmetricCompositeDegree.BaseQDegree

/-!
# Headline Solution for `TruthMines.Results.SymmetricCompositeDegree`

Proves `symmetric_composite_degree_lower : Claim.symmetric_composite_degree_lower` by combining:
1. degree-preserving reduction of a `moduloDegree m f`-attaining polynomial over `ℤ/mℤ` to prime
   divisors `p ∣ m` and `q ∣ m` (`exists_representing_moduloDegree`, `exists_divisor_representing_le`);
2. the base-`q` period–degree bound `n ≤ 2 * D ∨ (q - 1) * q^t ≤ q * D` (`base_prime_degree_or_period`);
3. the coprime-characteristic mixed period–degree bound `n + 2 ≤ D + q^t` (`period_degree_lower`).
-/

set_option autoImplicit false

namespace TruthMines.Results.SymmetricCompositeDegree

/-- Asymmetric composite-modulus polynomial degree lower bound for non-constant symmetric Boolean
functions. -/
public theorem symmetric_composite_degree_lower : Claim.symmetric_composite_degree_lower := by
  intro n m p q f _hm hp hq hpq hpm hqm hsym hnc
  obtain ⟨Pm, hPm, hPm_deg⟩ := exists_representing_moduloDegree m f
  set D : ℕ := moduloDegree m f
  obtain ⟨Pp, hPp, hPp_deg⟩ := exists_divisor_representing_le hpm hPm
  obtain ⟨Pq, hPq, hPq_deg⟩ := exists_divisor_representing_le hqm hPm
  have hPp_le : Pp.totalDegree ≤ D := hPm_deg ▸ hPp_deg
  have hPq_le : Pq.totalDegree ≤ D := hPm_deg ▸ hPq_deg
  obtain ⟨_hn, hncF⟩ := exists_weightProfile_ne hsym hnc
  have hfwd_q :
      ∀ k : ℕ, D < k → k ≤ n →
        fwdDiff k (fun u => boolVal q (weightProfile f u)) 0 = 0 := by
    intro k hDk hkn
    exact fwdDiff_weightProfile_eq_zero hsym hPq (Nat.lt_of_le_of_lt hPq_le hDk) (by omega)
  rcases base_prime_degree_or_period (D := D) hq hncF hfwd_q with hhalf | ⟨t, hper, hq_bound⟩
  · exact Or.inl hhalf
  · right
    have hfwd_p :
        ∀ r : ℕ, r + (D + 1) ≤ n →
          fwdDiff (D + 1) (fun u => boolVal p (weightProfile f u)) r = 0 := by
      intro r hr
      exact fwdDiff_weightProfile_eq_zero hsym hPp (Nat.lt_succ_of_le hPp_le) hr
    have hpd : n + 2 ≤ D + q ^ t :=
      period_degree_lower hp hq hpq hper hncF hfwd_p
    have hmul : (q - 1) * (n + 2) ≤ (q - 1) * D + (q - 1) * q ^ t := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (q - 1) hpd
    have hcomb : (q - 1) * D + (q - 1) * q ^ t ≤ (q - 1) * D + q * D :=
      Nat.add_le_add_left hq_bound ((q - 1) * D)
    have hfactor : (q - 1) * D + q * D = (2 * q - 1) * D := by
      have hq2 : 2 ≤ q := hq.two_le
      have hadd : (q - 1) + q = 2 * q - 1 := by omega
      rw [← Nat.add_mul, hadd]
    exact le_trans hmul (hfactor ▸ hcomb)

end TruthMines.Results.SymmetricCompositeDegree
