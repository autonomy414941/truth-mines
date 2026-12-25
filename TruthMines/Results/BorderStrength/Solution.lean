module

public import TruthMines.Results.BorderStrength.Statement
import TruthMines.Results.BorderStrength.Exact
import TruthMines.Results.BorderStrength.Pencil

/-!
# Solutions for Explicit Quartics with a Gap Between Strength and Border Strength
-/

namespace TruthMines.Results.BorderStrength

open TruthMines.Core.Algebra.PolynomialStrength.Quartic

noncomputable section

public theorem gap : Claim.gap := by
  intro K _ _ k hk
  let e : (Fin k × Fin 4) ≃ Fin (k * 4) := finProdFinEquiv
  let v (j : Fin (size k)) := (j.val : K)
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hi : Fintype.card (Fin k × Fin 4) = 4 * k := by simp [mul_comm]
  have hd : Fintype.card (Fin k × Fin 4) + 4 * (Fintype.card (Fin k × Fin 4) - 1) ≤
      Fintype.card (Fin (size k)) + 3 := by rw [hi, Fintype.card_fin]; unfold size; omega
  have hw (j) : ∑ i, weights e v i j ≠ 0 := by
    let i := e.symm ⟨0, by omega⟩
    have hh : 0 < ∑ a, j.val ^ (e a).val := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, ?_⟩
      simp [i]
    have hn : ((∑ a, j.val ^ (e a).val : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    simpa [weights, v] using hn
  refine ⟨homogeneous _, (exact_strength _ (vandermonde e v hv) hw (by omega) hd).trans hi, ?_⟩
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  have hb := border (weights e v)
  rw [Fintype.card_fin] at hb
  exact hb

public theorem complex_quartic : Claim.complex_quartic :=
  ⟨by simp [Vars, size], gap ℂ 1 (by decide)⟩

end
end TruthMines.Results.BorderStrength
