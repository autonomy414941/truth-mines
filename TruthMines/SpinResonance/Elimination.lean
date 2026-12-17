module

public import TruthMines.SpinResonance.Transmission

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A chain of unit-ball vectors with the three-term Jacobi relation
at its interior sites. No condition on the action outside the segment. -/
structure Segment (H : F →ₗ[ℝ] F) (x : ℕ → F) (v : ℕ → ℝ) (n : ℕ) : Prop where
  size : ∀ i ≤ n+1, ‖x i‖ ≤ 1
  action : ∀ i < n, H (x (i+1)) = v i • x (i+1) - x i - x (i+2)

def reversePath (x : ℕ → F) (n : ℕ) (i : ℕ) := x (n + 1 - i)

variable {H : F →ₗ[ℝ] F} {x : ℕ → F} {v : ℕ → ℝ} {n : ℕ}

theorem Segment.reverse (S : Segment H x v n) :
    Segment H (reversePath x n) (backward v n) n where
  size i _ := S.size _ (by omega)
  action i hi := by
    simp only [reversePath, backward]
    have h := S.action (n-1-i) (by omega)
    rw [show n + 1 - (i+1) = n - 1 - i + 1 by omega,
      show n + 1 - i = n - 1 - i + 2 by omega,
      show n + 1 - (i+2) = n - 1 - i by omega, h, sub_right_comm]

theorem Segment.tail (S : Segment H x v (n+1)) :
    Segment H (fun i => x (i+1)) (fun i => v (i+1)) n where
  size i hi := S.size _ (by omega)
  action i hi := by simpa [Nat.add_assoc] using S.action (i+1) (by omega)

/-- Eliminating the interior exactly, modulo the range of the shifted
operator on a small ball. The size estimate is independent of the length. -/
theorem Segment.eliminate (S : Segment H x v n)
    {E : ℝ} (hE : E ≤ 2) (hv : ∀ i < n, 256 ≤ v i) :
    ∃ z : F, ‖z‖ ≤ 1/64 ∧ x 1 = shift v E n • x 0 +
      through v E n • x (n+1) + (E • LinearMap.id - H : F →ₗ[ℝ] F) z := by
  induction n generalizing x v with
  | zero =>
    exact ⟨0, by norm_num, by simp [shift, through]⟩
  | succ n ih =>
    let w := fun i => v (i+1)
    let L : F →ₗ[ℝ] F := E • LinearMap.id - H
    obtain ⟨z, hz, he⟩ := ih S.tail (fun i hi => hv (i+1) (by omega))
    change x 2 = shift w E n • x 1 + through w E n • x (n+1+1) + L z at he
    have hden : 1 ≤ v 0 - E - shift w E n := by
      linarith [(shift_range w E n).2, hv 0 (Nat.succ_pos _)]
    let a := shift v E (n+1)
    have ha : a * (v 0 - E - shift w E n) = 1 := by
      unfold a
      rw [shift, max_eq_right hden, inv_mul_cancel₀ (by linarith)]
    have key : (v 0 - E - shift w E n) • x 1 =
        x 0 + through w E n • x (n+1+1) + L (z - x 1) := by
      have hh : L (x 1) = E • x 1 - (v 0 • x 1 - x 0 - x 2) := by
        simp [L, S.action 0 (Nat.succ_pos n)]
      rw [map_sub, hh, he]
      module
    refine ⟨a • (z - x 1), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (shift_range _ _ _).1]
      apply le_trans (mul_le_mul (shift_small hE hv)
        ((norm_sub_le _ _).trans (add_le_add hz (S.size 1 (by omega)))) (norm_nonneg _) (by norm_num))
      norm_num
    · have h := congrArg (fun u => a • u) key
      rw [smul_smul, ha, one_smul, smul_add, smul_add, smul_smul, ← map_smul] at h
      rw [through]
      exact h

end TruthMines.SpinResonance
