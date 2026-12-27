module

public import TruthMines.Results.UniformSquarefree.AffineDensity

/-! # Squarefree integers in short arithmetic progressions -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

/-- The error is a square root of the number of terms times an arbitrarily
small power of a common upper bound for the start, step and length. -/
theorem squarefree_progressions {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a q N : ℕ) (H : ℝ), 0 < q → a.Coprime q → 0 < N →
      (a : ℝ) ≤ H → (q : ℝ) ≤ H → (N : ℝ) ≤ H →
      |(#((range N).filter (fun n => Squarefree (a + q*n))) : ℝ) -
        N * (∏' p : Nat.Primes, if p.val ∣ q then (1 : ℝ) else 1 - 1 / (p.val : ℝ)^2)| ≤
        B * (N : ℝ)^(1/2 : ℝ) * H^ε := by
  obtain ⟨B,hB,h⟩ := UniformSquarefree.squarefree_values 1 he
  refine ⟨B,hB,?_⟩
  intro a q N H hq hc hN ha hq' hn
  have hs (n : ℕ) : Squarefree ((affine a q).eval (n : ℤ)) ↔ Squarefree (a + q*n) := by
    rw [← Int.squarefree_natAbs]
    change Squarefree (value (affine a q) n) ↔ _
    rw [value_affine]
  simpa only [hs, affine_density hc (by decide : 0 < 2)] using h (affine a q) N H (affine_degree a hq) (affine_simple a hq)
      (affine_bounded ha hq') hN hn

end UniformSquarefree
