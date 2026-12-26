module

public import TruthMines.Results.RelativeLehmer.Average
public import TruthMines.Results.RelativeLehmer.Descent

/-!
# The family of height estimates before optimizing the layer count

Pass to an orbit without power collisions. Both sides of the comparison
move in the required directions under relative norm descent.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real Finset

theorem layer_estimate (p : Nat.Primes) {x : A} (hx : Nontorsion x) {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)^2-1)/3 * log p.val - 1 - log (relativeDegree p x * (m:ℝ)+1) ≤
      2 * (∑ i ∈ range m, (p.val:ℝ)^i) * (relativeDegree p x * height x) := by
  induction hd : relativeDegree p x using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases hs : Separated p x
    · rw [← hd]
      exact comparison hx hs hm
    obtain ⟨b,hb,hlt,hle⟩ := descend hx hs
    rw [hd] at hlt hle
    have hu := ih _ hlt hb rfl
    have hlo := log_le_log (show (0:ℝ) < relativeDegree p b * (m:ℝ)+1 by positivity)
      (show relativeDegree p b * (m:ℝ)+1 ≤ d * (m:ℝ)+1 by gcongr)
    exact (sub_le_sub_left hlo _).trans (hu.trans (mul_le_mul_of_nonneg_left hle (by positivity)))

end TruthMines.Results.RelativeLehmer
