module

public import TruthMines.Results.UniformSquarefree.Balance

/-! # Uniform bound on the first input giving a power-free value -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

/-- The first k-free value occurs at an input subpolynomial in the height.
Admissibility here means that no single p^k divides every value. -/
theorem first_power_free (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℤ[X]) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 1 ≤ H →
      (∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val^k ∣ value f n) →
      ∃ n : ℕ, (n : ℝ) ≤ B * H^ε ∧ Free k (value f n) := by
  obtain ⟨B,hB,h⟩ := empty_range d hk he
  refine ⟨B,hB,?_⟩
  intro f H hd hf hb hH ha
  have hp := zero_lt_one.trans_le hH
  let N := ⌊B * H^ε⌋₊+1
  have hn : count f k N ≠ 0 := by
    intro hz
    have hu := h f H hd hf hb hH ha N (Nat.succ_pos _) hz
    rw [show N = ⌊B * H^ε⌋₊+1 by rfl,Nat.cast_succ] at hu
    exact (Nat.lt_floor_add_one _).not_ge hu
  obtain ⟨n,hf'⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hn',hs⟩ := mem_filter.mp hf'
  exact ⟨n,(Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hn'))).trans
    (Nat.floor_le (by positivity)),hs⟩

/-- Uniform in degree-bounded integral polynomials with the displayed height bound. -/
theorem squarefree_values (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]) (N : ℕ) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 0 < N → (N : ℝ) ≤ H →
      |(#((range N).filter (fun n : ℕ => Squarefree (f.eval (n : ℤ)))) : ℝ) - N * density f 2| ≤
        C * (N : ℝ)^(1/2 : ℝ) * H^ε := by
  simpa only [TruthMines.Core.NumberTheory.PowerFree.count, free_two, TruthMines.Core.NumberTheory.PowerFree.value, Int.squarefree_natAbs, Nat.cast_ofNat] using
    UniformSquarefree.power_free d (le_refl 2) he

end UniformSquarefree
