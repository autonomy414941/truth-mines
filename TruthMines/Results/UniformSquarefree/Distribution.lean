module

public import TruthMines.Results.UniformSquarefree.Finite
public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors

/-! # Uniform power-free distribution in short intervals -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

/-- Absolute discrepancy, with all moduli and all polynomial heights allowed.
The multiplicative constant depends only on the degree bound, k and ε. -/
theorem power_distribution (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]) (N : ℕ) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 0 < N → (N : ℝ) ≤ H →
      Summable (discrepancy f k N) ∧
        ∑' m, discrepancy f k N m ≤ C * (N : ℝ)^(1/(k : ℝ)) * H^ε := by
  obtain ⟨A,hA,h⟩ := finite_bound d hk he
  refine ⟨A * 2^ε,by positivity,?_⟩
  intro f N H hd hf hb hn hH
  have hp := (Nat.cast_pos (α := ℝ) |>.mpr hn).trans_le hH
  have hi : Input f d N (2*H) :=
    ⟨hd,hf.squarefree,fun i => (hb i).trans (by linarith),hn,by linarith⟩
  have hu (s : Finset ℕ) : ∑ m ∈ s, discrepancy f k N m ≤ A * 2^ε * window k N * H^ε := by
    have hz : discrepancy f k N 0 = 0 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact discrepancy_zero f N l
    have hs : ∑ m ∈ s, discrepancy f k N m = errors f k N (s.erase 0) := by
      by_cases h0 : 0 ∈ s
      · rw [← sum_erase_add _ _ h0,hz,add_zero]; rfl
      · rw [erase_eq_of_notMem h0]; rfl
    rw [hs]
    refine (h hi _ (fun m hm => Nat.pos_of_ne_zero (mem_erase.mp hm).1)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact le_of_eq (by ring)
  have hn' : (0 : ℕ → ℝ) ≤ discrepancy f k N := fun _ => abs_nonneg _
  exact ⟨summable_of_sum_le hn' hu,Real.tsum_le_of_sum_le hn' hu⟩

/-- Uniform error for the Euler product count. No local hypothesis. -/
theorem power_free (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]) (N : ℕ) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 0 < N → (N : ℝ) ≤ H →
      |(count f k N : ℝ) - N * density f k| ≤ C * (N : ℝ)^(1/(k : ℝ)) * H^ε := by
  obtain ⟨C,hC,h⟩ := UniformSquarefree.power_distribution d hk he
  refine ⟨C,hC,?_⟩
  intro f N H hd hf hb hn hH
  obtain ⟨hs,hu⟩ := h f N H hd hf hb hn hH
  exact (error_le_total (frequencies (F := f) hf hk) hs).trans hu

end UniformSquarefree
