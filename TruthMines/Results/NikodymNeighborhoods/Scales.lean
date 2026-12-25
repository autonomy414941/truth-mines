module

public import TruthMines.Results.NikodymNeighborhoods.Basic

/-!
# Dyadic radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

def dyad (i : ℕ) := ((2:ℝ)^i)⁻¹

@[simp] lemma dyad_zero : dyad 0 = 1 := by simp [dyad]

lemma dyad_pos (i : ℕ) : 0 < dyad i := by unfold dyad; positivity

lemma dyad_succ (i : ℕ) : dyad (i+1) = dyad i / 2 := by
  rw [dyad, dyad, pow_succ]
  field_simp

lemma dyad_add (i j : ℕ) : dyad (i+j) = dyad i * dyad j := by
  simp [dyad, pow_add, mul_comm]

lemma dyad_strict : StrictAnti dyad := strictAnti_nat_of_succ_lt fun i => by
  rw [dyad_succ]
  linarith [dyad_pos i]

lemma dyad_one (i : ℕ) : dyad i ≤ 1 := by
  simpa using dyad_strict.antitone (Nat.zero_le i)

theorem dyad_tendsto : Tendsto dyad atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall dyad_pos⟩
  exact (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).inv_tendsto_atTop

lemma log_dyad (n : ℕ) : log (1/dyad n) = n * log 2 := by
  simp [dyad, Real.log_pow]

lemma scale_bracket {r : ℕ → ℝ} (hm : StrictAnti r) (ht : Tendsto r atTop (𝓝[>] 0))
    (N : ℕ) {δ : ℝ} (hd : 0 < δ) (h : δ < r N) :
    ∃ n ≥ N, r (n+1) ≤ δ ∧ δ < r n := by
  have H := ((tendsto_nhdsWithin_iff.mp ht).1.eventually_le_const hd).exists
  have hu := Nat.find_spec H
  have hN : N < Nat.find H := by
    by_contra! hle
    exact h.not_ge ((hm.antitone hle).trans hu)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find H ≠ 0 by omega)
  rw [hn] at hu
  exact ⟨n,by omega,hu,lt_of_not_ge (Nat.find_min H (m := n) (by omega))⟩

end TruthMines.Results.NikodymNeighborhoods
