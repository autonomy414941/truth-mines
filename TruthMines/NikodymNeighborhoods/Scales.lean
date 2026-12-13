module

public import TruthMines.NikodymNeighborhoods.Basic

/-!
# Dyadic radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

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

end TruthMines.NikodymNeighborhoods
