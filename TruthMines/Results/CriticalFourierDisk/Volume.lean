module

public import TruthMines.Results.WeightedFourier.Band
public import TruthMines.Results.FourierCritical.Char

/-!
# Fitting disjoint cells into the unit ball
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

def side (d N : ℕ) := (16 * (N:ℝ) ^ (d:ℝ)⁻¹)⁻¹

variable {d N : ℕ} [NeZero d]

omit [NeZero d] in
lemma side_pos (d : ℕ) (hN : 0 < N) : 0 < side d N := by
  unfold side
  positivity

omit [NeZero d] in
lemma side_le (d : ℕ) (hN : 0 < N) : side d N ≤ 1/16 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [side,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hn (by positivity)))

lemma volume_identity (d : ℕ) [NeZero d] (hN : 0 < N) :
    (N:ℝ) * side d N ^ d = (1/16:ℝ)^d := by
  have hn : 0 < (N:ℝ) := by positivity
  rw [side,inv_pow,mul_pow,Real.rpow_inv_natCast_pow hn.le (NeZero.ne d),div_pow,one_pow]
  field_simp

lemma uncovered {k : ℕ} (hN : 0 < N) (hk : k ≤ N) (c : ℕ → Space d) :
    ∃ x : Space d, ‖x‖ < 1/2 ∧ ∀ j < k, 4 * side d N ≤ dist x (c j) := by
  have hL := side_pos d hN
  let A := fun j => ball (c j) (4 * side d N)
  have hfin : volume (⋃ j ∈ range k, A j) ≠ ∞ :=
    (measure_biUnion_lt_top (range k).finite_toSet fun _ _ => measure_ball_lt_top).ne
  by_contra! h
  have hs : ball (0:Space d) (1/2) ⊆ ⋃ j ∈ range k, A j := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := h x (mem_ball_zero_iff.mp hx)
    exact Set.mem_biUnion (mem_range.mpr hj) hxj
  have hv := (measureReal_mono hs hfin).trans (measureReal_biUnion_finset_le (range k) A)
  simp only [A,ball_real _ _ (by positivity : 0 < 4 * side d N),
    ball_real _ _ (by norm_num : (0:ℝ) < 1/2),finrank_euclideanSpace_fin,
    sum_const,card_range,nsmul_eq_mul] at hv
  rw [← mul_assoc] at hv
  have he := (le_of_mul_le_mul_right hv (unitVolume_pos _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ N) (by positivity))
  rw [mul_pow,mul_left_comm,volume_identity d hN,← mul_pow] at he
  exact (pow_lt_pow_left₀ (by norm_num : (4:ℝ)*(1/16) < 1/2)
    (by norm_num) (NeZero.ne d)).not_ge he

end Examples

end TruthMines.CriticalFourierDisk
