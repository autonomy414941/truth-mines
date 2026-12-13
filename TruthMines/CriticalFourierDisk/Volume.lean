module

public import TruthMines.WeightedFourier.Band
public import TruthMines.FourierCritical.Char

/-!
# Fitting disjoint cells into the unit ball
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples FourierTransport.Sharp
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

omit [NeZero d] in
lemma room (S : Finset ℕ) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (h : ∑ i ∈ S, R i ^ d < (1/2:ℝ)^d) (c : ℕ → Space d) :
    ∃ x : Space d, ‖x‖ < 1/2 ∧ ∀ j ∈ S, R j ≤ dist x (c j) := by
  let A := fun j => ball (c j) (R j)
  have hfin : volume (⋃ j ∈ S, A j) ≠ ∞ :=
    (measure_biUnion_lt_top S.finite_toSet fun _ _ => measure_ball_lt_top).ne
  by_contra! h'
  have hs : ball (0:Space d) (1/2) ⊆ ⋃ j ∈ S, A j := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := h' x (mem_ball_zero_iff.mp hx)
    exact Set.mem_biUnion hj hxj
  have hv := (measureReal_mono hs hfin).trans (measureReal_biUnion_finset_le S A)
  simp only [A,ball_real _ _ (hR _),ball_real _ _ (by norm_num : (0:ℝ) < 1/2),
    finrank_euclideanSpace_fin,← Finset.sum_mul] at hv
  exact h.not_ge (le_of_mul_le_mul_right hv (unitVolume_pos _))

lemma uncovered {k : ℕ} (hN : 0 < N) (hk : k ≤ N) (c : ℕ → Space d) :
    ∃ x : Space d, ‖x‖ < 1/2 ∧ ∀ j < k, 4 * side d N ≤ dist x (c j) := by
  have hL := side_pos d hN
  have he : ∑ _j ∈ range k, (4 * side d N)^d < (1/2:ℝ)^d := by
    rw [sum_const,card_range,nsmul_eq_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk : (k:ℝ) ≤ N) (by positivity)) ?_
    rw [mul_pow,mul_left_comm,volume_identity d hN,← mul_pow]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (NeZero.ne d)
  simpa only [Finset.mem_range] using room (range k) (fun _ => 4 * side d N) (fun _ => by positivity) he c

end Examples

end TruthMines.CriticalFourierDisk
