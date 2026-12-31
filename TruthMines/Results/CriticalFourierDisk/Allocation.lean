module

public import TruthMines.Results.CriticalFourierDisk.Pitch

/-!
# Allocating probability mass to a logarithmic number of cells
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

def rate (q h : ℝ) := 1 + (q + 5*h)

def amount (q h D L : ℝ) (N : ℕ) := D * radius N ^ q / (24 * L^h)

variable {q h D : ℝ} {N : ℕ}

lemma rate_gt (hq : 0 < q) (hh : 0 < h) : 1 < rate q h := by unfold rate; linarith

lemma side_inv (d : ℕ) [NeZero d] (hN : 0 < N) : (side d N)⁻¹ ≤ radius N ^ 5 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hc : (N:ℝ) ^ (d:ℝ)⁻¹ ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (inv_le_one_of_one_le₀ hd)
  have he : (N:ℝ) ≤ radius N := by
    unfold radius
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hl : 16 ≤ radius N ^ 4 := by
    have hu := pow_le_pow_left₀ (radius_pos' 1).le (radius_mono hN) 4
    norm_num [radius] at hu ⊢
    exact hu
  rw [side,inv_inv,pow_succ]
  exact mul_le_mul hl (hc.trans he) (by positivity) (pow_nonneg (radius_pos' _).le _)

lemma count_ge (hq : 0 < q) (hh : 0 < h) (hd : 4 * rate q h ≤ depth D) :
    0 < length (rate q h) D := by
  have hr := rate_gt hq hh
  have he := length_ge hr hd
  have hl : 0 < depth D := by linarith
  exact_mod_cast (div_pos hl (by linarith : 0 < 4*rate q h)).trans_le he

lemma available (d : ℕ) [NeZero d] (hq : 0 < q) (hh : 0 < h) (hD : 0 < D)
    (hd : 4 * rate q h ≤ depth D) :
    amount q h D (side d (length (rate q h) D)) (length (rate q h) D) ∈ Icc (0:ℝ) 1 := by
  let n := length (rate q h) D
  have hn := count_ge hq hh hd
  have hr := rate_gt hq hh
  have hL : 0 < side d n := side_pos _ hn
  have hl : 0 ≤ depth D := by linarith
  have hs : 0 < radius n := radius_pos' _
  have he : radius n ^ (q+5*h) ≤ 1/D := by
    have ha := radius_budget (p := 1) le_rfl hr hl
    rw [show rate q h - 1 = q + 5*h by unfold rate; ring] at ha
    refine ha.trans ((Real.exp_le_exp.mpr (by linarith : depth D / 2 ≤ depth D)).trans_eq ?_)
    rw [depth,Real.exp_log (by positivity)]
  have ha : radius n ^ q / side d n ^ h ≤ 1/D := by
    rw [div_eq_mul_inv,← Real.inv_rpow hL.le]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (side_inv d hn) hh.le) (by positivity)) ?_
    have hw : (radius n ^ (5:ℕ)) ^ h = radius n ^ (5*h) := by
      rw [← Real.rpow_natCast_mul hs.le]
      norm_num
    rw [hw,← Real.rpow_add hs]
    exact he
  change amount q h D (side d n) n ∈ _
  refine ⟨by unfold amount; positivity,?_⟩
  rw [amount,div_le_one (by positivity)]
  have hx := (div_le_div_iff₀ (by positivity) hD).mp ha
  rw [mul_comm _ D,one_mul] at hx
  exact hx.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end Examples

end TruthMines.CriticalFourierDisk
