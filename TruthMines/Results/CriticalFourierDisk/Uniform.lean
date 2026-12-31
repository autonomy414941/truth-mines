module

public import TruthMines.Results.CriticalFourierDisk.Mixture

/-!
# Pointwise Fourier control for all positive orders
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.SlicingSharpness hiding noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d N : ℕ} {D b h L : ℝ} {c : ℕ → Space d} {U : ℕ → Pair d}

lemma double_frequency (hb : 0 < b) (hL : 0 < L) (N i : ℕ) (ξ : Space d) :
    2 * (L * pitch b N i * ‖ξ‖)^b ≤ (L * pitch b N (i+1) * ‖ξ‖)^b := by
  simp only [Real.mul_rpow (mul_pos hL (pitch_pos ..)).le (norm_nonneg ξ),
    Real.mul_rpow hL.le (pitch_pos ..).le,pitch_pow hb]
  rw [← mul_assoc 2,mul_left_comm 2,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (radius_sep (by omega)) (radius_pos' _).le) (by positivity))
      (by positivity)

lemma normalize (q h : ℝ) (N : ℕ) (hL : 0 < L) (D : ℝ) :
    amount q h D L N * (share q / radius N ^ q * L^h) = D * share q / 24 := by
  have := radius_pos' N
  unfold amount
  field_simp

lemma uniform (C : Cells c N) (hb : 0 < b) (hu : b ≤ 1) (hs : b ≤ h)
    (H : Pattern U (h+loss d) (pitch b N) N) (hD : 0 < D) :
    let q := (h+loss d)/b
    let t := amount q h D (side d N) N
    Uniform (mixture c (fun i => (U i).l) N q t)
      (mixture c (fun i => (U i).r) N q t) h D := by
  intro q t
  let L := side d N
  have hL : 0 < L := side_pos d C.pos
  have hq : 0 < q := div_pos (zero_lt_one.trans_le H.hp) hb
  have ht : 0 ≤ t := by
    have := radius_pos' N
    change 0 ≤ amount q h D L N
    unfold amount
    positivity
  let E := share q / radius N ^ q * L^h
  have hE : 0 < E := mul_pos
    (div_pos (share_pos_of_pos hq) (Real.rpow_pos_of_pos (radius_pos' _) _))
    (Real.rpow_pos_of_pos hL _)
  have hk : h+b ≤ (⌈h+loss d⌉₊:ℝ)+1 :=
    add_le_add ((le_add_of_nonneg_right (by unfold TruthMines.Core.Analysis.FourierTransport.loss; positivity)).trans
      (Nat.le_ceil _)) hu
  refine ⟨hD.le,fun ξ => ?_⟩
  let u := fun i => (L * pitch b N i * ‖ξ‖)^b
  have hn (i : ℕ) : 0 ≤ u i :=
    Real.rpow_nonneg (mul_nonneg (mul_pos hL (pitch_pos ..)).le (norm_nonneg _)) _
  refine (mixed_error (fun i => copy (c i) L (U i).l)
    (fun i => copy (c i) L (U i).r) N hq ht ξ).trans ?_
  have he (i : ℕ) (hi : i ∈ range N) : mass q i *
      ‖charFun (copy (c i) L (U i).l) ξ - charFun (copy (c i) L (U i).r) ξ‖ ≤
      4 * E * ‖ξ‖^h * pulse (u i) := by
    rw [copy_error]
    exact H.scaled_frequency (mem_range.mp hi) (mass_pos_of_pos hq i).le hb hs hk hL
      (amplitude d N i b h hL) ξ
  have hf := sum_le_sum he
  rw [← Finset.mul_sum] at hf
  have hg := pulse_sum u hn (fun i => double_frequency hb hL N i ξ) N
  refine (mul_le_mul_of_nonneg_left (hf.trans
    (mul_le_mul_of_nonneg_left hg (by positivity))) ht).trans ?_
  have hv : t * E = D * share q / 24 := normalize q h N hL D
  rw [show t * (4 * E * ‖ξ‖^h * 6) = 24 * (t * E) * ‖ξ‖^h by ring,hv]
  exact mul_le_mul_of_nonneg_right ((le_of_eq (by ring : _ = D * share q)).trans
    (mul_le_of_le_one_right hD.le (by unfold share; exact sub_le_self _ (by positivity))))
    (by positivity)

end Examples

end TruthMines.CriticalFourierDisk
