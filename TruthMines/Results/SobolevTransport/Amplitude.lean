module

public import TruthMines.Results.SobolevTransport.Allocation
public import TruthMines.Results.SobolevTransport.Signal

/-!
# The exact amplitude of one allocated cell and the sum of its squares
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness
open TruthMines.WeightedFourier

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Examples

variable {n i : ℕ} {m h p s b u D L : ℝ} {W : WeightedFourier.Profile}

lemma amplitude_identity (W : WeightedFourier.Profile) (i : ℕ) (a : ℝ)
    (hp : 0 < p) (hs : 0 < s) (hb : b+h=p) (hu : m+h=p*(1+u)) :
    amplitude m h a (W.pitch p s i) i * weight W b u i =
      a * (radius i ^ p * W.atLevel i) * s^(1+u) := by
  have hw := W.level_pos i
  have hr := radius_pos' i
  have ht := W.pitch_pos p hs i
  have he : W.pitch p s i^m * W.pitch p s i^h =
      s^(1+u) * W.atLevel i^(1+u) := by
    rw [← Real.rpow_add ht,hu,Real.rpow_mul ht.le,W.pitch_pow hp hs,
      Real.mul_rpow hs.le hw.le]
  have hx : radius i^b * radius i^h = radius i^p := by rw [← Real.rpow_add hr,hb]
  have hy : W.atLevel i^(1+u) * W.atLevel i^(-u) = W.atLevel i := by
    rw [← Real.rpow_add hw,add_neg_cancel_right,Real.rpow_one]
  rw [amplitude,weight,Real.mul_rpow hr.le ht.le]
  calc
    _ = a * (radius i^b * radius i^h) *
        (W.pitch p s i ^ m * W.pitch p s i ^ h) * W.atLevel i ^ (-u) := by ring
    _ = _ := by rw [he,hx,mul_assoc _ _ (W.atLevel i ^ (-u)),mul_assoc (s^(1+u)),hy]; ring

lemma cell_amplitude (W : WeightedFourier.Profile) (L : ℝ)
    (hp : 0 < p) (hs : 0 < s) (hb : b+h=p) (hu : m+h=p*(1+u)) (hi : i < n+1) :
    amplitude m h (mass p i * takePart W b u L n i) (W.pitch p s i) i =
      share p * L / squares W b u (n+1) * s^(1+u) * weight W b u i := by
  apply mul_right_cancel₀ (weight_pos W b u i).ne'
  rw [amplitude_identity W i _ hp hs hb hu,allocation W p b u L hi]
  ring

lemma sum_amplitudes (hp : 0 < p) (hs : 0 < s) (hb : b+h=p) (hu : m+h=p*(1+u))
    (hB : s^(2*(1+u)) ≤ D^2 * squares W b u (n+1)) (L : ℝ) :
    (∑ i ∈ range (n+1),
        amplitude m h (mass p i * takePart W b u L n i) (W.pitch p s i) i ^ 2)
      ≤ L^2 * D^2 := by
  let Z := squares W b u (n+1)
  have hz : 0 < Z := prefix_pos W b u n
  have he : share p ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (share_pos_of_pos hp).le
      (show share p ≤ 1 from sub_le_self _ (by positivity)) 2
  calc
    _ = (share p * L / Z * s^(1+u))^2 * Z := by
      conv_rhs => rhs; unfold Z squares
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [cell_amplitude W L hp hs hb hu (mem_range.mp hi),mul_pow]
    _ = share p^2 * L^2 * (s^(2*(1+u)) / Z) := by
      rw [twice_power hs,Real.rpow_add hs,Real.rpow_one]
      field_simp
    _ ≤ 1 * L^2 * D^2 := by
      have hl := (div_le_iff₀ hz).mpr hB
      gcongr
    _ = _ := by ring

end Examples

end TruthMines.SobolevTransport
