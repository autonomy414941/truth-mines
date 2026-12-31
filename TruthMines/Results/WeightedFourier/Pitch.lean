module

public import TruthMines.Results.WeightedFourier.Portions

/-!
# Spatial separation chosen from the moment weight
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Profile

variable (W : Profile) {p s : ℝ} {n : ℕ}

def pitch (p s : ℝ) (i : ℕ) := (s * W.atLevel i)^p⁻¹

lemma pitch_pos (p : ℝ) (hs : 0 < s) (i : ℕ) : 0 < W.pitch p s i :=
  Real.rpow_pos_of_pos (mul_pos hs (W.level_pos i)) _

lemma pitch_pow (hp : 0 < p) (hs : 0 < s) (i : ℕ) : W.pitch p s i ^ p = s * W.atLevel i :=
  Real.rpow_inv_rpow (mul_pos hs (W.level_pos i)).le hp.ne'

lemma select_order (d : ℕ) [NeZero d] {a : ℝ} (ha : 1 ≤ a)
    (hp' : 0 < p) (hs : 0 < s) (hn : s * W.atLevel n ≤ 1) :
    ∃ U : ℕ → Pair d, Pattern U a (W.pitch p s) (n+1) := by
  refine choose_pattern d ha (W.pitch_pos p hs) ?_ ?_
  · intro i hi
    exact Real.rpow_le_one (mul_pos hs (W.level_pos i)).le
      ((mul_le_mul_of_nonneg_left (W.level_mono (Nat.le_of_lt_succ hi)) hs.le).trans hn)
      (by positivity)
  intro i
  rw [← mul_assoc]
  refine mul_le_mul (radius_sep (by omega)) ?_ (W.pitch_pos _ hs _).le (radius_pos' _).le
  exact Real.rpow_le_rpow (mul_pos hs (W.level_pos i)).le
    (mul_le_mul_of_nonneg_left (W.level_mono (by omega)) hs.le) (by positivity)

lemma select (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hs : 0 < s) (hn : s * W.atLevel n ≤ 1) :
    ∃ U : ℕ → Pair d, Pattern U p (W.pitch p s) (n+1) :=
  W.select_order d hp (zero_lt_one.trans_le hp) hs hn

lemma pitch_sum (hp : 0 < p) (hs : 0 < s) (t : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), mass p i * t i * (radius i * W.pitch p s i)^p =
      s * ∑ i ∈ range (n+1), mass p i * t i * (radius i ^ p * W.atLevel i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.mul_rpow (radius_pos' i).le (W.pitch_pos p hs i).le,W.pitch_pow hp hs]
  ring

lemma pitch_moment (hp : 0 < p) (hs : 0 < s) (u : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), mass p i * W.portion u n i * (radius i * W.pitch p s i)^p =
      s * (share p / 24) := by
  rw [W.pitch_sum hp hs,W.portion_total]

lemma pitch_fourier (hp : 0 < p) (hs : 0 < s) (m : ℝ) (n i : ℕ) :
    mass p i * W.portion (m/p) n i *
      (W.pitch p s i ^ m * (radius i * W.pitch p s i)^p) =
      share p / (24 * W.partialSum (m/p) (n+1)) * s ^ (1+m/p) := by
  have hi := W.pitch_pos p hs i
  have hw := W.level_pos i
  rw [← dimension_pow hp hi m,Real.mul_rpow (radius_pos' i).le hi.le,W.pitch_pow hp hs,
    Real.mul_rpow hs.le hw.le,Real.rpow_add hs,Real.rpow_one]
  calc
    _ = mass p i * W.portion (m/p) n i * (radius i ^ p * W.atLevel i) *
        (s * s^(m/p) * W.atLevel i^(m/p)) := by ring
    _ = _ := by
      rw [W.portion_identity,Real.rpow_neg hw.le]
      have := Real.rpow_pos_of_pos hw (m/p)
      field_simp

end Profile

end TruthMines.WeightedFourier
