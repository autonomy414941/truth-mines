module

public import TruthMines.Results.RadialProjections.Rounding

/-!
# Cost and return at the chosen resolution
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (size size_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n m p : ℕ} {h H D z b s t K : ℝ}

def width (d p : ℕ) := widthFactor (steps d p)

def reach (d p : ℕ) := size d (steps d p)

def priceFactor (d p : ℕ) := max 1 (charge d p * width d p ^ p / reach d p ^ p)

def reward (d p : ℕ) (H : ℝ) :=
  proceeds d p H * width d p ^ p / reach d p ^ p /
    (((2:ℝ)^(2*p+d)*priceFactor d p) ^ exponent d p)

lemma price_one (d p : ℕ) : 1 ≤ priceFactor d p := le_max_left ..

lemma reward_pos (d p : ℕ) (hH : 0 < H) : 0 < reward d p H := by
  have hh : 0 < width d p := factor_pos _
  have hr : 0 < reach d p := size_pos ..
  have hc := proceeds_pos d p hH
  have hi := zero_lt_one.trans_le (price_one d p)
  unfold reward
  positivity

lemma bill_le (hm : 0 < m) (hb : 0 < b) (he : t^p = b/reach d p ^ p)
    (hK : priceFactor d p ≤ z * (m:ℝ)^(2*p+d)) :
    bill d m p (width d p / (m:ℝ)^2) t ≤ b*z := by
  have hA : 0 < reach d p := size_pos ..
  have hh := (le_max_right _ _).trans hK
  rw [bill,he,div_pow,← pow_mul]
  have hi := mul_le_mul_of_nonneg_left hh hb.le
  rw [pow_add] at hi
  field_simp at hi ⊢
  exact hi

lemma return_le (hm : 0 < m) (hH : 0 < H) (hb : 0 < b) (hps : (p:ℝ) < s)
    (he : t^p = b/reach d p ^ p)
    (hu : z ^ exponent d p * (m:ℝ)^(2*p) ≤
      ((2:ℝ)^(2*p+d)*priceFactor d p) ^ exponent d p) :
    reward d p H * (b*(s/(s-p))) * z ^ exponent d p ≤
      proceeds d p H * (width d p / (m:ℝ)^2)^p * t^p * (s/(s-p)) := by
  have hr : 0 < reach d p := size_pos ..
  have hw : 0 < width d p := factor_pos _
  have hc := proceeds_pos d p hH
  have hi := zero_lt_one.trans_le (price_one d p)
  have ht := sub_pos.mpr hps
  have hs : 0 < s := lt_of_le_of_lt (by positivity) hps
  rw [reward,he,div_pow,← pow_mul]
  field_simp
  exact hu

end TruthMines.RadialProjections
