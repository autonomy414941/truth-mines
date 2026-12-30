module

public import TruthMines.Results.RadialProjections.Statement
public import TruthMines.Results.RadialProjections.Normalization

/-!
# Choosing the dilation to spend a prescribed moment budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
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

variable {p : ℕ} {q D s A b t : ℝ}

def shape (p : ℕ) (q D : ℝ) := 2*q - p + q*D

def fraction (p : ℕ) (s : ℝ) := (s-p)/(2*s)

lemma shape_gt (hp : 0 < p) (hq : (p:ℝ) ≤ q) (hD : 0 < D) : q < shape p q D := by
  have hq' := lt_of_lt_of_le (Nat.cast_pos.mpr hp) hq
  unfold shape
  linarith [mul_pos hq' hD]

lemma fraction_bounds (hp : 0 < p) (hq : (p:ℝ) ≤ q) (hD : 0 < D) :
    0 < fraction p (shape p q D) ∧ fraction p (shape p q D) ≤ 1 ∧
    fraction p (shape p q D) * (shape p q D / (shape p q D - q)) ≤ 1 ∧
    fraction p (shape p q D) ≤ surplus p q + D := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' := hp'.trans_le hq
  have he := shape_gt hp hq hD
  have hs := hq'.trans he
  unfold fraction
  refine ⟨div_pos (by linarith) (by positivity), (div_le_one (by positivity)).mpr
    (by linarith),?_,?_⟩
  · have hh := sub_pos.mpr he
    field_simp
    unfold shape
    linarith [mul_pos hq' hD]
  refine le_trans (div_le_div_of_nonneg_left (by linarith : 0 ≤ shape p q D - p)
    (by positivity : 0 < 2*q) (by linarith : 2*q ≤ 2*shape p q D)) ?_
  unfold surplus shape
  field_simp
  linarith [mul_pos hq' hD]

lemma dilator (hp : 0 < p) (hA : 0 < A) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t^p = b/A^p := by
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  refine ⟨(b/A^p)^((p:ℝ)⁻¹),by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),inv_mul_cancel₀ hp'.ne',Real.rpow_one]

lemma scale_moment (hp : 0 < p) (hA : 0 < A) (ht : 0 < t) (hq : (p:ℝ) ≤ q)
    (hu : b ≤ 1) (he : t^p = b/A^p) : (t*A)^q ≤ b := by
  have hn : (t*A)^p = b := by rw [mul_pow,he,div_mul_cancel₀ _ (by positivity)]
  have hw : t*A ≤ 1 := le_of_not_gt (fun hl =>
    (hn.le.trans hu).not_gt (one_lt_pow₀ hl hp.ne'))
  rw [← hn,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hw hq

end TruthMines.RadialProjections
