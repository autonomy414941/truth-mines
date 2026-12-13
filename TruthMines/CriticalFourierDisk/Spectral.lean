module

public import TruthMines.CriticalFourierDisk.View
public import TruthMines.FourierTail.Filter

/-!
# A bound for each smoothed test in terms of its second moment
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

variable {d : ℕ} {a b K D B : ℝ} {M : FourierTail.Budget a b} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def realize (μ : Measure (Disk d)) := μ.map Subtype.val

instance realizes (μ : Measure (Disk d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (realize μ) := by
  unfold realize
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma realize_read (μ : Measure (Disk d)) (f : Test d) :
    read (realize μ) 1 f = ∫ x, f x.val ∂μ := by
  simp only [MomentSlicing.read,realize,inv_one,one_smul]
  exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable

structure Estimate (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : ℝ → ℝ) (K : ℝ) : Prop where
  pos : ∀ {r : ℝ}, 0 < r → 0 < W r
  nn : 0 ≤ K
  bound : ∀ {r H : ℝ} {f : Test d}, 0 < r → r ≤ 1 → vanishes f 4 → 0 ≤ H →
    (∫ x, f x ^ 2) ≤ H^2 →
    |delta μ ν ((averaging d).smooth r f)| ≤ K * (H / W r)

theorem estimate (ha : M.Spherical (realize μ) (realize ν) D)
    (ha' : 0 < a) (hb : a ≤ b) (hB : 0 < B) (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay b ξ) :
    Estimate μ ν (M.weight d) (spectralCost d b B * D) where
  pos := M.weight_pos d
  nn := mul_nonneg (spectral_pos d b hB).le ha.nn
  bound := by
    intro r H f hr hu hs hH he
    have hg := spectral_pos d b hB
    have hf := factor_pos d b hB
    have hd := ha.nn
    have hp := M.weight_pos d hr
    have ht := (ha.filtered ha' hb hB hK hr).smoothed (view_diff r f)
      (view_compact hs hr hu)
    simp only [pack_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
    have hv := (view_square hs hr hu).trans (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (2/r)^d))
    change |delta μ ν (twice d r f)| ≤ _
    rw [delta_apply,← realize_read,← realize_read,twice_read _ zero_lt_one hr,
      twice_read _ zero_lt_one hr]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact ht.trans ((mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq
      (spectral_identity d b H D (M.value r⁻¹) hB hr))

end TruthMines.CriticalFourierDisk
