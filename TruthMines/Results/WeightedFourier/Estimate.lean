module

public import TruthMines.Results.WeightedFourier.Spatial
public import TruthMines.Results.WeightedFourier.Frequencies

/-!
# The cost of one scale in physical coordinates
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

variable {d : ℕ} [NeZero d] {p H B D L r R : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Test d}

omit [NeZero d] in
lemma height (μ : Measure (Disk d)) [IsProbabilityMeasure μ]
    (hf : ∀ x, |f x| ≤ H) : |∫ x, f x.val ∂μ| ≤ H := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := H)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf _))).trans_eq (by simp)

omit [NeZero d] in
lemma inexpensive (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hr : 0 < r) (hf : ∀ x, |f x| ≤ H) :
    |delta μ ν ((averaging d).smooth r f)| ≤ 2*H := by
  have hh := average_size (averaging d).toAverages hr hf
  rw [delta_apply]
  exact (abs_sub ..).trans ((add_le_add (height μ hh) (height ν hh)).trans_eq (two_mul _).symm)

theorem filtered_window (hB : 0 < B) (hD : 0 ≤ D)
    (h : Filtered (μ.map ((2/(L*r)) • ·)) (ν.map ((2/(L*r)) • ·))
      (factor d p B * (D*(2/(L*r))^p)^2))
    (hL : 0 < L) (hr : 0 < r) (hl : L*r ≤ R) (hu : R ≤ L)
    (hH : 0 < H) (hf : ∀ x, |f x| ≤ H) :
    (L*r)^p * |delta (trunc μ L) (trunc ν L) ((averaging d).smooth r f)| ≤
      (cost d p B * (D * (R/(L*r))^loss d) +
        2 * ((L*r)^p * μ.real (outer d R) + (L*r)^p * ν.real (outer d R))) * H := by
  have ha := (le_div_iff₀' hL).mpr hl
  have hb := (div_le_one hL).mpr hu
  have hx := local_loss (averaging d).toAverages μ hL hr ha hb hf
  have hy := local_loss (averaging d).toAverages ν hL hr ha hb hf
  have hz := h.localized hB hD hL hr ha hH (local_size _ hf)
    (window_support (hr.trans_le ha) f)
  rw [div_div,show (d:ℝ)/2 = loss d from rfl] at hz
  rw [delta_apply]
  have he : |(∫ z, (averaging d).smooth r f z.val ∂trunc μ L) -
      ∫ z, (averaging d).smooth r f z.val ∂trunc ν L| ≤
      cost d p B * (D/L^p) * H * ((R/(L*r))^loss d / r^p) +
        (μ.real (outer d R) * (2*H) + ν.real (outer d R) * (2*H)) := by
    simp only [outer,averaging,mul_div_cancel₀ _ hL.ne'] at hx hy hz ⊢
    rw [abs_le] at hx hy hz ⊢
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hL.le hr.le]
  field_simp

theorem weighted_window (hp : 0 < p) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ)
    (hL : 0 < L) (hr : 0 < r) (hl : L*r ≤ R) (hu : R ≤ L)
    (hH : 0 < H) (hf : ∀ x, |f x| ≤ H) :
    (L*r)^p * |delta (trunc μ L) (trunc ν L) ((averaging d).smooth r f)| ≤
      (cost d p B * (D * (R/(L*r))^loss d) +
        2 * ((L*r)^p * μ.real (outer d R) + (L*r)^p * ν.real (outer d R))) * H :=
  filtered_window hB h.nn (weighted (h.dilate (by positivity : 0 < 2/(L*r))) hp.le hB hK)
    hL hr hl hu hH hf

end TruthMines.WeightedFourier
