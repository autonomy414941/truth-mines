module

public import TruthMines.Results.FourierCritical.Outer

/-!
# Separate the contributions of localization and Fourier inversion
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

variable {d : ℕ} {s L K Y H : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def prices (μ ν : Measure (Space d)) (L a s K Y : ℝ) (i : ℕ) :=
  (K+2) * min (scale (i+1)^s) Y / scale (i+1)^s +
    2 * (outside μ L a i + outside ν L a i)

lemma bounded_read (μ : Measure (Space d)) [IsProbabilityMeasure μ] (L : ℝ) {f : Test d}
    (hf : ∀ x, |f x| ≤ H) : |read μ L f| ≤ H := by
  unfold MomentSlicing.read
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := H)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf _))).trans_eq (by simp)

lemma combine_bounds {u r : ℝ} (hK : 0 < K) (hr : 0 < r) (hy : 0 ≤ Y) (hh : 0 < H)
    (hb : u ≤ 2*H) (hf : u ≤ K*Y*H*(1/r^s)) :
    u ≤ (K+2) * min (r^s) Y / r^s * H := by
  rcases le_total (r^s) Y with e|e
  · rw [min_eq_left e,mul_div_cancel_right₀ _ (by positivity)]
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  rw [min_eq_right e]
  refine hf.trans ?_
  rw [mul_one_div,div_mul_eq_mul_div]
  gcongr
  linarith

variable [NeZero d] {p q D B : ℝ}

theorem scale_prices (A : Scaling p (loss d) q) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ) (hL : 0 < L) :
    ScaleBounds (averaging d) (trunc μ L) (trunc ν L)
      (prices μ ν L (Scaling.radius p (loss d) q) (Scaling.point p (loss d) q)
        (cost d p B) (D/L^p)) := by
  intro i H f hH hf _
  have hr := scale_pos (i+1)
  have he := A.range hr (scale_unit (i+1))
  have ha := local_loss (averaging d).toAverages μ hL hr he.1 he.2 hf
  have hb := local_loss (averaging d).toAverages ν hL hr he.1 he.2 hf
  have hc := localized h A.pos.le hB hK hL hr he.1 hH
    (local_size _ hf) (window_support (hr.trans_le he.1) f)
  rw [show (d:ℝ)/2 = loss d from rfl,match_scale A hr] at hc
  have hf' := average_size (averaging d).toAverages hr
    (local_size (scale (i+1)^Scaling.radius p (loss d) q) hf)
  have hh := combine_bounds (cost_pos d p hB) hr (div_nonneg h.nn (by positivity))
    hH (by exact (abs_sub ..).trans ((add_le_add (bounded_read μ L hf')
      (bounded_read ν L hf')).trans_eq (two_mul _).symm)) hc
  rw [delta_apply,prices]
  simp only [outside,outer,averaging] at ha hb hh ⊢
  rw [abs_le] at ha hb hh ⊢
  constructor <;> linarith

end TruthMines.FourierCritical
