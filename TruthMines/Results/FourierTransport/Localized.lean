module

public import TruthMines.Results.FourierTransport.Zoom

/-!
# The local Fourier estimate at two independent scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

variable {d : ℕ} {p D B r R H L : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Test d}

def cost (d : ℕ) (p B : ℝ) :=
  (2:ℝ)^p * √(22^d * unitVolume (Space d) * factor d p B)

lemma cost_pos (d : ℕ) (p : ℝ) (hB : 0 < B) : 0 < cost d p B := by
  have := factor_pos d p hB
  have := unitVolume_pos (Space d)
  unfold cost
  positivity

private lemma compute (d : ℕ) (p D H : ℝ) (hB : 0 < B) (hL : 0 < L)
    (hr : 0 < r) (hR : 0 < R) :
    H^2 * ((2*(11*(R/r)))^d * unitVolume (Space d)) *
      (factor d p B * (D*(2/(L*r))^p)^2) =
    (cost d p B * (D/L^p) * H * ((R/r)^((d:ℝ)/2) / r^p))^2 := by
  have he : ((R/r)^((d:ℝ)/2))^2 = (R/r)^d := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  rw [Real.div_rpow (by norm_num) (by positivity),Real.mul_rpow hL.le hr.le,
    show 2*(11*(R/r)) = 22*(R/r) by ring,mul_pow,cost]
  have := factor_pos d p hB
  have := unitVolume_pos (Space d)
  simp only [mul_pow,div_pow,he,Real.sq_sqrt (show 0 ≤ (22:ℝ)^d *
    unitVolume (Space d) * factor d p B by positivity)]
  ring

theorem Filtered.localized (hB : 0 < B) (hD : 0 ≤ D)
    (h : Filtered (μ.map ((2/(L*r)) • ·)) (ν.map ((2/(L*r)) • ·))
      (factor d p B * (D*(2/(L*r))^p)^2))
    (hL : 0 < L) (hr : 0 < r) (hR : r ≤ R)
    (hH : 0 < H) (hf : ∀ x, |f x| ≤ H) (hs : vanishes f (5*R)) :
    |read μ L (twice d r f) - read ν L (twice d r f)| ≤
      cost d p B * (D/L^p) * H * ((R/r)^((d:ℝ)/2) / r^p) := by
  have hR' := hr.trans_le hR
  have hx := view_support hr hR hs
  have hu := view_diff r f
  have he := h.smoothed hu (supp hx)
  have hg := compact_sq (pack (supp hx) hu) (by positivity : 0 < 11*(R/r))
    (L := H) (fun x => by simpa using view_bound hf r x)
    (fun x hx' => by simp [hx x hx'])
  have := factor_pos d p hB
  have := cost_pos d p hB
  rw [twice_read μ hL hr,twice_read ν hL hr]
  apply le_of_sq_le_sq _ (by positivity)
  exact he.trans ((mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq (compute d p D H hB hL hr hR'))

theorem localized (h : Angular μ ν p D) (hp : 0 ≤ p) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ)
    (hL : 0 < L) (hr : 0 < r) (hR : r ≤ R)
    (hH : 0 < H) (hf : ∀ x, |f x| ≤ H) (hs : vanishes f (5*R)) :
    |read μ L (twice d r f) - read ν L (twice d r f)| ≤
      cost d p B * (D/L^p) * H * ((R/r)^((d:ℝ)/2) / r^p) :=
  Filtered.localized hB h.nn (weighted (h.dilate (by positivity : 0 < 2/(L*r))) hp hB hK)
    hL hr hR hH hf hs

end TruthMines.FourierTransport
