module

public import TruthMines.Results.FourierTransport.Statement
public import TruthMines.Results.FourierTransport.Localized

/-!
# Balance the physical cutoff and the spectral estimate
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment
open TruthMines.Core.Analysis.GeometricBand (scale_pos scale_unit)

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {p m q r : ℝ}

lemma parameters (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hq : p < q) :
    Scaling p (loss d) q := ⟨hp,by have := NeZero.pos d; unfold TruthMines.Core.Analysis.FourierTransport.loss; positivity,hq⟩

lemma match_scale (A : Scaling p m q) (hr : 0 < r) :
    (r^Scaling.radius p m q / r)^m / r^p = 1/r^Scaling.point p m q := by
  rw [Real.div_rpow (by positivity) hr.le,← Real.rpow_mul hr.le,div_div,
    ← Real.rpow_add hr,← A.balance,Real.rpow_add hr]
  field_simp

variable {d : ℕ} [NeZero d] {D B M L : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem at_scales (A : Scaling p (loss d) q) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ)
    (hμ : Tails μ q M) (hν : Tails ν q M) (hL : 0 < L)
    (hbalance : cost d p B * (D/L^p) = M/L^q) :
    AtScales (averaging d) (trunc μ L) (trunc ν L) (Scaling.point p (loss d) q) (M/L^q) := by
  have hM := Weak.nonneg hμ
  refine ⟨by positivity,?_⟩
  intro i H f hH hf _
  have hr := scale_pos i
  have he := A.range hr (scale_unit i)
  apply window_price (averaging d).toAverages hμ hν hL hr he hH hf
  have hc := localized h A.pos.le hB hK hL hr he.1 hH
    (local_size _ hf) (window_support (hr.trans_le he.1) f)
  rw [hbalance, show (d:ℝ)/2 = loss d from rfl,match_scale A hr] at hc
  refine hc.trans ?_
  rw [mul_one_div,Scaling.point]
  gcongr
  linarith [show 0 ≤ M/L^q by positivity]

end TruthMines.FourierTransport
