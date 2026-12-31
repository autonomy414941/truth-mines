module

public import TruthMines.Results.AngularMoments.Exponents

/-!
# Sum the angular costs using a threshold below the mixed norm
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}
variable [NeZero d] {μ ν : Measure (Space d)}

def charge (μ ν : Measure (Space d)) (D β r : ℝ) (i : ℕ) :=
  linearCharge μ ν D β r i + squareCharge μ ν D β r i ^ 2 / D

def price (β r : ℝ) := TruthMines.Core.Analysis.GeometricBand.total (β*(r-1)) + TruthMines.Core.Analysis.GeometricBand.total (β*(2-r))

omit [NeZero d] in
lemma price_pos (ha : 0 < β) (hr : 1 < r) (hs : r < 2) : 0 < price β r :=
  add_pos (TruthMines.Core.Analysis.GeometricBand.total_pos (mul_pos ha (sub_pos.mpr hr))) (TruthMines.Core.Analysis.GeometricBand.total_pos (mul_pos ha (sub_pos.mpr hs)))

omit [NeZero d] in
lemma normalize (hr : 1 < r) (hD : 0 < D) (hh : 0 < depth D) (hz : 0 ≤ x) :
    (x/D)^r = depth D * (x/target r D)^r := by
  rw [target,← div_div,Real.div_rpow (show 0 ≤ x/D by positivity) (by positivity),
    Real.rpow_inv_rpow hh.le (by linarith),mul_div_cancel₀ _ hh.ne']

lemma charge_sum (hμ : First μ) (hν : First ν) (ha : 0 < β) (hr : 1 < r) (hs : r < 2)
    (hD : 0 < D) (hh : 0 < depth D) (ht : mixed μ ν r ≤ target r D) (N : ℕ) :
    (∑ i ∈ range (N+1), charge μ ν D β r i) ≤ price β r * (D * depth D) := by
  have hc : 0 < target r D := by unfold target; positivity
  obtain ⟨hi,hu⟩ := normalized hμ hν (by linarith : 0 < r) hc ht
  have hp := price_pos ha hr hs
  let a (i : ℕ) := (scale (i+1)^(β*(r-1)))⁻¹
  let b (i : ℕ) := scale (i+1)^(β*(2-r))
  let Y (i : ℕ) (g : Orth d) := a i * upperPart μ ν D β i g +
    b i * (lowerPart μ ν D β i g)^2 / D
  have ha' (i : ℕ) := (pieces hμ hν D β i).large.const_mul (a i)
  have hb' (i : ℕ) := ((pieces hμ hν D β i).small.const_mul (b i)).div_const D
  have he (i : ℕ) : charge μ ν D β r i = ∫ g, Y i g ∂orthHaar d := by
    unfold Y
    rw [charge,linearCharge,squareCharge,integral_add (ha' i) (hb' i),integral_div,
      integral_const_mul,integral_const_mul,Real.sq_sqrt
        (mul_nonneg (Real.rpow_nonneg (scale_pos _).le _) (integral_nonneg (fun _ => sq_nonneg _)))]
  simp_rw [he]
  refine distribute hi hu (by positivity) (fun i => (ha' i).add (hb' i)) (fun g => ?_)
  have hz := disc_nn hμ hν g
  simp only [Y,sum_add_distrib,← Finset.sum_div]
  refine (add_le_add (large_sum hD hz ha hr N)
    (div_le_div_of_nonneg_right (small_sum hD hz ha hs N) hD.le)).trans_eq ?_
  rw [normalize hr hD hh hz,price]
  field_simp

lemma charge_nn (hμ : First μ) (hν : First ν) (hD : 0 < D) (β r : ℝ) (i : ℕ) :
    0 ≤ charge μ ν D β r i := by
  have := scale_pos (i+1)
  exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg (pieces hμ hν D β i).left))
    (div_nonneg (sq_nonneg _) hD.le)

end TruthMines.AngularMoments
