module

public import TruthMines.Results.AngularMoments.Rescale

/-!
# Dual scale bounds for the truncated laws
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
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
variable [NeZero d] {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {f : Test d}

def bill (μ ν : Measure (Space d)) (r q L K D : ℝ) (i : ℕ) :=
  prices μ ν L (windowPower d r q) (critical d r q) K (D/L) i +
    K/L * charge μ ν D (speed d r q) r i / scale (i+1)^critical d r q

lemma bills (A : Setting d r q) (Q : Local d K) (hL : 0 < L) (hD : 0 < D)
    (hμ : First μ) (hν : First ν) :
    ScaleBounds (averaging d) (trunc μ L) (trunc ν L) (bill μ ν r q L K D) := by
  intro i H f hH hf _
  have ht := scale_pos (i+1)
  have he := A.scaling.range ht (scale_unit (i+1))
  have ha := local_loss (averaging d).toAverages μ hL ht he.1 he.2 hf
  have hb := local_loss (averaging d).toAverages ν hL ht he.1 he.2 hf
  have hp := pieces hμ hν D (speed d r q) i
  have hc := (Q.bound hμ hν hp hL ht he.1 hH
    (local_size _ hf) (window_support (ht.trans_le he.1) f)).trans
    (mul_le_mul_of_nonneg_left (payment A hD i)
      (div_nonneg (mul_nonneg Q.pos.le hH.le) hL.le))
  have hs := average_size (averaging d).toAverages ht
    (local_size (scale (i+1)^windowPower d r q) hf)
  have hh := combine Q.pos hL ht hD hH (charge_nn hμ hν hD _ _ _)
    (by exact (abs_sub ..).trans ((add_le_add (bounded_read μ L hs)
      (bounded_read ν L hs)).trans_eq (two_mul _).symm)) hc
  rw [delta_apply,bill,prices]
  simp only [outside,outer,averaging,windowPower] at ha hb hh ⊢
  rw [abs_le] at ha hb hh ⊢
  constructor <;> linarith

def factor (d : ℕ) (r q K : ℝ) :=
  sumFactor 1 q K + K * price (speed d r q) r

lemma total_bill (A : Setting d r q) (hK : 0 < K) (h : Regime D B)
    (hμ : Available μ q D B) (hν : Available ν q D B)
    (hm : mixed μ ν r ≤ target r D) (N : ℕ) :
    let L := splitAt 1 q D B
    (∑ i ∈ range (N+1), bill μ ν r q L K D i * scale (i+1)^critical d r q) ≤
      factor d r q K * (B/L^q) := by
  intro L
  have hL : 0 < L := h.split_pos 1 q
  have he := sum_prices A.scaling h hμ hν hK (N+1)
  simp only [Real.rpow_one] at he
  have ht := charge_sum (hμ.tail.first A.tail) (hν.tail.first A.tail) A.speed_pos A.low
    A.high h.pos h.hp hm N
  have hi (i : ℕ) : 0 < scale (i+1)^critical d r q := Real.rpow_pos_of_pos (scale_pos _) _
  simp only [bill,add_mul,div_mul_cancel₀ _ (hi _).ne',sum_add_distrib,← Finset.mul_sum]
  rw [factor,add_mul]
  refine add_le_add he ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K/L)).trans_eq ?_)
  have hu := h.balance A.scaling
  rw [Real.rpow_one] at hu
  rw [← hu]
  unfold L
  ring

end TruthMines.AngularMoments
