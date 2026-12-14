module

public import TruthMines.AngularMoments.Local
public import TruthMines.MixedSlicing.PowerCosts

/-!
# The critical index and the speed of the angular cutoff
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}

structure Setting (d : ℕ) (r q : ℝ) : Prop where
  dim : 2 < d
  low : 1 < r
  high : r < 2
  tail : 1 < q

/-- Power of the ratio of support radius to smoothing radius. -/
def spatial (d : ℕ) (r : ℝ) := 1 + tilt d r

def critical (d : ℕ) (r q : ℝ) := Scaling.point 1 (spatial d r) q

def windowPower (d : ℕ) (r q : ℝ) := Scaling.radius 1 (spatial d r) q

def speed (d : ℕ) (r q : ℝ) := (1-windowPower d r q) * tilt d r

/-- Parameterize the mixed-distance budget using D with H = log(1/D). -/
def target (r D : ℝ) := D * depth D ^ r⁻¹

namespace Setting

variable (A : Setting d r q)
include A

lemma rp : 0 < r := zero_lt_one.trans A.low

lemma scaling : Scaling 1 (spatial d r) q :=
  ⟨le_rfl,add_pos zero_lt_one (tilt_pos A.dim A.low),A.tail⟩

lemma speed_pos : 0 < speed d r q :=
  mul_pos (sub_pos.mpr A.scaling.radius_lt) (tilt_pos A.dim A.low)

lemma critical_gt : 1 < critical d r q := A.scaling.point_gt

lemma critical_lt : critical d r q < q := A.scaling.point_lt

lemma linear (ht : 0 < t) :
    t^critical d r q * ((t^windowPower d r q/t)^((d:ℝ)-1) / t) =
      (t^(speed d r q*(r-1)))⁻¹ := by
  have he : tilt d r * r = d-2 := div_mul_cancel₀ _ A.rp.ne'
  have hu : critical d r q + windowPower d r q * spatial d r = spatial d r + 1 :=
    A.scaling.balance
  unfold spatial at hu
  rw [← Real.rpow_neg ht.le,← Real.rpow_sub_one ht.ne' (windowPower d r q),
    ← Real.rpow_mul ht.le,← Real.rpow_sub_one ht.ne',← Real.rpow_add ht]
  congr 1
  unfold speed
  linear_combination hu + (1-windowPower d r q) * he

lemma quadratic (ht : 0 < t) :
    (t^critical d r q * ((t^windowPower d r q/t)^loss d / t))^2 =
      t^(speed d r q*(2-r)) := by
  have he : tilt d r * r = d-2 := div_mul_cancel₀ _ A.rp.ne'
  have hu : critical d r q + windowPower d r q * spatial d r = spatial d r + 1 :=
    A.scaling.balance
  unfold spatial at hu
  rw [← Real.rpow_sub_one ht.ne' (windowPower d r q),← Real.rpow_mul ht.le,
    ← Real.rpow_sub_one ht.ne',← Real.rpow_add ht,← Real.rpow_mul_natCast ht.le,Nat.cast_ofNat]
  congr 1
  unfold speed FourierTransport.loss
  linear_combination 2 * hu + (1-windowPower d r q) * he

end Setting

end TruthMines.AngularMoments
