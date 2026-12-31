module

public import TruthMines.Results.MomentSlicing.Plan
public import TruthMines.Results.WeakSlicing.Threshold

/-!
# Linear growth above the threshold
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {k : ℕ} {t r s : ℝ}

def limit (P : Profile k) (c : ℝ) (hc : 0 < c) : Profile k where
  cost r := min (c*r) (P.cost r)
  continuous := (continuous_const.mul continuous_id).min P.continuous
  zero := by simp [P.zero]
  budget := P.budget
  nonneg := P.nonneg
  cost_nn hr := le_min (mul_nonneg hc.le hr) (P.cost_nn hr)
  positive hb _ hr := lt_min (mul_pos hc hr) (P.positive hb hr)
  lower := by
    intro x y hx h
    rw [min_mul_of_nonneg _ _ (hx.trans h),min_mul_of_nonneg _ _ hx]
    exact min_le_min (by exact le_of_eq (by ring)) (P.lower hx h)
  upper := by
    intro x y hx h
    have hy := hx.trans h
    rw [min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ (P.upper hx h)
    rw [pow_succ x (k+1),pow_succ y (k+1)]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (k+1))
      (by positivity : 0 ≤ c*x*y)]
  ceiling := fun hr => (min_le_right ..).trans (P.ceiling hr)
  total := fun ho N => le_trans (Finset.sum_le_sum (fun i _ =>
    div_le_div_of_nonneg_right (min_le_right ..) (pow_nonneg (scale_pos i).le _))) (P.total ho N)

def target (hk : 0 < k) (ht : 0 < t) :=
  limit (Profile.threshold hk t ht) (t^k) (pow_pos ht k)

lemma target_above (hk : 0 < k) (ht : 0 < t) (h : t ≤ r) :
    t^(k+1) ≤ (target hk ht).cost r := by
  refine le_min ?_ (Profile.fare_above k ht h)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma target_large (hk : 0 < k) (ht : 0 < t) (hr : 0 < r) :
    (target hk ht).cost r / r^s ≤ t^(k+1)/t^s * (t/r)^(s-1) := by
  refine (div_le_div_of_nonneg_right (min_le_left (t^k * r) _) (by positivity : 0 ≤ r ^ s)).trans_eq ?_
  rw [pow_succ,Real.div_rpow ht.le hr.le,Real.rpow_sub ht,Real.rpow_sub hr,
    Real.rpow_one,Real.rpow_one]
  field_simp

lemma target_small (hk : 0 < k) (ht : 0 < t) (hr : 0 < r) :
    (target hk ht).cost r / r^s ≤ t^(k+1)/t^s * (r/t)^((k:ℝ)+2-s) := by
  have he : (target hk ht).cost r ≤ r^(k+2)/t := (min_le_right ..).trans (min_le_right ..)
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ r ^ s)).trans_eq ?_
  have hcast : (k:ℝ)+2 = ((k+2:ℕ):ℝ) := by push_cast; rfl
  rw [Real.div_rpow hr.le ht.le,Real.rpow_sub ht,Real.rpow_sub hr,hcast,
    Real.rpow_natCast, Real.rpow_natCast]
  field_simp
  ring

end TruthMines.MomentSlicing
