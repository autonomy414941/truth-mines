module

public import TruthMines.Results.CriticalFourierDisk.Density

/-!
# Charging a short segment to its starting point
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier
open Finset

def margin (p : ℝ) := (p-1)/2

def order (p : ℝ) := ⌈p + margin p⌉₊

structure Growth (P : Gauge) (p : ℝ) : Prop where
  gt : 1 < p
  order_eq : P.p = order p
  faster : ∀ {r s : ℝ}, 0 < r → r ≤ s →
    P.cost r * s^(1+margin p) ≤ P.cost s * r^(1+margin p)

variable {d m N i : ℕ} {p : ℝ} {P : Gauge} (E : Envelope d m P) (G : Growth P p)

def coefficient (P : Gauge) (i : ℕ) := 272^P.p * P.cost (reach i)

lemma coeff_pos (P : Gauge) (i : ℕ) : 0 < coefficient P i :=
  mul_pos (by positivity) (P.pos (reach_pos _))

include G

private lemma slope_growth {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    P.slope r * s ≤ 272^P.p * P.cost s * (r^margin p / s^margin p) := by
  have hs := hr.trans_le h
  have hv := G.faster hr h
  rw [Real.rpow_add hr,Real.rpow_add hs,Real.rpow_one,Real.rpow_one] at hv
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = P.slope r * r * (s * s^margin p) := by ring
    _ ≤ _ := by
      rw [P.normalize hr,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (272:ℝ)^P.p)).trans_eq (by ring)

private lemma local_charge (x : Space d) (hx : x ∈ region d)
    (hi : aperture E N x ≤ reach i) :
    (P.slope (aperture E N x) * reach i)^2 ≤
      coefficient P i ^ 2 * part E p N i x := by
  have ha := ap_pos E N x
  have hr := reach_pos i
  have hv := Real.rpow_le_rpow ha.le hi (sub_nonneg.mpr G.gt.le)
  have he (a : ℝ) (h : 0 < a) : a^(p-1) = (a^margin p)^2 := by
    rw [← Real.rpow_mul_natCast h.le,margin]
    norm_num
  rw [part,indicator_of_mem hx,high (by positivity) hv,he _ ha,he _ hr,coefficient,
    ← div_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (P.slope_pos ha).le hr.le) (slope_growth G ha hi) _

lemma drift_charge {x y : Space d} {M : ℝ}
    (hx : aperture E N x ≤ reach i)
    (hxy : dist x y ≤ scale (N+1)) (h : dist x y ≤ reach i / M) :
    (E.mid y - E.mid x)^2 ≤ (coefficient P i / M)^2 * part E p N i x := by
  by_cases hv : x ∈ region d
  · have ha := ap_pos E N x
    have hl := P.slope_pos ha
    have he := (E.drift ha.le (ap_gap E N x) (hxy.trans (le_max_left ..))).2
    rw [sub_sq_comm,← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (he.trans (mul_le_mul_of_nonneg_left h hl.le)) 2).trans ?_
    rw [← mul_div_assoc,div_pow,div_pow]
    exact (div_le_div_of_nonneg_right (local_charge E G x hv hx) (sq_nonneg M)).trans_eq (by ring)
  have hx' : 5 < ‖x‖ := lt_of_not_ge (fun h => hv (mem_closedBall_zero_iff.mpr h))
  have hy : 3 < ‖y‖ := by
    rw [dist_eq_norm] at hxy
    linarith [scale_unit (N+1),norm_sub_norm_le x y]
  rw [E.mid_vanishes _ hy,E.mid_vanishes _ (by linarith),sub_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg _) (part_nn ..)

end TruthMines.CriticalFourierDisk
