module

public import TruthMines.CriticalFourierDisk.Plan

/-!
# A continuous cost detecting a distance threshold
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


variable {p q t r : ℝ} {W : ℝ → ℝ}

/-- The two powers straddle the full allowed range of variation of W. -/
def bump (W : ℝ → ℝ) (p q t r : ℝ) :=
  W t * min (r ^ (p-margin p) / t ^ (p-margin p)) (r ^ (q+margin p) / t ^ (q+margin p))

def threshold (hp : 1 < p) (hq : p ≤ q) (ht : 0 < t) (hW : 0 < W t) : Tariff p q where
  cost := bump W p q t
  continuous := by
    have hh := margin_pos hp
    have hl : 0 ≤ p-margin p := by linarith [lower_power p]
    have hu : 0 ≤ q+margin p := by linarith
    unfold bump
    fun_prop
  zero := by
    have hh := margin_pos hp
    simp [bump,Real.zero_rpow (by linarith [lower_power p] : p-margin p ≠ 0),
      Real.zero_rpow (by linarith : q+margin p ≠ 0)]
  nn := by intro x hx; unfold bump; positivity
  lower := by
    intro x y hx hy
    have hy' := hx.trans hy
    have ha := margin_pos hp
    rw [bump,bump,mul_assoc,mul_assoc,lower_power]
    apply mul_le_mul_of_nonneg_left _ hW.le
    rw [min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (by positivity)]
    refine min_le_min (le_of_eq (by ring)) ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (powers_order hx hy (by linarith [lower_power p]) (by linarith)) (by positivity)
  upper := by
    intro x y hx hy
    have hy' := hx.trans hy
    have ha := margin_pos hp
    have ho : q + margin p ≤ order q := by
      exact le_trans (by unfold margin; linarith : q+margin p ≤ q+margin q) (Nat.le_ceil _)
    have hl := powers_order hx hy (by linarith [lower_power p] : 0 < p - margin p)
      (by linarith : p-margin p ≤ order q)
    have hu := powers_order hx hy (by linarith : 0 < q + margin p) ho
    simp only [Real.rpow_natCast] at hl hu
    rw [bump,bump,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hW.le
    rw [min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ ?_
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (y^(p-margin p)),mul_comm (x^(p-margin p))]
      exact div_le_div_of_nonneg_right hl (by positivity)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (y^(q+margin p)),mul_comm (x^(q+margin p))]
    exact div_le_div_of_nonneg_right hu (by positivity)

lemma above (hp : 1 < p) (hq : p ≤ q) (ht : 0 < t) (hW : 0 < W t) (h : t ≤ r) :
    W t ≤ bump W p q t r := by
  have ha := margin_pos hp
  apply le_mul_of_one_le_right hW.le (le_min _ _)
  · exact (one_le_div (by positivity)).mpr
      (Real.rpow_le_rpow ht.le h (by linarith [lower_power p]))
  exact (one_le_div (by positivity)).mpr (Real.rpow_le_rpow ht.le h (by linarith))

/-- The spatial weight obtained by dividing the dimensional factor by the
allowed Fourier error has these growth bounds. -/
structure Between (W : ℝ → ℝ) (p q : ℝ) : Prop where
  hp : 1 < p
  hq : p ≤ q
  pos : ∀ {r : ℝ}, 0 < r → 0 < W r
  lower : ∀ {r s : ℝ}, 0 < r → r ≤ s → W r * s^p ≤ W s * r^p
  upper : ∀ {r s : ℝ}, 0 < r → r ≤ s → W s * r^q ≤ W r * s^q

lemma bump_ratio (H : Between W p q) (ht : 0 < t) (hr : 0 < r) :
    bump W p q t r / W r ≤ band (t ^ margin p) (r ^ margin p) := by
  have hp := margin_pos H.hp
  have hx := H.pos ht
  have hy := H.pos hr
  rcases le_total t r with h|h
  · rw [high (by positivity) (Real.rpow_le_rpow ht.le h hp.le)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left ..) hx.le) hy.le).trans ?_
    rw [Real.rpow_sub hr,Real.rpow_sub ht]
    field_simp
    exact (H.lower ht h).trans_eq (mul_comm ..)
  rw [band,min_comm,← band,high (by positivity) (Real.rpow_le_rpow hr.le h hp.le)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right ..) hx.le) hy.le).trans ?_
  rw [Real.rpow_add hr,Real.rpow_add ht]
  field_simp
  exact (H.upper hr h).trans_eq (mul_comm ..)

end TruthMines.CriticalFourierDisk
