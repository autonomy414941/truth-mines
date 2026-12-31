module

public import TruthMines.Core.Analysis.GeometricBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Geometric summability above and below a moving threshold
-/

@[expose] public section

open Real Finset
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_decay)

noncomputable section

namespace TruthMines.MixedSlicing

variable {a b r D z t β : ℝ} {i N : ℕ}

def large (D z t : ℝ) := if D ≤ z*t then z else 0
def small (D z t : ℝ) := if D ≤ z*t then 0 else z

def proximity (a b : ℝ) (i : ℕ) :=
  TruthMines.Core.Analysis.GeometricBand.band b (scale (i+1)^a)

lemma proximity_sum (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    (∑ i ∈ range (N+1), proximity a b i) ≤ TruthMines.Core.Analysis.GeometricBand.total a :=
  TruthMines.Core.Analysis.GeometricBand.geometric_total hb ha (fun i => scale (i+1)^a)
    (fun _ => Real.rpow_pos_of_pos (scale_pos _) _) (fun i => scale_decay ha (i+1)) N

lemma large_weight (hD : 0 < D) (hz : 0 < z) (ht : 0 < t) (hr : 1 < r) :
    (t^(r-1))⁻¹ * large D z t ≤
      D * (z/D)^r * min ((D/z)^(r-1)/t^(r-1)) (t^(r-1)/(D/z)^(r-1)) := by
  unfold large
  split_ifs with h
  · have he := Real.rpow_le_rpow (by positivity : 0 ≤ D/z)
      ((div_le_iff₀ hz).mpr (by rwa [mul_comm])) (sub_pos.mpr hr).le
    rw [min_eq_left (((div_le_one (by positivity)).mpr he).trans
      ((one_le_div (by positivity)).mpr he))]
    rw [Real.div_rpow hz.le hD.le,Real.div_rpow hD.le hz.le,Real.rpow_sub hD,
      Real.rpow_sub hz,Real.rpow_one,Real.rpow_one]
    exact le_of_eq (by field_simp)
  rw [mul_zero]
  positivity

lemma small_weight (hD : 0 < D) (hz : 0 < z) (ht : 0 < t) (hr : r < 2) :
    t^(2-r) * (small D z t)^2 ≤
      D^2 * (z/D)^r * min ((D/z)^(2-r)/t^(2-r)) (t^(2-r)/(D/z)^(2-r)) := by
  unfold small
  split_ifs with h
  · rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have he := Real.rpow_le_rpow ht.le
    ((le_div_iff₀ hz).mpr (by rw [mul_comm]; exact (lt_of_not_ge h).le) : t ≤ D/z) (sub_pos.mpr hr).le
  rw [min_eq_right (((div_le_one (by positivity)).mpr he).trans
    ((one_le_div (by positivity)).mpr he))]
  rw [Real.div_rpow hz.le hD.le,Real.div_rpow hD.le hz.le,Real.rpow_sub hD,
    Real.rpow_sub hz,Real.rpow_two,Real.rpow_two]
  exact le_of_eq (by field_simp)

lemma large_sum (hD : 0 < D) (hz : 0 ≤ z) (hβ : 0 < β) (hr : 1 < r) (N : ℕ) :
    (∑ i ∈ range (N+1), (scale (i+1)^(β*(r-1)))⁻¹ *
      large D z (scale (i+1)^β)) ≤
      D * (z/D)^r * TruthMines.Core.Analysis.GeometricBand.total (β*(r-1)) := by
  have ha := mul_pos hβ (sub_pos.mpr hr)
  rcases hz.eq_or_lt with hz|hz
  · subst z
    simp [large, Real.zero_rpow (by linarith : r ≠ 0)]
  have he := mul_le_mul_of_nonneg_left (proximity_sum ha
    (by positivity : 0 < (D/z)^(r-1)) N) (by positivity : 0 ≤ D * (z/D)^r)
  refine le_trans ?_ he
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold proximity TruthMines.Core.Analysis.GeometricBand.band
  rw [Real.rpow_mul (scale_pos _).le]
  exact large_weight hD hz (Real.rpow_pos_of_pos (scale_pos _) _) hr

lemma small_sum (hD : 0 < D) (hz : 0 ≤ z) (hβ : 0 < β) (hr : r < 2) (N : ℕ) :
    (∑ i ∈ range (N+1), scale (i+1)^(β*(2-r)) *
      (small D z (scale (i+1)^β))^2) ≤
      D^2 * (z/D)^r * TruthMines.Core.Analysis.GeometricBand.total (β*(2-r)) := by
  have ha := mul_pos hβ (sub_pos.mpr hr)
  rcases hz.eq_or_lt with hz|hz
  · subst z
    simp only [small,ite_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero]
    exact mul_nonneg (by positivity) (TruthMines.Core.Analysis.GeometricBand.total_pos ha).le
  have he := mul_le_mul_of_nonneg_left (proximity_sum ha
    (by positivity : 0 < (D/z)^(2-r)) N) (by positivity : 0 ≤ D^2 * (z/D)^r)
  refine le_trans ?_ he
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold proximity TruthMines.Core.Analysis.GeometricBand.band
  rw [Real.rpow_mul (scale_pos _).le]
  exact small_weight hD hz (Real.rpow_pos_of_pos (scale_pos _) _) hr

end TruthMines.MixedSlicing
