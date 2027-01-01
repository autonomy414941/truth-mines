module

public import TruthMines.Results.RadialProjections.Allocation
public import TruthMines.Results.Zolotarev.GridPrice

/-!
# The integer resolution for a prescribed projection budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d m p e : ℕ} {K z : ℝ}

lemma integer_interval (he : 0 < e) (hK : 1 ≤ K) (hz : 0 < z) (hu : z ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ K ≤ z * (m:ℝ)^e ∧ z * (m:ℝ)^e ≤ 2^e * K := by
  have hh : ∃ m : ℕ, K ≤ z * (m:ℝ)^e := by
    obtain ⟨m,hm⟩ := exists_nat_gt (K/z)
    rw [div_lt_iff₀ hz,mul_comm] at hm
    have hm' : (1:ℝ) ≤ m := le_of_not_gt (fun hl =>
      (hK.trans_lt hm).not_ge ((mul_le_mul_of_nonneg_left hl.le hz.le).trans (by simpa)))
    exact ⟨m,hm.le.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hm' he.ne') hz.le)⟩
  let m := Nat.find hh
  have hl : K ≤ z * (m:ℝ)^e := Nat.find_spec hh
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.cast_zero,zero_pow he.ne',mul_zero] at hl
    linarith)
  refine ⟨m,hm,hl,?_⟩
  by_cases h : m = 1
  · rw [h,Nat.cast_one,one_pow,mul_one]
    exact hu.trans (hK.trans (le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by norm_num))))
  have hb : z * ((m-1:ℕ):ℝ)^e < K := lt_of_not_ge
    (Nat.find_min hh (show m-1 < m by omega))
  have hm' : (m:ℝ) ≤ 2 * ((m-1:ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 2*(m-1) by omega)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' e) hz.le).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb.le (by positivity)

lemma resolution (hp : 0 < p) (hK : 1 ≤ K) (hz : 0 < z) (hu : z ≤ 1) (d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ K ≤ z * (m:ℝ)^(2*p+d) ∧
      z ^ exponent d p * (m:ℝ)^(2*p) ≤ (2^(2*p+d)*K) ^ exponent d p := by
  obtain ⟨m,hm,hl,hb⟩ := integer_interval (show 0 < 2*p+d by omega) hK hz hu
  refine ⟨m,hm,hl,?_⟩
  have hc := Real.rpow_le_rpow (by positivity) hb (exponent_pos d p).le
  rw [Real.mul_rpow hz.le (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (↑(2*p+d) : ℝ) * exponent d p = ↑(2*p) by
      rw [exponent_eq d hp]
      push_cast
      field_simp, Real.rpow_natCast] at hc
  exact hc

end TruthMines.RadialProjections
