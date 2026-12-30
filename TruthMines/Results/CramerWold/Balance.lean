module

public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.CramerWold.Shells

/-!
# Optimize the relative smoothing length
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

lemma exponent_pos (d : ℕ) : 0 < exponent d := by unfold exponent; positivity

lemma exponent_le (d : ℕ) : exponent d ≤ 1 :=
  (div_le_one (by positivity : 0 < (d:ℝ)+2)).mpr (by simp)

variable {d : ℕ} {T U G : ℝ}

lemma balance (hU : 0 < U) (hG : 0 ≤ G)
    (h : ∀ u : ℝ, 0 < u → T ≤ 64*U*u^2 + 8*G*(12/u)^d) :
    T ≤ 9224 * U^(1-exponent d) * G^exponent d := by
  rcases hG.eq_or_lt with he|hg
  · subst G
    rw [Real.zero_rpow (exponent_pos d).ne',mul_zero]
    have hl : Tendsto (fun u : ℝ => 64*U*u^2) (𝓝[>] 0) (𝓝 (64*U*0^2)) :=
      (by fun_prop : Continuous (fun u : ℝ => 64*U*u^2)).continuousWithinAt
    have hh : T ≤ 64*U*0^2 := ge_of_tendsto hl (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using h u hu)
    simpa using hh
  let z := (G/U)^((d:ℝ)+2)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have he : z^d*z^2 = G/U := by
    rw [← pow_add,← Real.rpow_natCast,Nat.cast_add,Nat.cast_ofNat]
    exact Real.rpow_inv_rpow (by positivity) (by positivity)
  have he' : G = z^d*z^2 * U := ((eq_div_iff hU.ne').mp he).symm
  have hz' : z^2 = G^exponent d / U^exponent d := by
    rw [← Real.div_rpow hg.le hU.le,exponent,div_eq_inv_mul (2:ℝ)]
    unfold z
    rw [Real.rpow_mul (by positivity : 0 ≤ G/U),Real.rpow_two]
  refine (h (12*z) (by positivity)).trans_eq ?_
  calc
    _ = 9224 * U * z^2 := by
      rw [show 12/(12*z) = 1/z by field_simp,div_pow,one_pow,he']
      field_simp
      ring
    _ = _ := by
      rw [hz',Real.rpow_sub hU,Real.rpow_one]
      ring

lemma balance_scaled (hU : 0 < U) (hG : 0 ≤ G)
    (h : ∀ u : ℝ, 0 < u → T ≤ 64*(9*U)*u^2 + 8*(9*G)*(12/u)^d) :
    T ≤ 83016 * U^(1-exponent d) * G^exponent d := by
  refine (balance (by positivity) (by positivity) h).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hU.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) hG,Real.rpow_sub (by norm_num : (0:ℝ) < 9),
    Real.rpow_one]
  field_simp
  ring

end TruthMines.CramerWold
