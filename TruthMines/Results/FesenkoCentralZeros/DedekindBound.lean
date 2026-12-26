module

public import TruthMines.Results.FesenkoCentralZeros.EulerProduct
public import TruthMines.Results.FesenkoCentralZeros.Horizontal
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind

/-!
# Vertical lines in the half-plane of absolute convergence
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField TruthMines.Core.NumberTheory
open Arith Artin ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

private theorem local_estimate {s : ℂ} (hs : 3 ≤ s.re) (v : FinPlace K) :
    1 ≤ ‖(1 - Dedekind.weight K s v.asIdeal)⁻¹‖ * stepFactor v.resPrime.val ^ 2 := by
  let p := v.resPrime.val
  let q := v.asIdeal.absNorm
  have hp : 2 ≤ p := v.resPrime.property.two_le
  have hpq : p ≤ q := by
    unfold q
    rw [FinPlace.absNorm_eq v]
    exact Nat.le_self_pow v.f_pos.ne' _
  have hq : 2 ≤ (q : ℝ) := by exact_mod_cast hp.trans hpq
  refine (sandwich p hp _ ?_).2
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, Dedekind.weight,
    Complex.norm_natCast_cpow_of_pos (show 0 < q by omega),
    Complex.neg_re, Real.rpow_neg (by positivity)]
  calc
    _ ≤ ((q : ℝ)^2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact (Real.rpow_natCast (q : ℝ) 2).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith))
    _ ≤ 1 / (p : ℝ)^2 := by rw [← one_div]; gcongr
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

theorem zeta_lower_bound {s : ℂ} (hs : 3 ≤ s.re) :
    1 / (2 : ℝ)^(2 * Module.finrank ℚ K) ≤ ‖meromorphicZeta (poleCleared K) s‖ := by
  have hn : s - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rintro rfl
    norm_num at hs
  rw [meromorphicZeta, (pole_cleared_spec K).eqOn s (by linarith), mul_div_cancel_left₀ _ hn]
  have ht : Tendsto (fun S : Finset (FinPlace K) ↦
      ∏ v ∈ S, ‖(1 - Dedekind.weight K s v.asIdeal)⁻¹‖)
      atTop (𝓝 ‖dedekindZeta K s‖) := by
    simp_rw [← norm_prod]
    exact (Dedekind.euler K (s := s) (by linarith)).norm
  rw [div_le_iff₀ (by positivity)]
  refine ge_of_tendsto (ht.mul_const _) (Eventually.of_forall fun S ↦ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_product S)
    (prod_nonneg fun v _ ↦ norm_nonneg ((1 - Dedekind.weight K s v.asIdeal)⁻¹)))
  rw [← prod_mul_distrib]
  exact one_le_prod₀ (fun v _ ↦ local_estimate K hs v)

end TruthMines.Results.FesenkoCentralZeros
