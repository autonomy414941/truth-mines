module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Ring

/-!
# Multivariable exponential series for theta coordinates
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open scoped ENNReal NNReal

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def expTerm (c : ι → ℂ) (u : ι → V →L[ℂ] ℂ) (n : ℕ) (i : ι) :=
  c i • ((NormedSpace.expSeries ℂ ℂ).compContinuousLinearMap (u i) n)

variable (c : ι → ℂ) (u : ι → V →L[ℂ] ℂ)
variable (h : ∀ r : ℝ, 0 ≤ r → Summable fun i => ‖c i‖ * Real.exp (‖u i‖ * r))

theorem expTerm_le (n : ℕ) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    ‖expTerm c u n i‖ * r^n ≤ ‖c i‖ * ((‖u i‖ * r)^n / n.factorial) := by
  unfold expTerm
  rw [norm_smul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      ((NormedSpace.expSeries ℂ ℂ).norm_compContinuousLinearMap_le (u i) n)
      (norm_nonneg _)) (pow_nonneg hr _)) ?_
  rw [NormedSpace.expSeries_eq_ofScalars,FormalMultilinearSeries.ofScalars_norm,
    norm_inv,Complex.norm_natCast,mul_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

include h

theorem expTerm_summable {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun p : ι × ℕ => ‖expTerm c u p.2 p.1‖ * r^p.2) := by
  let b := fun p : ι × ℕ => ‖c p.1‖ * ((‖u p.1‖ * r)^p.2 / p.2.factorial)
  have hb : Summable b := by
    have e (i : ι) : HasSum (fun n : ℕ => b (i,n)) (‖c i‖ * Real.exp (‖u i‖ * r)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (‖u i‖ * r)).mul_left _
    refine (summable_prod_of_nonneg (fun p => by change 0 ≤ b p;unfold b;positivity)).2
      ⟨fun i => (e i).summable,?_⟩
    exact (h r hr).congr (fun i => (e i).tsum_eq.symm)
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => expTerm_le c u _ _ hr) hb

theorem expTerm_column (n : ℕ) : Summable fun i => ‖expTerm c u n i‖ := by
  simpa using (expTerm_summable c u h (r := 1) zero_le_one).prod_symm.prod_factor n

theorem analytic_expSum (x : V) :
    AnalyticAt ℂ (fun y => ∑' i, c i * Complex.exp (u i y)) x := by
  let p : FormalMultilinearSeries ℂ V ℂ := fun n => ∑' i, expTerm c u n i
  have hp : p.radius = ∞ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (expTerm_summable c u h r.coe_nonneg).prod_symm.prod
    intro n
    change ‖∑' i, expTerm c u n i‖ * (r:ℝ)^n ≤ ∑' i, ‖expTerm c u n i‖ * (r:ℝ)^n
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (expTerm_column c u h n))
      (by positivity)
  have he : p.sum = fun y => ∑' i, c i * Complex.exp (u i y) := by
    funext y
    let a := fun (i : ι) (n : ℕ) => expTerm c u n i (fun _ => y)
    have ha : Summable (Function.uncurry a) := by
      refine Summable.of_norm_bounded (expTerm_summable c u h (norm_nonneg y)) ?_
      intro j
      exact ((expTerm c u j.2 j.1).le_opNorm (fun _ => y)).trans_eq (by simp)
    calc
      p.sum y = ∑' n, ∑' i, a i n := by
        apply tsum_congr
        intro n
        exact ContinuousMultilinearMap.tsum_eval (expTerm_column c u h n).of_norm _
      _ = ∑' i, ∑' n, a i n := ha.tsum_comm
      _ = _ := by
        apply tsum_congr
        intro i
        rw [Complex.exp_eq_exp_ℂ]
        exact ((NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (u i y)).mul_left (c i)).tsum_eq
  rw [← he]
  apply p.analyticOnNhd
  rw [hp]
  exact edist_lt_top _ _

end Theta

end

end TruthMines.MixedRamification
