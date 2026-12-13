module

public import TruthMines.MahlerPeriods.QuotientGerms
public import TruthMines.MahlerPeriods.Regular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Rational germs and the power map at algebraic points
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Topology Polynomial

variable {q : ℕ} {a : qbar}

theorem eventually_aeval_ne {P : Polynomial qbar} (hp : P ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, aeval w P ≠ (0 : ℂ) := by
  simp only [aeval_def, ← eval_map]
  exact (eventually_eval_ne_zero_cofinite (Polynomial.map_ne_zero hp)).filter_mono
    (nhdsNE_le_cofinite z)

theorem punctured_pow (hq : 0 < q) (z : ℂ) :
    Tendsto (fun w : ℂ => w ^ q) (𝓝[≠] z) (𝓝[≠] (z ^ q)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_pow z q).continuousWithinAt, ?_⟩
  have h := (eventually_eval_ne_zero_cofinite (X_pow_sub_C_ne_zero hq (z ^ q))).filter_mono
    (nhdsNE_le_cofinite z)
  simpa [sub_eq_zero] using h

theorem taylorOver_polynomial {K : Subfield ℂ} (hk : ∀ a : qbar, (a : ℂ) ∈ K)
    (P : Polynomial qbar) (a : qbar) :
    TaylorOver K a (fun z => aeval z P) := by
  refine ⟨P.differentiable_aeval.analyticAt _, fun n => ?_⟩
  induction n generalizing P with
  | zero =>
    rw [iteratedDeriv_zero, aeval_def]
    change P.eval₂ (algebraMap qbar ℂ) (algebraMap qbar ℂ a) ∈ _
    rw [eval₂_at_apply]
    exact hk _
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun z : ℂ => aeval z P) = _ from
      funext (fun z : ℂ => P.deriv_aeval (x := z))]
    exact ih _

theorem taylorOver_power {K : Subfield ℂ} (hk : ∀ a : qbar, (a : ℂ) ∈ K)
    (q : ℕ) (a : qbar) :
    TaylorOver K a (fun z => z ^ q) := by
  have e : (fun z : ℂ => z ^ q) = (fun z : ℂ => aeval z (X ^ q : Polynomial qbar)) :=
    funext fun _ => (aeval_X_pow _).symm
  rw [e]
  exact taylorOver_polynomial hk _ a

theorem quotientOver_ratio [Sampling] (P Q : Polynomial qbar) (hQ : Q ≠ 0) (a : qbar) :
    QuotientOver approximationField.toSubfield a (fun z => aeval z P / aeval z Q) := by
  have hk (b : qbar) : (b : ℂ) ∈ approximationField.toSubfield :=
    approximationField.algebraMap_mem b
  refine ⟨_, _, taylorOver_polynomial hk P a, taylorOver_polynomial hk Q a, ?_⟩
  filter_upwards [eventually_aeval_ne hQ a] with z hz using ⟨hz, mul_div_cancel₀ _ hz⟩

end TruthMines.MahlerPeriods
