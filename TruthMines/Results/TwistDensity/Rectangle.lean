module

public import TruthMines.Results.TwistDensity.Window
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.PolynomialMean
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RectangularMean

/-! # Mean squares on rectangles for separated variable parts -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic
open Finset MeasureTheory Complex
open scoped Classical

def cost (B : Box) (N : ℕ) (σ : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((n : ℝ) + B.L * (B.H + 1)) * ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)

def rect (B : Box) (σ : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ x in Set.Icc σ 2, ∫ y in Set.Icc (-(B.H + 1)) (B.H + 1),
    ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ 2

theorem rect_nonneg (B : Box) (σ : ℝ) (f : ℂ → ℂ) : 0 ≤ rect B σ f :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

private theorem vertical_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Box) (N : ℕ) (a : ℕ → ℂ) (x σ : ℝ), σ ≤ x →
      (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Set.Icc (-(B.H + 1)) (B.H + 1),
          ‖inghamPolynomial χ N a ((x : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ C * cost B N σ a := by
  obtain ⟨C,hC,h⟩ := box_hybrid_sieve
  refine ⟨C,hC,?_⟩
  intro B N a x σ hx
  let b (n : ℕ) := a n * (n : ℂ) ^ (-(x : ℂ))
  have he (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
      inghamPolynomial χ N a ((x : ℂ) + (t : ℂ) * I) =
        ∑ n ∈ Icc 1 N, b n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    unfold inghamPolynomial b
    refine sum_congr rfl fun n hn => ?_
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)
    rw [neg_add, cpow_add _ _ hn', neg_mul]
    ring
  simp_rw [he]
  have hH := B.width
  have hL := B.one_le
  refine (h B N _ (by linarith : 1 ≤ B.H + 1) b).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hn0 : (0 : ℝ) < n := by linarith
  unfold b
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
    neg_re, ofReal_re, mul_pow, ← Real.rpow_two ((n : ℝ) ^ (-x)), ← Real.rpow_mul hn0.le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    (by positivity)

theorem rect_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Box) (N : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ 1 → ∀ a : ℕ → ℂ,
      (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        rect B σ (inghamPolynomial χ N a)) ≤ C * cost B N σ a := by
  obtain ⟨C,hC,h⟩ := vertical_mean
  refine ⟨2 * C,by positivity,?_⟩
  intro B N σ hσ hσ' a
  let F (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
    ∫ y in Set.Icc (-(B.H + 1)) (B.H + 1),
      ‖inghamPolynomial χ N a ((x : ℂ) + (y : ℂ) * I)‖ ^ 2
  have hi (q : ℕ) (χ : DirichletCharacter ℂ q) : IntegrableOn (F q χ) (Set.Icc σ 2) :=
    ingham_integrable_rectangle_section _ (continuous_inghamPolynomial _ _ _) _ _ _ _
  let G (x : ℝ) := ∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F q χ x
  have hg : IntegrableOn G (Set.Icc σ 2) := integrable_finsetSum _ fun q _ =>
    integrable_finsetSum _ fun χ _ => hi q χ
  have he : (∫ x in Set.Icc σ 2, G x) =
      ∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        rect B σ (inghamPolynomial χ N a) := by
    unfold G
    rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun χ _ => hi q χ)]
    exact sum_congr rfl fun q _ => integral_finsetSum _ fun χ _ => hi q χ
  rw [← he]
  refine (setIntegral_mono_on hg (integrableOn_const (measure_Icc_lt_top.ne))
    measurableSet_Icc (fun x hx => h B N a x σ hx.1)).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), mul_assoc]
  have hH := B.width
  have hL := B.one_le
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold cost; positivity)

end TruthMines.Results.TwistDensity
