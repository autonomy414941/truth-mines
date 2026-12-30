module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Mirror
public import TruthMines.Results.CuspidalDensity.Tail

/-! # Move the finite Dirichlet polynomials back to the short line -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {q : Scale} {u v : ℕ → ℂ} {N δ T e R t : ℝ} {M : ℕ} {s : ℂ} {V : ℂ → ℂ}

theorem initial_uniform (q : Scale) (u v : ℕ → ℂ) (N : ℝ) (s : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → ‖initial q u v N (s+w)‖ ≤ C := by
  refine ⟨∑ a ∈ q.box N, ‖pairTerm q u v s a‖, sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro w hw
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [pair_norm,pair_norm,add_re]
  have := mass_pos a
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (q.one_le _) (by linarith)) (by positivity)

theorem TestBound.poly_shift (hv : TestBound V T e δ R t M)
    (hT : 1 ≤ T) (he : 0 ≤ e) (hδ : 0 < δ) (hr : δ ≤ R)
    (q : Scale) (u v : ℕ → ℂ) (N : ℝ) (s : ℂ) :
    Integrable (fun y : ℝ => weighted V s (initial q u v N) (line δ y)) ∧
    Integrable (fun y : ℝ => weighted V s (initial q u v N) (line R y)) ∧
    verticalIntegral (weighted V s (initial q u v N)) δ =
      verticalIntegral (weighted V s (initial q u v N)) R := by
  have h0 : 0 ≤ T := by linarith
  have hn (w : ℂ) (h : δ ≤ w.re) : δ ≤ ‖w‖ := h.trans (re_le_norm w)
  have hd : DifferentiableOn ℂ (weighted V s (initial q u v N))
      {w | δ ≤ w.re ∧ w.re ≤ R} :=
    (hv.1.mul (((initial_differentiable q u v N).comp
      ((differentiable_const s).add differentiable_id)).differentiableOn)).div
      differentiableOn_id (fun w hw => norm_pos_iff.mp (hδ.trans_le (hn w hw.1)))
  obtain ⟨C,hC,hc⟩ := initial_uniform q u v N s
  let B := T ^ (e/2*R+δ) * (1+|t|)^M * C / δ
  refine vertical_shift_regular hr (show 0 ≤ B by unfold B; positivity) hd ?_
  intro w hl hu
  rw [weighted,norm_div,norm_mul]
  have hh := (hv.2 w hl hu).trans (show _ ≤
      T ^ (e/2*R+δ) * (1+|t|)^M / (1+|w.im|)^2 by gcongr)
  refine (div_le_div_of_nonneg_left (by positivity) hδ (hn w hl)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul hh (hc w (hδ.le.trans hl))
    (by positivity) (by positivity)) hδ.le).trans ?_
  exact le_of_eq (by unfold B; ring)

theorem TestBound.poly_line (hv : TestBound V T e δ R t M)
    (hT : 1 ≤ T) (hδ : 0 < δ) (hr : δ ≤ R)
    (q : Scale) (u v : ℕ → ℂ) (N : ℝ) (s : ℂ) (y : ℝ) :
    ‖weighted V s (initial q u v N) (line δ y)‖ ≤
      T ^ (e/2*δ+δ) * (1+|t|)^M / δ / (1+|y|)^2 *
        ‖initial q u v N (s + line δ y)‖ := by
  have h0 : 0 ≤ T := by linarith
  have hh := hv.2 (line δ y) (line_re _ _).ge ((line_re _ _).le.trans hr)
  rw [line_re,line_im] at hh
  have hl : δ ≤ ‖line δ y‖ := (line_re _ _).ge.trans (re_le_norm _)
  rw [weighted,norm_div,norm_mul,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (div_le_div_of_nonneg_left (norm_nonneg _) hδ hl).trans ?_
  exact (div_le_div_of_nonneg_right hh hδ.le).trans (le_of_eq (by ring))

end TruthMines.Results.CuspidalDensity
