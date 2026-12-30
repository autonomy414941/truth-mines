module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Mollifier
public import TruthMines.Results.TwistClusters.Damping

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A horizontal translation of just the reciprocal factor -/

open HybridDensity.LogFree

variable {d m : ℕ} {F : Family d} {S : Finset Twist} {P : Cutoff}
  {Q B H : ℝ} {s : ℂ}

private def drift (F : Family d) (P : Cutoff) (Q : ℝ) (S : Finset Twist) (s z : ℂ) :=
  vec S fun i => F.L i s * M F P Q 0 i (s - z/(Real.log Q:ℂ))

private theorem drift_diff (F : Family d) (P : Cutoff) (Q : ℝ) (S : Finset Twist) (s : ℂ) :
    Differentiable ℂ (drift F P Q S s) := by
  unfold drift
  refine vec_diff (f := fun i z => F.L i s * M F P Q 0 i (s-z/(Real.log Q:ℂ))) ?_
  intro i _
  exact ((differentiable_moll _ _ _).comp
    ((differentiable_const s).sub (differentiable_id.div_const _))).const_mul _

private theorem drift_crude (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q)
    (S : Finset Twist) (hs : 0 ≤ s.re) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖drift F P Q S s z‖ ≤ C * Real.exp (P.b*z.re) := by
  let W := weightTwo F.b * (Q ^ P.b)^2
  have hw : 0 ≤ W := mul_nonneg (weightTwo_nonneg _) (sq_nonneg _)
  refine ⟨W * ‖vec S (fun i => F.L i s)‖,fun z hz => ?_⟩
  rw [mul_right_comm]
  apply vec_mul_le (by positivity)
  intro i _
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (M_type hf P hQ 0 i hs hz) (norm_nonneg _)

private theorem drift_value (F : Family d) (P : Cutoff) (Q H u : ℝ) (S : Finset Twist) (s : ℂ) :
    drift F P Q S s (line H u) =
      vec S fun i => F.L i s * M F P Q u i (s - (H / Real.log Q : ℝ)) := by
  unfold drift
  refine congrArg (vec S) (funext fun i => ?_)
  rw [line,add_div,← sub_sub,← ofReal_div,M_translate]

theorem translate (hf : F.Admissible) (hQ : 1 < Q) (hs : 0 ≤ s.re)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (u : ℝ)
    (h : ∀ v : ℝ, ‖vec S (fun i => G F P Q v i s)‖ ≤ B * (1+|v|)^m) :
    ‖vec S (fun i => F.L i s * M F P Q u i (s - (H / Real.log Q : ℝ)))‖ ≤
      B * (2^m * (1+H)^m * Real.exp (P.b*H)) * (1+|u|)^m := by
  obtain ⟨C,hC⟩ := drift_crude hf P hQ S hs
  have hv (v : ℝ) : ‖drift F P Q S s (v * I)‖ ≤ B * (1+|v|)^m := by
    have he := drift_value F P Q 0 v S s
    simp only [line,ofReal_zero,zero_add,zero_div,sub_zero] at he
    rw [he]
    exact h v
  have hp := type_estimate (drift_diff _ _ _ _ _) hB hC hv
    (show 0 ≤ (line H u).re by simpa)
  rw [drift_value,line_re] at hp
  have hn : ‖1+line H u‖ ≤ (1+H)*(1+|u|) := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [add_re,add_im,line_re,line_im,one_re,one_im,zero_add,abs_of_nonneg
      (show 0 ≤ 1+H by linarith)]
    nlinarith [mul_nonneg hH (abs_nonneg u)]
  refine hp.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn m) (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end TruthMines.Results.TwistClusters
