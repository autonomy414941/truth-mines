module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Riesz inversion on a neighborhood crossing real part one -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff poly smoothIntegrand smooth_right)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im vertical_pole intBound norm_vertical_le)

open HybridDensity Complex Finset MeasureTheory
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Nat

def edgeConstant (k : ℕ) (ξ : ℝ) := (k ! : ℝ) * (4 / ξ)^k

theorem edgeConstant_pos (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < edgeConstant k ξ := by
  unfold edgeConstant
  positivity

private theorem edge_decay {k m : ℕ} (hk : m+2 ≤ k)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) {z : ℂ} (hz : ξ/2 - 1 ≤ z.re)
    {f : ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B * (1 + |z.im|)^m) :
    ‖f * rieszNumerator k z‖ ≤ B * edgeConstant k ξ / (1 + |z.im|)^2 := by
  have hu : 2 ≤ 4/ξ := (le_div_iff₀ hξ).mpr (by linarith)
  have he : 2/(4/ξ) ≤ 1 + z.re := by rw [div_div_eq_mul_div]; linarith
  have hn : ‖rieszNumerator k z‖ ≤ edgeConstant k ξ / (1 + |z.im|)^(m+2) :=
    (norm_riesz_margin k hu he).trans
      (div_le_div_of_nonneg_left (edgeConstant_pos k hξ).le (by positivity)
        (pow_le_pow_right₀ (by simp) hk))
  rw [norm_mul]
  refine (mul_le_mul hf hn (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [pow_add]
  field_simp

theorem edge_smooth {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    {a : ℕ → ℂ} (ha : a 0 = 0) (hser : ∀ w : ℂ, 1 < w.re → LSeriesHasSum a w (F w))
    {N k m : ℕ} (hk : m+2 ≤ k) {Y : ℝ} (hY : 1 ≤ Y) (hN : Y ≤ N)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4)
    {s : ℂ} (hs : 1-ξ/2 ≤ s.re) (hs' : s.re ≤ 1+ξ/2)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z : ℂ, ξ - s.re ≤ z.re → z.re ≤ 2 → ‖F (s+z)‖ ≤ B * (1+|z.im|)^m) :
    ‖poly a N (cutoff k Y) s - F s‖ ≤
      intBound * (2 * (Y^(ξ-s.re) * B * edgeConstant k ξ)) := by
  let H := fun z : ℂ => (Y:ℂ)^z * F (s+z) * rieszNumerator k z
  have hY0 : 0 < Y := by linarith
  have hc := edgeConstant_pos k hξ
  have hd : DifferentiableOn ℂ H {z : ℂ | ξ - s.re ≤ z.re ∧ z.re ≤ 2} := by
    exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY0.ne'))).mul
      (hf.comp ((differentiable_const s).add differentiable_id))).differentiableOn.mul
        ((differentiableOn_rieszNumerator k).mono fun z hz => show -1 < z.re by linarith [hz.1])
  have hbound (z : ℂ) (hz : ξ - s.re ≤ z.re) (hz' : z.re ≤ 2) :
      ‖H z‖ ≤ Y ^ z.re * B * edgeConstant k ξ / (1 + |z.im|)^2 := by
    refine edge_decay hk hξ hξ' (by linarith) (by positivity) ?_
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hY0,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg z hz hz') (by positivity)
  have hright := (smooth_right ha hser (by omega : 2 ≤ k) hY0 hN
    (by linarith : 0 ≤ s.re)).2
  have hv := vertical_pole (a := ξ-s.re) (b := 2) (p := 0) (by simp; linarith)
    (by simp; linarith) (by norm_num) hd
    (by positivity : 0 ≤ Y ^ 2 * B * edgeConstant k ξ) (fun z hz hz' => by
      refine (hbound z hz hz').trans ?_
      have hp := Real.rpow_le_rpow_of_exponent_le hY hz'
      rw [Real.rpow_ofNat] at hp
      gcongr)
  have heq : smoothIntegrand F k s Y = fun z => H z / (z-0) := by
    funext z
    rw [smoothIntegrand, rieszMellinKernel_eq,← mul_div_assoc,sub_zero]
  have h0 : H 0 = F s := by simp [H,riesz_at_zero]
  rw [← hright,heq,hv,h0,add_sub_cancel_right]
  apply norm_vertical_le
  intro t
  let z := line (ξ-s.re) t
  have hz : z.re = ξ-s.re := line_re _ _
  have him : z.im = t := line_im _ _
  have hn : 1/2 ≤ ‖z‖ := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have hb := hbound z hz.ge (by linarith)
  rw [hz,him] at hb
  rw [sub_zero,norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0:ℝ) < 1/2) hn).trans ?_
  refine (div_le_div_of_nonneg_right hb (by norm_num)).trans (le_of_eq ?_)
  ring

end TruthMines.Results.HybridDensity.LogFree
