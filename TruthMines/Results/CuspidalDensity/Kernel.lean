module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Contour estimates with a variable gap from minus one -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (smoothIntegrand)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

open scoped Nat

def decay (δ : ℝ) (k : ℕ) : ℝ := (k ! : ℝ) * (2 / δ) ^ k

theorem decay_pos {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : 0 < decay δ k := by
  unfold decay
  positivity

theorem kernel_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k l : ℕ} (hl : l ≤ k)
    {z : ℂ} (hz : δ - 1 ≤ z.re) :
    ‖rieszNumerator k z‖ ≤ decay δ k / (1 + |z.im|) ^ l := by
  have hK : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have he : (2 : ℝ) / (2 / δ) = δ := by field_simp [hδ.ne']
  exact norm_riesz_margin_decay hK hl (by rw [he]; linarith)

theorem kernel_mul {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {k m : ℕ} (hk : m + 2 ≤ k) {z : ℂ} (hz : δ - 1 ≤ z.re)
    {f : ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ‖f‖ ≤ B * (1 + |z.im|) ^ m) :
    ‖f * rieszNumerator k z‖ ≤ B * decay δ k / (1 + |z.im|) ^ 2 := by
  have hK : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have he : (2 : ℝ) / (2 / δ) = δ := by field_simp [hδ.ne']
  exact norm_riesz_margin_product hK hk (by rw [he]; linarith) hB hf

theorem smooth_zero_shift {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    {k m : ℕ} (hk : m + 2 ≤ k) {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs' : s.re ≤ 1)
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hf0 : F s = 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z : ℂ, 1 / 2 - s.re ≤ z.re → z.re ≤ 2 → ‖F (s + z)‖ ≤ B * (1 + |z.im|) ^ m)
    {Y : ℝ} (hY : 1 ≤ Y) :
    Integrable (fun t : ℝ => smoothIntegrand F k s Y (line (1 / 2 - s.re) t)) ∧
    verticalIntegral (smoothIntegrand F k s Y) 2 =
      verticalIntegral (smoothIntegrand F k s Y) (1 / 2 - s.re) := by
  let H := fun z : ℂ => (Y : ℂ) ^ z * F (s + z) * rieszNumerator k z
  have hY0 : 0 < Y := by linarith
  have hd : DifferentiableOn ℂ H {z : ℂ | 1 / 2 - s.re ≤ z.re ∧ z.re ≤ 2} := by
    exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY0.ne'))).mul
      (hf.comp ((differentiable_const s).add differentiable_id))).differentiableOn.mul
        ((differentiableOn_rieszNumerator k).mono fun z hz => show -1 < z.re by linarith [hz.1])
  have hb (z : ℂ) (hz : 1 / 2 - s.re ≤ z.re) (hz' : z.re ≤ 2) :
      ‖H z‖ ≤ Y ^ z.re * B * decay δ k / (1 + |z.im|) ^ 2 := by
    refine kernel_mul hδ (by linarith) hk (by linarith) (by positivity) ?_
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hY0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg z hz hz') (by positivity)
  have hD := decay_pos hδ k
  have hbound (z : ℂ) (hz : 1 / 2 - s.re ≤ z.re) (hz' : z.re ≤ 2) :
      ‖H z‖ ≤ Y ^ (2:ℝ) * B * decay δ k / (1 + |z.im|) ^ 2 := by
    refine (hb z hz hz').trans ?_
    gcongr
  obtain ⟨hi,_,he⟩ := vertical_shift_single_pole (F := H) (by linarith)
    (by linarith) (by norm_num) (by positivity) hd hbound
  have heq : smoothIntegrand F k s Y = fun z => H z / z := by
    funext z
    rw [smoothIntegrand, rieszMellinKernel_eq, ← mul_div_assoc]
  have hzero : H 0 = 0 := by simp [H,hf0]
  rw [heq, he, hzero, add_zero]
  exact ⟨hi,rfl⟩

end TruthMines.Results.CuspidalDensity
