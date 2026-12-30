module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Average
public import TruthMines.Results.HybridDensity.Reflection
import all TruthMines.Results.HybridDensity.Smoothing

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff poly smoothIntegrand smooth_right)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Riesz inversion with a logarithmically averaged length -/

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

namespace Smooth

variable {α ρ : ℝ} {m k N : ℕ} {s : ℂ} {f : ℂ → ℂ} {a : ℕ → ℂ}

def piece (a : ℕ → ℂ) (N k : ℕ) (s : ℂ) (ρ α w : ℝ) :=
  poly a N (cutoff k (len ρ α w)) s

def error (f : ℂ → ℂ) (k : ℕ) (s : ℂ) (ρ α y : ℝ) :=
  let z := line (-α) y
  avg ρ α z * (f (s+z) * rieszMellinKernel k z)

theorem int_piece (a : ℕ → ℂ) (N k : ℕ) (s : ℂ) (ρ α : ℝ) :
    Integrable (piece a N k s ρ α) unit := by
  have hc : Continuous (piece a N k s ρ α) := by
    unfold piece poly
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (continuous_ofReal.comp
      (show Continuous (fun w => cutoff k (len ρ α w) n) by
        unfold cutoff len; fun_prop (disch := intro; positivity)))
  exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self

theorem inversion (hf : Differentiable ℂ f) (hg : stripPolynomial f m)
    (ha : a 0 = 0) (hseries : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (f z))
    (hk : m+2 ≤ k) (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : Real.exp (ρ+1/α) ≤ N)
    (hs : 1/2 < s.re) (hs' : s.re ≤ 1) (hu : 1/8 ≤ s.re-α) (hu' : s.re-α < 1/2) :
    Integrable (error f k s ρ α) ∧
    (∫ w, piece a N k s ρ α w ∂unit) - f s =
      (2 * (Real.pi:ℂ))⁻¹ * ∫ y, error f k s ρ α y := by
  let H (y : ℝ) := f (s + line (-α) y) * rieszMellinKernel k (line (-α) y)
  have hint : Integrable H := by
    have h := (smooth_shift hf hg hk (le_refl (1:ℝ)) hs hs' hu hu').1
    simpa only [show s.re-α-s.re = -α by ring, smoothIntegrand, ofReal_one,one_cpow,
      one_mul] using h
  obtain ⟨hi,he⟩ := average_integral hρ hα hint
  refine ⟨hi,?_⟩
  have hconst : (∫ _w : ℝ, f s ∂unit) = f s := by simp [unit]
  have eq : (∫ w, piece a N k s ρ α w ∂unit) - f s =
      ∫ w, (piece a N k s ρ α w - f s) ∂unit := by
    rw [integral_sub (int_piece _ _ _ _ _ _) (integrable_const _),hconst]
  rw [eq]
  change _ = (2 * (Real.pi:ℂ))⁻¹ * ∫ y, avg ρ α (line (-α) y) * H y
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0:ℝ) 1) measurableSet_Ioc]
    with w hw
  obtain ⟨hW,hW'⟩ := len_bounds hρ hα hw
  have hv := (smooth_shift hf hg hk hW hs hs' hu hu').2
  have hp := (smooth_right ha hseries (by omega : 2 ≤ k) (len_pos ρ α w)
    (hW'.trans hN) (by linarith : 0 ≤ s.re)).2
  rw [hp,show s.re-α-s.re = -α by ring] at hv
  refine (sub_eq_of_eq_add hv).trans ?_
  unfold verticalIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [smoothIntegrand,len_pow,mul_assoc]
  rfl

end Smooth

end TruthMines.Results.TwistClusters
