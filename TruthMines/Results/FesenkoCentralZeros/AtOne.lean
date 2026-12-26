module

public import TruthMines.Results.FesenkoCentralZeros.Components
public import TruthMines.Results.FesenkoCentralZeros.Horizontal

/-!
# Orders of the actual first-calculation factors
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open Complex NumberField NumberField.InfinitePlace
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K]

private theorem invert_analytic {f : ℂ → ℂ} {s : ℂ} (hf : Differentiable ℂ (fun t ↦ (f t)⁻¹))
    (hn : f s ≠ 0) : AnalyticAt ℂ f s := by
  simpa only [Pi.inv_def, inv_inv] using (hf.analyticAt s).inv (inv_ne_zero hn)

private theorem horizontal_weight (K : Type) [Field K] [NumberField K] :
    AnalyticAt ℂ (fun s : ℂ ↦ ((|discr K| : ℤ) : ℂ)^((s/2)/2) *
      Gammaℝ (s/2) ^ nrRealPlaces K * Gammaℂ (s/2) ^ nrComplexPlaces K /
      (s/2 - 1)) 1 := by
  have hn : ((|discr K| : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))
  have hr : AnalyticAt ℂ Gammaℝ (1/2) :=
    invert_analytic differentiable_Gammaℝ_inv (Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hc : AnalyticAt ℂ Gammaℂ (1/2) := by
    refine invert_analytic differentiable_Gammaℂ_inv ?_
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by norm_num))
      (Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have ha : AnalyticAt ℂ (fun s : ℂ ↦ s/2) 1 := analyticAt_id.div_const
  exact (((analytic_pow hn ((differentiable_id.div_const _).div_const _) 1).mul
    ((hr.comp (f := fun s ↦ s/2) ha).pow _)).mul
      ((hc.comp (f := fun s ↦ s/2) ha).pow _)).div (ha.sub analyticAt_const) (by norm_num)

theorem horizontal_zeros {D : ℕ} (h : ℕ) (ht : TwistFactors K D) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ),
      horizontal K h s = (s-1)^(4*D*h) * H s := by
  obtain ⟨R, hR, he⟩ := horizontal_order ht
  refine ⟨_, ((horizontal_weight K).mul hR).pow (2*h), ?_⟩
  filter_upwards [he] with s hs
  simp only [horizontal, meromorphicZeta, hs, Pi.pow_apply, Pi.mul_apply]
  rw [show 4*D*h = 2*D*(2*h) by ring, pow_mul (s-1) (2*D)]
  rw [← mul_pow]
  congr 1
  ring

theorem shifted_analytic (K : Type) [Field K] [NumberField K] :
    AnalyticAt ℂ (fun s : ℂ ↦ meromorphicZeta (poleCleared K) (s-1)) 1 := by
  have ha : AnalyticAt ℂ (fun s : ℂ ↦ s-1) 1 := analyticAt_id.sub analyticAt_const
  exact (((pole_cleared_spec K).entire.analyticAt _).comp (f := fun s ↦ s-1) ha).div
    (ha.sub analyticAt_const) (by norm_num)

theorem vertical_poles {c : ℝ} {F : ℂ → ℂ} {J : ℕ} {q : Fin J → ℕ} {m : ℕ}
    (K : Type) [Field K] [NumberField K] (hc : 0 < c) (hq : ∀ i, 1 < q i)
    (hf : AnalyticAt ℂ F 1) (hm : analyticOrderAt F 1 = m) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ ∀ᶠ s in 𝓝 (1 : ℂ),
      unitCorrected K c q F s = G s / (s-1)^(2*(J+m+1)) := by
  obtain ⟨f, hfa, hfn, hfe⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  obtain ⟨g, hga, hgn, hge⟩ := component_order hq
  have he : AnalyticAt ℂ (fun s : ℂ ↦ (c : ℂ)^(1-s)) 1 :=
    analytic_pow (ofReal_ne_zero.mpr hc.ne') ((differentiable_const _).sub differentiable_id) _
  have hz := (pole_cleared_spec K).entire.analyticAt 1
  refine ⟨_, he.mul ((hz.div (hga.mul hfa) (mul_ne_zero hgn hfn)).pow 2), ?_, ?_⟩
  · exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hc.ne')))
      (pow_ne_zero 2 (div_ne_zero (pole_cleared_spec K).one_ne_zero
        (mul_ne_zero hgn hfn)))
  filter_upwards [hfe, hge] with s hs hs'
  simp only [unitCorrected, meromorphicZeta, hs, hs', smul_eq_mul,
    Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [mul_comm 2, pow_mul (s-1) (J+m+1)]
  simp only [pow_add, pow_one, div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

end TruthMines.Results.FesenkoCentralZeros
