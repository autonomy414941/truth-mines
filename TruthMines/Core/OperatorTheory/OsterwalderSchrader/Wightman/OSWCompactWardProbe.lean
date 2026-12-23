module


public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators

namespace OSWCompactWard

section Compact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

private theorem mul_supported_continuous_integrable {D g : E→ℂ} {U : Set E}
    (hU : IsOpen U) (hD : ContinuousOn D U) (hg : Continuous g)
    (hS : tsupport g ⊆ U) (hK : HasCompactSupport g) :
    Integrable (fun x => D x*g x) μ := by
  have hc : Continuous (fun x => D x*g x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x∈U
    · exact ((hD x hx).continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
    · have hx' : x∉tsupport g := fun hh => hx (hS hh)
      have he : (fun y => D y*g y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx'] with y hy
        have hy' : g y=0 := image_eq_zero_of_notMem_tsupport hy
        simp [hy']
      exact continuousAt_const.congr he.symm
  apply hc.integrable_of_hasCompactSupport
  exact hK.mono' (fun x hx => by
    have hx' : g x≠0 := fun hz => hx (by simp [hz])
    exact subset_closure hx')

private theorem mul_tsupport_subset_right (a f : E→ℂ) : tsupport (fun x=>a x*f x) ⊆ tsupport f :=
  closure_minimal (fun x hx => subset_closure (show x∈Function.support f from
    fun h => hx (by simp [h]))) (isClosed_tsupport f)

private theorem directional_fderiv_tsupport_subset (f : E→ℂ) (v : E) :
    tsupport (fun x => fderiv ℝ f x v) ⊆ tsupport f :=
  closure_minimal (fun x hx => (support_fderiv_subset ℝ) (show x∈Function.support (fderiv ℝ f)
    from fun h => hx (by simp [h]))) (isClosed_tsupport f)

end Compact

/-- Pairing a compact smooth arbitrary test against a smooth function
on an open neighborhood uses ordinary coordinate integration by parts.
If each affine coefficient is constant in its differentiation direction,
the integrated Ward identity has no divergence term. -/
theorem compact_test_ward
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {μ : Measure E} [μ.IsAddHaarMeasure] {D f : E→ℂ} {U : Set E}
    (hU : IsOpen U) (hD : ContDiffOn ℝ 1 D U) (hf : ContDiff ℝ 1 f)
    (hS : tsupport f ⊆ U) (hK : HasCompactSupport f)
    (v : ι→E) (a : ι→E→ℝ) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (haz : ∀ i x, fderiv ℝ (a i) x (v i)=0)
    (hW : ∀ x∈U, fderiv ℝ D x (∑ i, a i x • v i)=0) :
    (∫ x, D x * ∑ i, (a i x:ℂ) * fderiv ℝ f x (v i) ∂μ)=0 := by
  let c (i : ι) (x : E) : ℂ := a i x
  have hc (i : ι) : ContDiff ℝ 1 (c i) := Complex.ofRealCLM.contDiff.comp (ha i)
  let g (i : ι) (x : E) : ℂ := c i x*f x
  have hgs (i : ι) : tsupport (g i) ⊆ tsupport f := mul_tsupport_subset_right (c i) f
  have hg (i : ι) : ContDiff ℝ 1 (g i) := (hc i).mul hf
  have hgk (i : ι) : HasCompactSupport (g i) := hK.mono' (subset_closure.trans (hgs i))
  have hgc (i : ι) (x : E) : fderiv ℝ (g i) x (v i)=c i x*fderiv ℝ f x (v i) := by
    have hd (j : ι) : Differentiable ℝ (a j) := (ha j).differentiable (by decide)
    have hdc : fderiv ℝ (c i) x (v i)=0 := by
      have H := Complex.ofRealCLM.hasFDerivAt.comp x (hd i x).hasFDerivAt
      rw [show fderiv ℝ (c i) x=Complex.ofRealCLM.comp (fderiv ℝ (a i) x) from H.fderiv]
      simp [haz]
    have H := ((hc i).differentiable (by decide) x).hasFDerivAt.mul
      ((hf.differentiable (by decide) x).hasFDerivAt)
    rw [show fderiv ℝ (g i) x=_ from H.fderiv]
    simp [hdc, mul_comm]
  have hLd (i : ι) : ContinuousOn (fun x => fderiv ℝ D x (v i)) U :=
    (ContinuousLinearMap.apply ℝ ℂ (v i)).continuous.comp_continuousOn
      (hD.continuousOn_fderiv_of_isOpen hU (by decide))
  have hRd (i : ι) : Continuous (fun x => fderiv ℝ (g i) x (v i)) :=
    (ContinuousLinearMap.apply ℝ ℂ (v i)).continuous.comp ((hg i).continuous_fderiv (by decide))
  have hL (i : ι) : Integrable (fun x =>fderiv ℝ D x (v i)*g i x) μ :=
    mul_supported_continuous_integrable hU (hLd i) (hg i).continuous ((hgs i).trans hS) (hgk i)
  have hR (i : ι) : Integrable (fun x =>D x*fderiv ℝ (g i) x (v i)) μ := by
    have hs := (directional_fderiv_tsupport_subset (g i) (v i)).trans (hgs i)
    exact mul_supported_continuous_integrable hU hD.continuousOn (hRd i) (hs.trans hS)
      (hK.mono' (subset_closure.trans hs))
  have hIBP (i : ι) :
      (∫ x,D x*fderiv ℝ (g i) x (v i) ∂μ) =
      -∫ x,fderiv ℝ D x (v i)*g i x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hL i) (hR i)
      (mul_supported_continuous_integrable hU hD.continuousOn (hg i).continuous
        ((hgs i).trans hS) (hgk i))
      (fun x hx => (hD.differentiableOn (by decide) x (hS (hgs i hx))).differentiableAt
        (hU.mem_nhds (hS (hgs i hx))))
      (fun x _ => (hg i).differentiable (by decide) x)
  calc
    (∫ x,D x*∑ i,(a i x:ℂ)*fderiv ℝ f x (v i) ∂μ) =
        ∫ x,∑ i,D x*fderiv ℝ (g i) x (v i) ∂μ := by simp only [←hgc,Finset.mul_sum,c]
    _ = ∑ i,∫ x,D x*fderiv ℝ (g i) x (v i) ∂μ := integral_finsetSum _ (fun i _ => hR i)
    _ = -(∑ i,∫ x,fderiv ℝ D x (v i)*g i x ∂μ) := by
      simp only [hIBP,Finset.sum_neg_distrib]
    _ = -∫ x,∑ i,fderiv ℝ D x (v i)*g i x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => hL i)]
    _ = 0 := by
      have hZ (x : E) : ∑ i,fderiv ℝ D x (v i)*g i x=0 := by
        by_cases hx : x∈U
        · have e := hW x hx
          simp only [map_sum,map_smul,Complex.real_smul] at e
          have hh : (∑ i, fderiv ℝ D x (v i)*g i x) =
              (∑ i,(a i x:ℂ)*fderiv ℝ D x (v i))*f x := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            simp [g,c]
            ring
          rw [hh,e,zero_mul]
        · have hfx : f x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (hS h))
          simp [g,hfx]
      simp only [hZ,integral_zero,neg_zero]

end OSWCompactWard
