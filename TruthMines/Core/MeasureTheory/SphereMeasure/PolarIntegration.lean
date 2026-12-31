/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.SphereMeasure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Actual polar integration and derivatives of sphere/ball integrals

The sphere measure is Mathlib's Euclidean Haar surface measure
`volume.toSphere`, and the radial density is its native polar density.
No externally chosen boundary functional occurs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Core.MeasureTheory.SphereMeasure

variable {n : ℕ}

abbrev UnitSphere (n : ℕ) := sphere (0 : (EuclideanSpace ℝ (Fin n))) 1
abbrev surfaceMeasure (n : ℕ) : Measure (UnitSphere n) := (volume : Measure ((EuclideanSpace ℝ (Fin n)))).toSphere

/-- Sphere integral after the actual scaling parametrization x=rw,
without the radial surface Jacobian factor. -/
def sphereIntegral (f : (EuclideanSpace ℝ (Fin n)) → ℝ) (r : ℝ) : ℝ :=
  ∫ w : UnitSphere n, f (r • (w:(EuclideanSpace ℝ (Fin n)))) ∂surfaceMeasure n

/-- The unnormalized physical sphere surface integral. -/
def sphereSurfaceIntegral (f : (EuclideanSpace ℝ (Fin n)) → ℝ) (r : ℝ) : ℝ :=
  r^(n-1) * sphereIntegral f r

/-- Polar Fubini formula for a Bochner-integrable real function. -/
theorem integral_polar (hn : 0 < n) {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0:ℝ), r^(n-1) * sphereIntegral f r := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial ((EuclideanSpace ℝ (Fin n))) := inferInstance
  let e := homeomorphUnitSphereProd ((EuclideanSpace ℝ (Fin n)))
  let g : UnitSphere n × Ioi (0:ℝ) → ℝ := fun z => f (e.symm z).val
  have he := (volume : Measure ((EuclideanSpace ℝ (Fin n)))).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ ((EuclideanSpace ℝ (Fin n))) = n by simp [E]] at he
  have hf' : Integrable (fun x : ({(0:(EuclideanSpace ℝ (Fin n)))}ᶜ : Set ((EuclideanSpace ℝ (Fin n)))) => f x.val)
      ((volume : Measure ((EuclideanSpace ℝ (Fin n)))).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have he' : MeasurePreserving e (volume.comap Subtype.val)
      ((surfaceMeasure n).prod (.volumeIoiPow (n-1))) := he
  have hcomp : g ∘ e = fun x : ({(0:(EuclideanSpace ℝ (Fin n)))}ᶜ : Set ((EuclideanSpace ℝ (Fin n)))) => f x.val := by
    funext x
    simp [g]
  have hg : Integrable g ((surfaceMeasure n).prod (.volumeIoiPow (n-1))) := by
    apply (he'.integrable_comp_emb e.measurableEmbedding).mp
    rw [hcomp]
    exact hf'
  calc
    ∫ x, f x = ∫ x : ({(0:(EuclideanSpace ℝ (Fin n)))}ᶜ : Set ((EuclideanSpace ℝ (Fin n)))), f x.val ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ z, g z ∂(surfaceMeasure n).prod (.volumeIoiPow (n-1)) := by
      have h := he'.integral_comp e.measurableEmbedding g
      change (∫ x : ({(0:(EuclideanSpace ℝ (Fin n)))}ᶜ : Set ((EuclideanSpace ℝ (Fin n)))), (g ∘ e) x ∂volume.comap Subtype.val) = _ at h
      rw [hcomp] at h
      exact h
    _ = ∫ r : Ioi (0:ℝ), (∫ w : UnitSphere n, g (w,r) ∂surfaceMeasure n)
        ∂Measure.volumeIoiPow (n-1) := integral_prod_symm g hg
    _ = _ := by
      rw [Measure.volumeIoiPow,integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul]
      trans ∫ r : Ioi (0:ℝ), sphereSurfaceIntegral f r ∂volume.comap Subtype.val
      · apply integral_congr_ae
        filter_upwards with r
        rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.property) _)]
        rfl
      · exact integral_subtype_comap measurableSet_Ioi (sphereSurfaceIntegral f)

/-- Sphere integration preserves continuity of a globally continuous
integrand under radial scaling. -/
theorem continuous_sphereIntegral {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hf : Continuous f) :
    Continuous (sphereIntegral f) := by
  unfold sphereIntegral
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
  · exact (hf.comp (continuous_fst.smul
      (continuous_subtype_val.comp continuous_snd))).continuousOn
  · simp

/-- Differentiate the sphere integral in the radial variable, using the
genuine derivative of the Euclidean integrand. Compactness provides a
dominating bound for the parametric integral theorem. -/
theorem hasDerivAt_sphereIntegral {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    HasDerivAt (sphereIntegral f)
      (∫ w : UnitSphere n, fderiv ℝ f (r • (w:(EuclideanSpace ℝ (Fin n)))) w ∂surfaceMeasure n) r := by
  let F (s : ℝ) (w : UnitSphere n) := f (s • (w:(EuclideanSpace ℝ (Fin n))))
  let F' (s : ℝ) (w : UnitSphere n) := fderiv ℝ f (s • (w:(EuclideanSpace ℝ (Fin n)))) w
  have hF (s : ℝ) : Continuous (F s) := by
    have hsc : Continuous (fun w : UnitSphere n => s • (w:(EuclideanSpace ℝ (Fin n)))) :=
      (continuous_const : Continuous (fun _ : UnitSphere n => s)).smul continuous_subtype_val
    exact hf.continuous.comp hsc
  have hc : Continuous (fun z : ℝ × UnitSphere n => F' z.1 z.2) :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
        (continuous_subtype_val.comp continuous_snd)
  have hd (s : ℝ) (w : UnitSphere n) : HasDerivAt (fun t => F t w) (F' s w) s := by
    let L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n)) := (ContinuousLinearMap.id ℝ ℝ).smulRight (w:(EuclideanSpace ℝ (Fin n)))
    have h₁ : HasFDerivAt f (fderiv ℝ f (L s)) (L s) :=
      (hf.differentiable (by simp) (L s)).hasFDerivAt
    have h₂ : HasFDerivAt (fun t : ℝ => f (L t)) ((fderiv ℝ f (L s)).comp L) s :=
      h₁.comp s L.hasFDerivAt
    simpa [F,F',L] using h₂.hasDerivAt
  let K := Metric.closedBall r 1 ×ˢ (univ : Set (UnitSphere n))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall r 1).prod isCompact_univ :
      IsCompact K).exists_bound_of_continuousOn hc.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=surfaceMeasure n) (F:=F) (F':=F') (bound:=fun _ => C)
    (Metric.closedBall_mem_nhds r (by norm_num))
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w s hs => hC (s,w) ⟨hs,mem_univ w⟩)
    (integrable_const _) (Filter.Eventually.of_forall fun w s _ => hd s w)).2

/-- Ball integral written as the radial integral of its actual surface
integrals. The center point has zero Euclidean volume. -/
theorem integral_ball_eq_interval {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hn : 0 < n)
    (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball (0:(EuclideanSpace ℝ (Fin n))) r, f x = ∫ t in 0..r, sphereSurfaceIntegral f t := by
  let g := (ball (0:(EuclideanSpace ℝ (Fin n))) r).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr
    ((hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball,integral_polar hn hg]
  rw [intervalIntegral.integral_of_le hr,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem ht]
    have ht0 : 0 < t := ht
    by_cases htr : t < r
    · rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) r from ⟨ht0,htr⟩)]
      unfold sphereIntegral sphereSurfaceIntegral g
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      rw [indicator_of_mem]
      have hw : ‖(w:(EuclideanSpace ℝ (Fin n)))‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right] using w.property
      simpa [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hw] using htr
    · rw [indicator_of_notMem (fun h : t ∈ Ioo 0 r => htr h.2)]
      have hz : sphereIntegral g t = 0 := by
        unfold sphereIntegral g
        have he : (fun w : UnitSphere n => (ball (0:(EuclideanSpace ℝ (Fin n))) r).indicator f (t • (w:(EuclideanSpace ℝ (Fin n))))) =
            fun _ => (0:ℝ) := by
          funext w
          apply indicator_of_notMem
          have hw : ‖(w:(EuclideanSpace ℝ (Fin n)))‖ = 1 := by
            simpa only [Metric.mem_sphere,dist_zero_right] using w.property
          simpa [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hw] using htr
        simp [he]
      rw [hz,mul_zero]
  · rw [indicator_of_notMem ht,indicator_of_notMem (fun h : t ∈ Ioo 0 r => ht h.1)]

/-- The derivative of a continuous volume density integrated in a ball
is its true sphere boundary density. -/
theorem hasDerivAt_ballIntegral {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hn : 0 < n) (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => ∫ x in ball (0:(EuclideanSpace ℝ (Fin n))) t, f x) (sphereSurfaceIntegral f r) r := by
  have hc : Continuous (sphereSurfaceIntegral f) :=
    (continuous_id.pow _).mul (continuous_sphereIntegral hf)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact integral_ball_eq_interval hn hf ht.le

end TruthMines.Core.MeasureTheory.SphereMeasure
end
