import TruthMines.BoussinesqPlaneBlowup.LabelFlow

/-!
# Joint regularity, incompressibility and pressure of a label flow
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace TruthMines.BoussinesqPlaneBlowup

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ}

/-- A family of continuous functions with a jointly continuous time derivative is jointly
continuous. -/
theorem labelFlow_continuousOn {f f' : ℝ → Plane → F} (hf : ∀ t ∈ Icc 0 S, Continuous (f t))
    (hd : ∀ t ∈ Icc 0 S, ∀ a, HasDerivWithinAt (fun s => f s a) (f' t a) (Icc 0 S) t)
    (hc : ContinuousOn (Function.uncurry f') (Icc 0 S ×ˢ univ)) :
    ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ) := by
  rintro ⟨t₀, a₀⟩ ⟨ht₀, -⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall a₀ 1)).exists_bound_of_continuousOn
    (hc.mono (prod_mono subset_rfl (subset_univ _)))
  have hM' : ∀ t ∈ Icc 0 S, ∀ a ∈ Metric.closedBall a₀ 1, ‖f t a - f t₀ a‖ ≤ M * ‖t - t₀‖ :=
    fun t ht a ha => Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => hd r hr a)
      (fun r hr => hM (r, a) ⟨hr, ha⟩) (convex_Icc 0 S) ht₀ ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun p : ℝ × Plane => M * ‖p.1 - t₀‖ + ‖f t₀ p.2 - f t₀ a₀‖)
      (𝓝[Icc 0 S ×ˢ univ] (t₀, a₀)) (𝓝 0) := by
    have hcont : Continuous fun p : ℝ × Plane => M * ‖p.1 - t₀‖ + ‖f t₀ p.2 - f t₀ a₀‖ :=
      (continuous_const.mul (continuous_fst.sub continuous_const).norm).add
        (((hf t₀ ht₀).comp continuous_snd).sub continuous_const).norm
    have h := (hcont.tendsto (t₀, a₀)).mono_left
      (nhdsWithin_le_nhds (s := Icc 0 S ×ˢ (univ : Set Plane)))
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ hlim
  have hball : ∀ᶠ p : ℝ × Plane in 𝓝[Icc 0 S ×ˢ univ] (t₀, a₀), p.2 ∈ Metric.closedBall a₀ 1 :=
    (continuous_snd.tendsto (t₀, a₀)).mono_left nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds a₀ one_pos)
  filter_upwards [hball, self_mem_nhdsWithin] with p hp hpS
  calc ‖f p.1 p.2 - f t₀ a₀‖ = ‖(f p.1 p.2 - f t₀ p.2) + (f t₀ p.2 - f t₀ a₀)‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hM' p.1 hpS.1 p.2 hp) le_rfl)

/-- Continuous partial derivatives give joint differentiability. -/
theorem labelFlow_contDiffOn {f f' : ℝ → Plane → F} (hf : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (f t))
    (hd : ∀ t ∈ Icc 0 S, ∀ a, HasDerivWithinAt (fun s => f s a) (f' t a) (Icc 0 S) t)
    (hc : ContinuousOn (Function.uncurry f') (Icc 0 S ×ˢ univ))
    (hD : ContinuousOn (Function.uncurry fun t a => fderiv ℝ (f t) a) (Icc 0 S ×ˢ univ)) :
    ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 S ×ˢ univ) := by
  have hopen : IsOpen (Ioo 0 S ×ˢ (univ : Set Plane)) := isOpen_Ioo.prod isOpen_univ
  have hsub : Ioo 0 S ×ˢ (univ : Set Plane) ⊆ Icc 0 S ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  set f₁ : ℝ → Plane → ℝ →L[ℝ] F := fun t a => ContinuousLinearMap.toSpanSingleton ℝ (f' t a)
    with hf₁
  set f₂ : ℝ → Plane → Plane →L[ℝ] F := fun t a => fderiv ℝ (f t) a with hf₂
  have hc₁ : ContinuousOn (Function.uncurry f₁) (Icc 0 S ×ˢ univ) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous.comp_continuousOn hc
  have hs : ∀ p ∈ Ioo 0 S ×ˢ (univ : Set Plane), HasStrictFDerivAt (Function.uncurry f)
      ((Function.uncurry f₁ p).coprod (Function.uncurry f₂ p)) p := by
    intro p hp
    refine hasStrictFDerivAt_uncurry_coprod (f₁ := f₁) (f₂ := f₂) ?_ ?_ ?_ ?_
    · filter_upwards [hopen.mem_nhds hp] with v hv
      exact ((hd v.1 (Ioo_subset_Icc_self hv.1) v.2).hasDerivAt
        (Icc_mem_nhds hv.1.1 hv.1.2)).hasFDerivAt
    · filter_upwards [hopen.mem_nhds hp] with v hv
      exact ((hf v.1 (Ioo_subset_Icc_self hv.1)).differentiable one_ne_zero v.2).hasFDerivAt
    · exact (hc₁.mono hsub).continuousAt (hopen.mem_nhds hp)
    · exact (hD.mono hsub).continuousAt (hopen.mem_nhds hp)
  have hcop : ContinuousOn (fun p => (Function.uncurry f₁ p).coprod (Function.uncurry f₂ p))
      (Ioo 0 S ×ˢ univ) := by
    have h1 : (fun p => (Function.uncurry f₁ p).coprod (Function.uncurry f₂ p)) = fun p =>
        (Function.uncurry f₁ p).comp (ContinuousLinearMap.fst ℝ ℝ Plane) +
          (Function.uncurry f₂ p).comp (ContinuousLinearMap.snd ℝ ℝ Plane) := by
      funext p; ext <;> simp
    rw [h1]
    exact ((hc₁.mono hsub).clm_comp continuousOn_const).add
      ((hD.mono hsub).clm_comp continuousOn_const)
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := Function.uncurry f)
    hopen).mpr ⟨fun p hp => (hs p hp).hasFDerivAt.differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hcop.congr fun p hp => (hs p hp).hasFDerivAt.fderiv)⟩
  simpa using h2

end Joint

variable {S : ℝ} {X V A : ℝ → Plane → Plane} {ϑ : Plane → ℝ}

namespace LabelFlow

theorem continuousOn_V (h : LabelFlow S X V A ϑ) :
    ContinuousOn (Function.uncurry V) (Icc 0 S ×ˢ univ) :=
  labelFlow_continuousOn (fun t ht => (h.contDiff_V t ht).continuous) h.deriv_V h.continuousOn_A

theorem continuousOn_X (h : LabelFlow S X V A ϑ) :
    ContinuousOn (Function.uncurry X) (Icc 0 S ×ˢ univ) :=
  labelFlow_continuousOn (fun t ht => (h.contDiff_X t ht).continuous) h.deriv_X h.continuousOn_V

theorem contDiff_DX (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContDiff ℝ 1 (fderiv ℝ (X t)) := (h.contDiff_X t ht).fderiv_right (by norm_num)

theorem continuousOn_DX (h : LabelFlow S X V A ϑ) :
    ContinuousOn (Function.uncurry fun t a => fderiv ℝ (X t) a) (Icc 0 S ×ˢ univ) :=
  labelFlow_continuousOn (fun _ ht => (h.contDiff_DX ht).continuous) h.deriv_DX h.continuousOn_DV

theorem contDiffOn_X (h : LabelFlow S X V A ϑ) :
    ContDiffOn ℝ 1 (Function.uncurry X) (Ioo 0 S ×ˢ univ) :=
  labelFlow_contDiffOn (fun t ht => (h.contDiff_X t ht).of_le (by norm_num)) h.deriv_X
    h.continuousOn_V h.continuousOn_DX

theorem contDiffOn_V (h : LabelFlow S X V A ϑ) :
    ContDiffOn ℝ 1 (Function.uncurry V) (Ioo 0 S ×ˢ univ) :=
  labelFlow_contDiffOn h.contDiff_V h.deriv_V h.continuousOn_A h.continuousOn_DV

/-- The velocity of the flow, pulled back to labels, is divergence free. -/
theorem divergence_adj_V (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Ioo 0 S) (a : Plane) :
    divergence (fun y => labelFlowAdj (fderiv ℝ (X t) y) (V t y)) a = 0 := by
  have htI := Ioo_subset_Icc_self ht
  rw [divergence_labelFlowAdj (h.contDiff_X t htI)
    ((h.contDiff_V t htI).differentiable one_ne_zero a)]
  have hd := (h.deriv_DX t htI a).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hE : ∀ (e : Plane) (i : Fin 2), HasDerivAt (fun s => fderiv ℝ (X s) a e i)
      (fderiv ℝ (V t) a e i) t := fun e i => by
    have h1 := hd.clm_apply (hasDerivAt_const t e)
    simp only [map_zero, add_zero] at h1
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h1)
  have h2 := ((hE (EuclideanSpace.single 0 1) 0).mul (hE (EuclideanSpace.single 1 1) 1)).sub
    ((hE (EuclideanSpace.single 1 1) 0).mul (hE (EuclideanSpace.single 0 1) 1))
  have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
  have h4 := h2.congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ)) (by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (h.area s hs a).symm)
  have h5 := h4.unique h3
  simp only at h5
  linarith

/-- Composition of a divergence free field with the flow, pulled back to labels, is divergence
free. -/
theorem divergence_adj_comp (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S)
    {v : Plane → Plane} (hv : Differentiable ℝ v) (hdiv : ∀ x, divergence v x = 0) (a : Plane) :
    divergence (fun y => labelFlowAdj (fderiv ℝ (X t) y) (v (X t y))) a = 0 := by
  have hX := (h.contDiff_X t ht).differentiable two_ne_zero a
  have hc : HasFDerivAt (fun y => v (X t y)) ((fderiv ℝ v (X t a)).comp (fderiv ℝ (X t) a)) a :=
    (hv (X t a)).hasFDerivAt.comp a hX.hasFDerivAt
  rw [divergence_labelFlowAdj (h.contDiff_X t ht) hc.differentiableAt, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hdv := hdiv (X t a)
  rw [divergence, Fin.sum_univ_two] at hdv
  simp only [labelFlow_apply (fderiv ℝ v (X t a)) (fderiv ℝ (X t) a _)]
  linear_combination
    (fderiv ℝ (X t) a (EuclideanSpace.single 0 1) 0 *
        fderiv ℝ (X t) a (EuclideanSpace.single 1 1) 1 -
      fderiv ℝ (X t) a (EuclideanSpace.single 1 1) 0 *
        fderiv ℝ (X t) a (EuclideanSpace.single 0 1) 1) * hdv

/-- The pressure of a label flow, as a function of the label. -/
theorem exists_pressure (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∃ P : Plane → ℝ, ContDiff ℝ 1 P ∧
      ∀ a b, fderiv ℝ P a b = ⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a b⟫ := by
  set f : Plane → Plane := fun a => ϑ a • e₂ - A t a with hf
  have hfc : ContDiff ℝ 1 f := (h.contDiff_ϑ.smul contDiff_const).sub (h.contDiff_A t ht)
  set ω : Plane → Plane →L[ℝ] ℝ := fun a => (innerSL ℝ (f a)).comp (fderiv ℝ (X t) a) with hω
  have hωc : ContDiff ℝ 1 ω := ((innerSL ℝ).contDiff.comp hfc).clm_comp (h.contDiff_DX ht)
  have hωa : ∀ a b, ω a b = ⟪f a, fderiv ℝ (X t) a b⟫ := fun a b => rfl
  have hdω : ∀ a x b, fderiv ℝ ω a x b = fderiv ℝ (fun a => ⟪f a, fderiv ℝ (X t) a b⟫) a x := by
    intro a x b
    have h1 := (hωc.differentiable one_ne_zero a).hasFDerivAt.clm_apply (hasFDerivAt_const b a)
    have h2 : HasFDerivAt (fun a => ⟪f a, fderiv ℝ (X t) a b⟫) _ a := h1
    rw [h2.fderiv]; simp
  have hsymm : ∀ a x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x := by
    intro a x y
    have hc := h.closed t ht a
    rw [← hdω, ← hdω] at hc
    rw [plane_eq x, plane_eq y]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linear_combination (x 0 * y 1 - x 1 * y 0) * hc
  obtain ⟨P, hP⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hωc.differentiable one_ne_zero).differentiableOn fun a _ x y => hsymm a x y
  have hP' : fderiv ℝ P = ω := funext fun a => (hP a (mem_univ a)).fderiv
  refine ⟨P, contDiff_one_iff_fderiv.mpr
    ⟨fun a => (hP a (mem_univ a)).differentiableAt, hP' ▸ hωc.continuous⟩, fun a b => ?_⟩
  rw [hP', hωa]

end LabelFlow

end TruthMines.BoussinesqPlaneBlowup
