/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedCuspidalOrbit

/-! # Smoothing in the supremum-norm cuspidal realization

The genuine compact convolution of a bounded cusp function has a
continuous orbit for the supremum norm. Double compact convolution
therefore realizes every nonzero constituent in the Banach space.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction Pointwise ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.RepresentationTheory
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
local notation "H" => normOneGL n K
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]

private theorem integrable_normOneTest (T : RestrictedGLTest n K) :
    Integrable (fun h : H=>T.eval h.val) μ := by
  simpa only [mul_one] using
    integrable_cuspConvolution μ T (φ:=fun _=>(1:ℂ)) continuous_const (1:G)

theorem norm_cuspConvolution_le (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) (g : G) :
    ‖cuspConvolution μ T φ.val g‖ ≤
      (∫ h : H,‖T.eval h.val‖ ∂μ)*‖φ‖ := by
  unfold cuspConvolution
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_mul_const]
  apply integral_mono
  · exact (integrable_cuspConvolution μ T φ.val.continuous g).norm
  · exact (integrable_normOneTest μ T).norm.mul_const _
  · intro h
    change ‖T.eval h.val*φ.val (g*h.val)‖≤‖T.eval h.val‖*‖φ‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.val.norm_coe_le_norm _) (norm_nonneg _)

/-- Actual bounded convolution on the globally defined cusp space. -/
def boundedCuspConvolution (T : RestrictedGLTest n K) (φ : boundedCusp n K) :
    boundedCusp n K :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (cuspConvolution μ T φ.val) (continuous_cuspConvolution μ T φ.val.continuous)
    ((∫ h : H,‖T.eval h.val‖ ∂μ)*‖φ‖) (norm_cuspConvolution_le μ T φ),
    cuspConvolution_cuspidal μ T φ.property⟩

@[simp] theorem boundedCuspConvolution_apply (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) (g : G) :
    (boundedCuspConvolution μ T φ).val g = cuspConvolution μ T φ.val g := rfl

private theorem continuous_testTranslationL1 (T : RestrictedGLTest n K) :
    Continuous fun k : H=>∫ h : H,‖T.eval (k⁻¹*h).val-T.eval h.val‖ ∂μ := by
  apply continuous_iff_continuousAt.mpr
  intro k
  obtain ⟨D,hD,hDk⟩ := exists_compact_mem_nhds k
  let C := D*T.normOneSupport ∪ T.normOneSupport
  have hC : IsCompact C := (hD.mul T.isCompact_normOneSupport).union T.isCompact_normOneSupport
  apply ContinuousWithinAt.continuousAt _ hDk
  apply ContinuousOn.continuousWithinAt _ (mem_of_mem_nhds hDk)
  apply continuousOn_integral_of_compact_support (k:=C) hC
  · exact (((T.continuous.comp (continuous_subtype_val.comp
        (continuous_fst.inv.mul continuous_snd))).sub
      (T.continuous.comp (continuous_subtype_val.comp continuous_snd))).norm).continuousOn
  · intro p h hp hh
    have h₁ : p⁻¹*h∉T.normOneSupport :=
      fun ht=>hh (Or.inl ⟨p,hp,p⁻¹*h,ht,by simp⟩)
    have h₂ : h∉T.normOneSupport := fun ht=>hh (Or.inr ht)
    rw [T.normOneSupport_eq_zero h₁,T.normOneSupport_eq_zero h₂,sub_self,norm_zero]

private theorem cuspConvolution_shift (T : RestrictedGLTest n K)
    (φ : G→ℂ) (g : G) (k : H) :
    cuspConvolution μ T φ (g*k.val)=∫ h : H,T.eval (k⁻¹*h).val*φ (g*h.val) ∂μ := by
  let F (h : H) := T.eval (k⁻¹*h).val*φ (g*h.val)
  have h := integral_mul_left_eq_self (μ:=μ) F k
  simpa only [F,cuspConvolution,Subgroup.coe_mul,Subgroup.coe_inv,
    inv_mul_cancel_left,mul_assoc] using h

private theorem integrable_cuspConvolution_shift (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) (g : G) (k : H) :
    Integrable (fun h : H=>T.eval (k⁻¹*h).val*φ.val (g*h.val)) μ := by
  have h := (measurePreserving_mul_left μ k⁻¹).integrable_comp_of_integrable
    (integrable_cuspConvolution μ T φ.val.continuous (g*k.val))
  simpa only [Function.comp_def,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,
    mul_inv_cancel_left,mul_inv_cancel,one_mul] using h

private theorem integrable_testTranslationL1 (T : RestrictedGLTest n K) (k : H) :
    Integrable (fun h : H=>‖T.eval (k⁻¹*h).val-T.eval h.val‖) μ := by
  have h := (measurePreserving_mul_left μ k⁻¹).integrable_comp_of_integrable
    (integrable_normOneTest μ T)
  exact (h.sub (integrable_normOneTest μ T)).norm

theorem norm_boundedCuspConvolution_shift_le (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) (k : H) :
    ‖boundedCuspRightAction n K k.val (boundedCuspConvolution μ T φ)-
        boundedCuspConvolution μ T φ‖ ≤
      (∫ h : H,‖T.eval (k⁻¹*h).val-T.eval h.val‖ ∂μ)*‖φ‖ := by
  change ‖((boundedCuspRightAction n K k.val (boundedCuspConvolution μ T φ)).val-
    (boundedCuspConvolution μ T φ).val)‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro g
  change ‖cuspConvolution μ T φ.val (g*k.val)-cuspConvolution μ T φ.val g‖≤_
  rw [cuspConvolution_shift μ T φ.val g k,cuspConvolution,
    ←integral_sub (integrable_cuspConvolution_shift μ T φ g k)
      (integrable_cuspConvolution μ T φ.val.continuous g)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_mul_const]
  apply integral_mono
  · exact ((integrable_cuspConvolution_shift μ T φ g k).sub
      (integrable_cuspConvolution μ T φ.val.continuous g)).norm
  · exact (integrable_testTranslationL1 μ T k).mul_const _
  · intro h
    change ‖T.eval (k⁻¹*h).val*φ.val (g*h.val)-T.eval h.val*φ.val (g*h.val)‖≤
      ‖T.eval (k⁻¹*h).val-T.eval h.val‖*‖φ‖
    rw [←sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.val.norm_coe_le_norm _) (norm_nonneg _)

/-- The smoothed bounded cusp function has a continuous norm-one orbit
in the supremum norm, not just the Petersson topology. -/
theorem continuous_normOne_orbit_boundedCuspConvolution (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) :
    Continuous fun k : H=>boundedCuspRightAction n K k.val (boundedCuspConvolution μ T φ) := by
  let F := boundedCuspConvolution μ T φ
  let R := (boundedCuspRightAction n K).comp (normOneGL n K).subtype
  have hL := continuous_testTranslationL1 μ T
  let bound (k : H) := (∫ h : H,‖T.eval (k⁻¹*h).val-T.eval h.val‖ ∂μ)*‖φ‖
  have hb : Continuous bound := hL.mul_const _
  have hb1 : bound 1=0 := by simp [bound]
  have h1 : ContinuousAt (fun k : H=>R k F) 1 := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hb.continuousAt (x:=(1:H))) ε hε]
      with k hk
    rw [hb1,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity : 0≤bound k)] at hk
    rw [map_one]
    change dist (R k F) F<ε
    rw [dist_eq_norm]
    exact (norm_boundedCuspConvolution_shift_le μ T φ k).trans_lt hk
  apply continuous_iff_continuousAt.mpr
  intro k
  have ht : Tendsto (fun h : H=>k⁻¹*h) (𝓝 k) (𝓝 1) := by
    have h := (continuous_const.mul continuous_id :
      Continuous fun h : H=>k⁻¹*h).continuousAt (x:=k)
    change Tendsto (fun h : H=>k⁻¹*h) (𝓝 k) (𝓝 (k⁻¹*k)) at h
    simpa only [inv_mul_cancel] using h
  have hc : ContinuousAt (fun h : H=>R k (R (k⁻¹*h) F)) k := by
    have h := (R k).continuous.continuousAt (x:=R 1 F)
    change Tendsto (fun h : H=>R k (R (k⁻¹*h) F)) (𝓝 k) (𝓝 (R k (R (k⁻¹*k) F)))
    rw [inv_mul_cancel]
    exact h.tendsto.comp (h1.tendsto.comp ht)
  have he : (fun h : H=>R k (R (k⁻¹*h) F))=(fun h=>R h F) := by
    funext h
    rw [←mul_apply_eq_comp,←map_mul,mul_inv_cancel_left]
  rw [he] at hc
  exact hc

/-- The ordinary compact test retains right hyperspecial invariance at
all but finitely many finite places. -/
theorem boundedCuspConvolution_cofinite_fixed (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) :
    ∀ᶠ v : FinPlace K in cofinite,∀ k : finitePlaceIntegralSubgroup n v,
      boundedCuspRightAction n K (placeGLEmbed n (.fin v) k.val)
        (boundedCuspConvolution μ T φ)=boundedCuspConvolution μ T φ := by
  filter_upwards [T.standard] with v hv k
  let a := placeGLEmbed n (.fin v) k.val
  have ha : determinantModulus n K a=1 :=
    Reduction.determinantModulus_adelicCompactGL (Reduction.mem_adelicCompactGL.mpr
      (fun w=>by
        rcases eq_or_ne w (.fin v) with rfl | hw
        · change adelicGLEval n (.fin v) (placeGLEmbed n (.fin v) k.val) ∈ finitePlaceIntegralSubgroup n v
          rw [adelicGLEval_placeGLEmbed_same]; exact k.property
        · rw [show a=placeGLEmbed n (.fin v) k.val from rfl,adelicGLEval_placeGLEmbed_ne n hw]
          exact (Reduction.localCompactGL n w).one_mem))
  let b : H := ⟨a,ha⟩
  have htest (g : G) : T.eval (b⁻¹.val*g)=T.eval g := by
    let ki : finitePlaceIntegralSubgroup n v := k⁻¹
    change T.eval ((placeGLEmbed n (.fin v) k.val)⁻¹*g)=T.eval g
    rw [←map_inv (placeGLEmbed n (.fin v))]
    exact T.eval_mul_left_standard v hv ki g
  apply Subtype.ext
  ext g
  change cuspConvolution μ T φ.val (g*b.val)=cuspConvolution μ T φ.val g
  rw [cuspConvolution_shift μ T φ.val g b,cuspConvolution]
  apply integral_congr_ae
  exact Eventually.of_forall fun h=>by
    change T.eval (b⁻¹.val*h.val)*φ.val (g*h.val)=T.eval h.val*φ.val (g*h.val)
    rw [htest]

variable (χ : Multiplicative ℝ→*Circle) (hn : 0<n)

theorem boundedCuspConvolution_fixed (T : RestrictedGLTest n K)
    (φ : boundedCusp n K) (hφ : φ∈boundedFixed χ) :
    boundedCuspConvolution μ T φ∈boundedFixed χ := by
  intro g t
  change cuspConvolution μ T φ.val (g*splitCenter n t)=
    (χ (Multiplicative.ofAdd t):ℂ)*cuspConvolution μ T φ.val g
  unfold cuspConvolution
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun h=>by
    change T.eval h.val*φ.val ((g*splitCenter n t)*h.val)=
      (χ (Multiplicative.ofAdd t):ℂ)*(T.eval h.val*φ.val (g*h.val))
    rw [mul_assoc,splitCenter_central n t h.val,←mul_assoc,
      show φ.val ((g*h.val)*splitCenter n t)=(χ (Multiplicative.ofAdd t):ℂ)*φ.val (g*h.val)
        from hφ _ _]
    ring

include hn in
theorem continuous_orbit_boundedCuspConvolution
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (T : RestrictedGLTest n K) (φ : boundedCusp n K) (hφ : φ∈boundedFixed χ) :
    Continuous fun g=>boundedCuspRightAction n K g (boundedCuspConvolution μ T φ) := by
  let F := boundedCuspConvolution μ T φ
  have hf := boundedCuspConvolution_fixed μ χ T φ hφ
  have he (g : G) : boundedCuspRightAction n K g F =
      (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g))):ℂ) •
        boundedCuspRightAction n K (normOneProjection hn g).val F := by
    apply Subtype.ext
    ext x
    let p := normOneCenterHomeomorph (K:=K) hn g
    have hp : p.1.val*splitCenter n p.2=g :=
      (normOneCenterHomeomorph (K:=K) hn).symm_apply_apply g
    change F.val (x*g)=(χ (Multiplicative.ofAdd p.2):ℂ)*F.val (x*p.1.val)
    rw [←hp,←mul_assoc]
    exact hf _ _
  change Continuous (fun g : G=>boundedCuspRightAction n K g F)
  rw [show (fun g : G=>boundedCuspRightAction n K g F) =
    (fun g=>(χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g))):ℂ) •
      boundedCuspRightAction n K (normOneProjection hn g).val F) from funext he]
  exact (continuous_subtype_val.comp (hχ.comp ((continuous_determinantModulus n).log
    (fun g=> (determinantModulus_pos g).ne')))).smul
    ((continuous_normOne_orbit_boundedCuspConvolution μ T φ).comp (continuous_normOneProjection hn))

end TruthMines.Core.NumberTheory.Automorphic.Global
end
