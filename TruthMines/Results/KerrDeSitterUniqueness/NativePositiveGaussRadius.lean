/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveRiemannianBundle
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussLemma
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic

/-! # Actual positive normal radius and the Gauss radial length inequality

The mixed Gauss identity bounds the derivative of the true metric
radius by actual Riemannian speed. For the interval integral we
smooth only the scalar norm, using sqrt(epsilon + g_p(v,v)), and
let epsilon decrease to zero. This is the usual Gauss radial
length proof (Löh, Corollaries 3.2.20–21), valid even when the
path revisits the origin. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

section Radius
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial distance measured by the genuine positive form at the center. -/
def positiveFormRadius (B:E→L[ℝ]E→L[ℝ]ℝ)(v:E):ℝ:=Real.sqrt (B v v)

def regularizedFormRadius (B:E→L[ℝ]E→L[ℝ]ℝ)(ε:ℝ)(v:E):ℝ:=
  Real.sqrt (ε+B v v)

theorem regularizedFormRadius_smooth (B:E→L[ℝ]E→L[ℝ]ℝ)
    (hB:∀v:E,0≤B v v){ε:ℝ}(hε:0<ε):
    ContDiff ℝ ∞ (regularizedFormRadius B ε):=by
  have H:ContDiff ℝ ∞ (fun v:E=>ε+B v v):=contDiff_const.add (B.contDiff.clm_apply contDiff_id)
  exact H.sqrt (fun v=>(add_pos_of_pos_of_nonneg hε (hB v)).ne')

theorem regularizedFormRadius_hasFDerivAt
    (B:E→L[ℝ]E→L[ℝ]ℝ)(hs:∀x y:E,B x y=B y x)
    (hB:∀v:E,0≤B v v){ε:ℝ}(hε:0<ε)(v:E):
    HasFDerivAt (regularizedFormRadius B ε)
      ((Real.sqrt (ε+B v v))⁻¹•B v) v:=by
  have H:HasFDerivAt (fun x:E=>B x x) (2•B v) v:=by
    convert B.hasFDerivAt.clm_apply (hasFDerivAt_id v) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro w
      simp [hs,two_smul,id]
  have J:HasFDerivAt (fun x:E=>ε+B x x) (2•B v) v:=H.const_add ε
  have hP:0<ε+B v v:=add_pos_of_pos_of_nonneg hε (hB v)
  have A:=J.sqrt hP.ne'
  convert A using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp [two_smul,smul_apply,smul_eq_mul]
    field_simp [(Real.sqrt_pos.2 hP).ne']
    ring

end Radius

section GaussRadius
variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

theorem positiveNormal_regularized_radius_speed
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (p:M)(exp:OpenPartialHomeomorph E M)
    (hGauss:∀v∈exp.source,∀w:E,g.form (exp v)
      (mfderiv I₀ I₀ (exp:E→M) v v) (mfderiv I₀ I₀ (exp:E→M) v w)=g.form p v w)
    {ε:ℝ}(hε:0<ε){v:E}(hv:v∈exp.source)(w:E):
    letI:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
    |fderiv ℝ (regularizedFormRadius (g.form p) ε) v w|≤
      ‖mfderiv I₀ I₀ (exp:E→M) v w‖:=by
  let _:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
  let B:E→L[ℝ]E→L[ℝ]ℝ:=g.form p
  have hB(x:E):0≤B x x:=by
    by_cases hx:x=0
    · simp [hx]
    · exact (hpos p x hx).le
  have hd:=regularizedFormRadius_hasFDerivAt B (g.symmetric p) hB hε v
  let a:=mfderiv I₀ I₀ (exp:E→M) v v
  let b:=mfderiv I₀ I₀ (exp:E→M) v w
  have ha:‖a‖^2=B v v:=(positiveRiemannian_norm_sq g hpos (exp v) a).trans (hGauss v hv v)
  have hab:inner ℝ a b=B v w:=(positiveRiemannian_inner g hpos (exp v) a b).trans (hGauss v hv w)
  have hC:=abs_real_inner_le_norm a b
  rw [hab] at hC
  have hR:0<Real.sqrt (ε+B v v):=Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hε (hB v))
  have hA:‖a‖≤Real.sqrt (ε+B v v):=by
    nlinarith [ha,Real.sq_sqrt (add_nonneg hε.le (hB v)),norm_nonneg a,hR.le]
  change |fderiv ℝ (regularizedFormRadius B ε) v w|≤‖b‖
  rw [hd.fderiv,smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    _≤(Real.sqrt (ε+B v v))⁻¹*(‖a‖*‖b‖):=mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hR.le)
    _≤(Real.sqrt (ε+B v v))⁻¹*(Real.sqrt (ε+B v v)*‖b‖):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg b)) (inv_nonneg.mpr hR.le)
    _=‖b‖:=by rw [←mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]

/-- Genuine lower bound for a path confined to the normal chart, starting
at its center. It uses the Mathlib Riemannian path length of the original
positive metric, not a coordinate length surrogate. -/
theorem positiveNormal_pathLength_lower
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (p:M)(exp:OpenPartialHomeomorph E M)(h0:0∈exp.source)(he0:exp 0=p)
    (hexp:ContMDiffOn I₀ I₀ ∞ (exp:E→M) exp.source)
    (hinv:ContMDiffOn I₀ I₀ ∞ (exp.symm:M→E) exp.target)
    (hGauss:∀v∈exp.source,∀w:E,g.form (exp v)
      (mfderiv I₀ I₀ (exp:E→M) v v) (mfderiv I₀ I₀ (exp:E→M) v w)=g.form p v w)
    {a b:ℝ}(hab:a≤b)(γ:ℝ→M)(hγ:ContMDiffOn 𝓘(ℝ,ℝ) I₀ 1 γ (Icc a b))
    (hγa:γ a=p)(hγU:MapsTo γ (Icc a b) exp.target):
    letI:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
    ENNReal.ofReal (positiveFormRadius (g.form p) (exp.symm (γ b)))≤pathELength I₀ γ a b:=by
  let _:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
  let B:E→L[ℝ]E→L[ℝ]ℝ:=g.form p
  have hB(x:E):0≤B x x:=by
    by_cases hx:x=0
    · simp [hx]
    · exact (hpos p x hx).le
  let q:=exp.symm∘γ
  have hinv1:ContMDiffOn I₀ I₀ 1 (exp.symm:M→E) exp.target:=hinv.of_le (by simp)
  have hq:ContDiffOn ℝ 1 q (Icc a b):=contMDiffOn_iff_contDiffOn.mp
    (hinv1.comp hγ hγU)
  have hq0:q a=0:=by
    change exp.symm (γ a)=0
    rw [hγa,←he0,exp.left_inv h0]
  have hqU:MapsTo q (Icc a b) exp.source:=fun x hx=>exp.map_target (hγU hx)
  have hγq:EqOn γ (exp∘q) (Icc a b):=fun x hx=>(exp.right_inv (hγU hx)).symm
  have hbound(ε:ℝ)(hε:0<ε):
      ENNReal.ofReal (Real.sqrt (ε+B (q b) (q b))-Real.sqrt ε)≤pathELength I₀ γ a b:=by
    let f:=regularizedFormRadius B ε∘q
    have hf:ContDiffOn ℝ 1 f (Icc a b):=
      ((regularizedFormRadius_smooth B hB hε).of_le (by simp)).comp_contDiffOn hq
    have hI:=enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hf hab
    have hI':ENNReal.ofReal (f b-f a)≤∫⁻x in Icc a b,‖deriv f x‖ₑ:=
      (Real.ofReal_le_enorm _).trans hI
    have hFa:f a=Real.sqrt ε:=by simp [f,regularizedFormRadius,hq0]
    rw [hFa] at hI'
    change ENNReal.ofReal (Real.sqrt (ε+B (q b) (q b))-Real.sqrt ε)≤_ at hI'
    refine hI'.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_mono_ae
    rw [←restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxC: x∈Icc a b:=⟨hx.1.le,hx.2.le⟩
    have hqx:ContDiffAt ℝ 1 q x:=hq.contDiffAt (Icc_mem_nhds hx.1 hx.2)
    have hqq:=hqx.differentiableAt one_ne_zero
    have hRder:=regularizedFormRadius_hasFDerivAt B (g.symmetric p) hB hε (q x)
    have hD:deriv f x=fderiv ℝ (regularizedFormRadius B ε) (q x) (deriv q x):=by
      rw [hRder.fderiv]
      exact (hRder.comp_hasDerivAt x hqq.hasDerivAt).deriv
    have hGerm:γ=ᶠ[𝓝 x]exp∘q:=hγq.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)
    have hmd:mfderiv 𝓘(ℝ,ℝ) I₀ γ x 1=
        mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x):=by
      rw [hGerm.mfderiv_eq]
      change mfderiv 𝓘(ℝ,ℝ) I₀ (exp∘q) x 1= _
      rw [mfderiv_comp_apply x
        ((hexp.contMDiffAt (exp.open_source.mem_nhds (hqU hxC))).mdifferentiableAt (by simp))
        hqq.mdifferentiableAt,mfderiv_eq_fderiv]
      change mfderiv I₀ I₀ (exp:E→M) (q x) (fderiv ℝ q x 1)=_
      rw [fderiv_apply_one_eq_deriv]
    have H:=positiveNormal_regularized_radius_speed g hpos p exp hGauss hε (hqU hxC) (deriv q x)
    let m:E:=mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x)
    have hF1:=positiveRiemannian_norm_sq g hpos (γ x) (mfderiv 𝓘(ℝ,ℝ) I₀ γ x 1)
    have hF2:=positiveRiemannian_norm_sq g hpos (exp (q x)) (mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x))
    have heForm:g.form (γ x) (mfderiv 𝓘(ℝ,ℝ) I₀ γ x 1) (mfderiv 𝓘(ℝ,ℝ) I₀ γ x 1)=
        g.form (exp (q x)) (mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x))
          (mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x)):=by
      rw [hmd]
      exact congrArg (fun z:M=>g.form z m m) (hγq hxC)
    have hn:‖mfderiv 𝓘(ℝ,ℝ) I₀ γ x 1‖=‖mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x)‖:=by
      nlinarith [norm_nonneg (mfderiv 𝓘(ℝ,ℝ) I₀ γ x 1),
        norm_nonneg (mfderiv I₀ I₀ (exp:E→M) (q x) (deriv q x))]
    rw [hD,←ofReal_norm,←ofReal_norm,Real.norm_eq_abs,hn]
    exact ENNReal.ofReal_le_ofReal H
  have hCont:Continuous (fun ε:ℝ=>ENNReal.ofReal (Real.sqrt (ε+B (q b) (q b))-Real.sqrt ε)):=
    ENNReal.continuous_ofReal.comp ((Real.continuous_sqrt.comp (continuous_id.add continuous_const)).sub Real.continuous_sqrt)
  have ht:Tendsto (fun ε:ℝ=>ENNReal.ofReal (Real.sqrt (ε+B (q b) (q b))-Real.sqrt ε))
      (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (positiveFormRadius B (q b)))):=by
    simpa [positiveFormRadius] using hCont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply le_of_tendsto_of_tendsto ht tendsto_const_nhds
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with ε hε
  exact hbound ε hε

end GaussRadius

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
