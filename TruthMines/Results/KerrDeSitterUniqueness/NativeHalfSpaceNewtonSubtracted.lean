/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonCutoffSecondConvolution
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonHigherKernelBounds
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! # True half-space Hölder data and subtracted Newton kernel integrals

The source is the literal indicator of the closed half-ball times
the compact spatial cutoff and the Hölder datum. After subtraction
at the evaluation point, the actual Hessian singularity is
integrable with exponent alpha-n. The same radial estimate
controls a compact puncture error by its alpha power.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

local instance halfKernelFirstNorm (n:ℕ):NormedAddCommGroup (E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedAddCommGroup
local instance halfKernelFirstSpace (n:ℕ):NormedSpace ℝ (E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedSpace

def halfNewtonRegion (m:ℕ)(c:E (m+1))(R:ℝ):Set (E (m+1)):=
  halfSpaceSet m∩closedBall c R

theorem halfNewtonRegion_compact (m:ℕ)(c:E (m+1))(R:ℝ):
    IsCompact (halfNewtonRegion m c R):=
  (isCompact_closedBall c R).of_isClosed_subset ((isClosed_halfSpaceSet m).inter isClosed_closedBall)
    inter_subset_right

theorem halfNewtonRegion_mono (m:ℕ)(c:E (m+1)){R S:ℝ}(h:R≤S):
    halfNewtonRegion m c R⊆halfNewtonRegion m c S:=
  fun _ hx=>⟨hx.1,closedBall_subset_closedBall h hx.2⟩

def halfNewtonSource {m:ℕ}(c:E (m+1))(R:ℝ)(χ f:E (m+1)→ℝ):E (m+1)→ℝ:=
  (halfNewtonRegion m c (3*R)).indicator (fun y=>χ y*f y)

/-- The half-space source is genuinely integrable, and belongs
to every positive finite Lp by continuity on its compact support. -/
theorem halfNewtonSource_integrable {m:ℕ}(c:E (m+1))(R:ℝ)
    (χ f:E (m+1)→ℝ)(hχ:Continuous χ)
    {α K:ℝ≥0}(hα:0<α)(hf:HolderOnWith K α f (halfNewtonRegion m c (3*R))):
    Integrable (halfNewtonSource c R χ f)∧
      ∀p:ℝ,0<p→MemLp (halfNewtonSource c R χ f) (ENNReal.ofReal p) volume:=by
  classical
  let A:=halfNewtonRegion m c (3*R)
  let F:=halfNewtonSource c R χ f
  have hA:IsCompact A:=halfNewtonRegion_compact ..
  have hmA:=hA.measurableSet
  have hc:ContinuousOn (fun y=>χ y*f y) A:=hχ.continuousOn.mul (hf.continuousOn hα)
  have hI:Integrable F:=(integrable_indicator_iff hmA).2 (hc.integrableOn_compact hA)
  have hFm:Measurable F:=hc.measurable_piecewise continuousOn_const hmA
  refine ⟨hI,?_⟩
  intro p hp
  apply (integrable_norm_rpow_iff hFm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hp.le]
  have E:(fun y=>‖F y‖^p)=A.indicator (fun y=>‖χ y*f y‖^p):=by
    funext y
    by_cases hy:y∈A <;> simp [F,halfNewtonSource,A,hy,Real.zero_rpow hp.ne']
  rw [E,integrable_indicator_iff hmA]
  exact (hc.norm.rpow_const (fun _ _=>Or.inr hp.le)).integrableOn_compact hA

/-- An actual radial power domination after translation and reflection.
The signed integrand has the displayed ordinary integral bound. -/
private theorem translated_radial_scalar_bound {n:ℕ}(hn:0<n){b r C:ℝ}
    (hr:0<r)(hb:0<(n:ℝ)+b)(_hC:0≤C)(x:E n)(g:E n→ℝ)
    (hg:AEStronglyMeasurable g volume)
    (hbound:∀ᵐ y∂volume,|g y|≤C*radialPower (Ioo 0 r) b (x-y)):
    Integrable g∧|∫y,g y|≤C*(euclideanSurfaceMass n*(r^((n:ℝ)+b)/((n:ℝ)+b))):=by
  obtain ⟨hI,hRP⟩:=radialPower_inner (n:=n) hn hr hb
  have hmp:MeasurePreserving (fun y:E n=>x-y) volume volume:=
    (volume:Measure (E n)).measurePreserving_sub_left x
  have hW:Integrable (fun y=>radialPower (Ioo 0 r) b (x-y)):=
    (hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding).2 hI
  have hJ:Integrable g:=(hW.const_mul C).mono' hg (by simpa only [Real.norm_eq_abs] using hbound)
  refine ⟨hJ,?_⟩
  calc
    _≤∫y,|g y|:=abs_integral_le_integral_abs
    _≤∫y,C*radialPower (Ioo 0 r) b (x-y):=integral_mono_ae hJ.abs (hW.const_mul C) hbound
    _=_:=by
      rw [integral_const_mul,hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding (radialPower (Ioo 0 r) b),hRP]

private theorem partial_kernel_measurable {n:ℕ}(g:E n→ℝ)(i:Fin n):
    Measurable (partialDeriv i g):=by
  unfold partialDeriv
  exact (continuous_id.clm_apply continuous_const).measurable.comp (measurable_fderiv ℝ g)

/-- Uniform subtracted-integral bound from a compact radial kernel
domination of order -n and the actual Hölder modulus. This lemma
allows both the uncut integrable subtracted Hessian and the
puncture error with its much smaller radial support. -/
theorem halfNewton_subtracted_radial_bound {m:ℕ}{R:ℝ}(hR:0<R)
    (c:E (m+1))(χ f:E (m+1)→ℝ)(hχ:Continuous χ)
    {α K:ℝ≥0}(hα:0<α)(hf:HolderOnWith K α f (halfNewtonRegion m c (3*R)))
    {M:ℝ}(hM:0≤M)(hχM:∀y∈halfNewtonRegion m c (3*R),|χ y|≤M)
    {r C:ℝ}(hr:0<r)(hC:0≤C)(k:E (m+1)→ℝ)(hk:Measurable k)
    (x:E (m+1))(hx:x∈halfNewtonRegion m c R)
    (hsize:∀y∈halfNewtonRegion m c (3*R),y≠x→
      |k (x-y)|≤C*radialPower (Ioo 0 r) (-(m+1:ℕ):ℝ) (x-y)):
    IntegrableOn (fun y=>χ y*(f y-f x)*k (x-y)) (halfNewtonRegion m c (3*R))∧
      |∫y in halfNewtonRegion m c (3*R),χ y*(f y-f x)*k (x-y)|≤
        M*(K:ℝ)*C*(euclideanSurfaceMass (m+1)*(r^(α:ℝ)/(α:ℝ))):=by
  classical
  let A:=halfNewtonRegion m c (3*R)
  let g:=A.indicator (fun y=>χ y*(f y-f x)*k (x-y))
  have hA:MeasurableSet A:=(halfNewtonRegion_compact ..).measurableSet
  have hxA:x∈A:=halfNewtonRegion_mono m c (by linarith) hx
  have fA:ContinuousOn f A:=hf.continuousOn hα
  have hg:AEStronglyMeasurable g volume:=by
    have H:Measurable (A.indicator (fun y=>χ y*(f y-f x))):=
      (hχ.continuousOn.mul (fA.sub continuousOn_const)).measurable_piecewise continuousOn_const hA
    have J:g=fun y=>A.indicator (fun w=>χ w*(f w-f x)) y*k (x-y):=by
      funext y
      by_cases hy:y∈A <;> simp [g,hy]
    rw [J]
    exact (H.mul (hk.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
  have hαr:0<(α:ℝ):=hα
  let D:=M*(K:ℝ)*C
  have hD:0≤D:=by positivity
  have hbound:∀ᵐ y∂volume,|g y|≤D*radialPower (Ioo 0 r) ((α:ℝ)-(m+1:ℕ)) (x-y):=by
    filter_upwards [(volume:Measure (E (m+1))).ae_ne x] with y hy
    by_cases h:y∈A
    · rw [show g y=χ y*(f y-f x)*k (x-y) from indicator_of_mem h _,abs_mul,abs_mul]
      have hdist:|f y-f x|≤(K:ℝ)*‖x-y‖^(α:ℝ):=by
        have J:=hf.dist_le h hxA
        rw [Real.dist_eq,dist_eq_norm,norm_sub_rev] at J
        exact J
      have hR':0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      have hkB:=hsize y h hy
      calc
        _≤M*((K:ℝ)*‖x-y‖^(α:ℝ))*(C*radialPower (Ioo 0 r) (-(m+1:ℕ):ℝ) (x-y)):=by
          gcongr <;> first | exact hχM y h | exact hdist | exact hkB
        _=_:=by
          dsimp [D,radialPower]
          by_cases H:‖x-y‖∈Ioo 0 r
          · rw [indicator_of_mem H,indicator_of_mem H]
            calc
              _=M*(K:ℝ)*C*(‖x-y‖^(α:ℝ)*‖x-y‖^(-(m+1:ℕ):ℝ)):=by ring
              _=_:=by rw [←Real.rpow_add hR',show (α:ℝ)+ -(m+1:ℕ)= (α:ℝ)-(m+1:ℕ) by ring]
          · rw [indicator_of_notMem H,indicator_of_notMem H];ring
    · rw [show g y=0 from indicator_of_notMem h _,abs_zero]
      exact mul_nonneg hD (radialPower_nonneg _ _ _)
  have hExp:0<((m+1:ℕ):ℝ)+((α:ℝ)-(m+1:ℕ)):=by linarith
  obtain ⟨hI,hB⟩:=translated_radial_scalar_bound (by omega:0<m+1) hr hExp hD x g hg hbound
  have hI':IntegrableOn (fun y=>χ y*(f y-f x)*k (x-y)) A:=(integrable_indicator_iff hA).1 hI
  refine ⟨hI',?_⟩
  rw [show (∫y,g y)=∫y in A,χ y*(f y-f x)*k (x-y) from integral_indicator hA] at hB
  simpa only [D,show ((m+1:ℕ):ℝ)+((α:ℝ)-(m+1:ℕ))=α by ring] using hB

/-- Scalar-coordinate versions of the actual uncut Hessian bound,
and the cutoff Hessian defect of compact support. -/
theorem gamma_second_partial_bound {n:ℕ}(hn:3≤n)(i j:Fin n){z:E n}(hz:z≠0):
    |partialDeriv i (partialDeriv j (gamma n)) z|≤
      (((n:ℝ)+1)/euclideanSurfaceMass n)*‖z‖^(-(n:ℝ)):=by
  have H:=gamma_hessian_norm_le hn hz
  change ‖fderiv ℝ (fun y=>fderiv ℝ (gamma n) y (stdBasis j)) z (stdBasis i)‖≤_
  rw [fderiv_apply_fixed (((gamma_smoothAt hz).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))]
  calc
    _≤‖fderiv ℝ (fderiv ℝ (gamma n)) z (stdBasis i)‖*‖stdBasis j‖:=ContinuousLinearMap.le_opNorm _ _
    _≤(‖fderiv ℝ (fderiv ℝ (gamma n)) z‖*‖stdBasis i‖)*‖stdBasis j‖:=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _≤_:=by rw [norm_stdBasis,norm_stdBasis,mul_one,mul_one];exact H.trans_eq (by ring)

theorem cutGamma_second_partial_defect_bound {n:ℕ}(hn:3≤n):
    ∃C≥0,∀ε>0,∀i j:Fin n,∀z:E n,z≠0→
      |partialDeriv i (partialDeriv j (cutGamma ε)) z-partialDeriv i (partialDeriv j (gamma n)) z|≤
        C*radialPower (Ioo 0 (3*ε)) (-(n:ℝ)) z:=by
  obtain ⟨B,hB,HB⟩:=cutGamma_hessian_norm_bound hn
  let A:=((n:ℝ)+1)/euclideanSurfaceMass n
  have hA:0≤A:=by positivity [euclideanSurfaceMass_pos (by omega:0<n)]
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro ε hε i j z hz
  by_cases h:‖z‖<3*ε
  · rw [radialPower,indicator_of_mem (show ‖z‖∈Ioo 0 (3*ε) from ⟨norm_pos_iff.mpr hz,h⟩)]
    have H:|partialDeriv i (partialDeriv j (cutGamma ε)) z|≤B*‖z‖^(-(n:ℝ)):=by
      change ‖fderiv ℝ (fun y=>fderiv ℝ (cutGamma ε) y (stdBasis j)) z (stdBasis i)‖≤_
      rw [fderiv_apply_fixed (((cutGamma_smooth (n:=n) hε).fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)]
      calc
        _≤‖fderiv ℝ (fderiv ℝ (cutGamma ε)) z (stdBasis i)‖*‖stdBasis j‖:=ContinuousLinearMap.le_opNorm _ _
        _≤(‖fderiv ℝ (fderiv ℝ (cutGamma ε)) z‖*‖stdBasis i‖)*‖stdBasis j‖:=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _≤_:=by rw [norm_stdBasis,norm_stdBasis,mul_one,mul_one];exact HB ε hε z hz
    exact (abs_sub _ _).trans ((add_le_add H (gamma_second_partial_bound hn i j hz)).trans_eq (by dsimp [A];ring))
  · have hg:=(cutGamma_outer_germ hε (show 2*ε<‖z‖ by linarith [le_of_not_gt h])).fderiv (𝕜:=ℝ)
    have he:(partialDeriv j (cutGamma ε))=ᶠ[𝓝 z]partialDeriv j (gamma n):=
      hg.mono fun y hy=>congrArg (fun L:E n→L[ℝ]ℝ=>L (stdBasis j)) hy
    change |fderiv ℝ (partialDeriv j (cutGamma ε)) z (stdBasis i)-
      fderiv ℝ (partialDeriv j (gamma n)) z (stdBasis i)|≤_
    rw [he.fderiv_eq,sub_self,abs_zero]
    exact mul_nonneg (add_nonneg hA hB) (radialPower_nonneg _ _ _)

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
