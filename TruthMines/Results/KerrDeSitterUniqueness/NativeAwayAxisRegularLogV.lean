/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialValueCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisTwistCap
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import Mathlib.Tactic

/-! The away-axis part of the regular axial logarithm estimates.
The actual physical target first jet controls the regular logarithm
after subtracting the logarithm of the angular sine. Uniform value
and slope bounds give the required rectangular Holder estimate and
the ordinary fourth gradient moment, including both horizon sides. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The sine term removed in the regular logarithm, at an actual
positive angular point. Its derivative formula is independent of
the physical horizontal modulus. -/
theorem physicalLogSine_hasFDerivAt {z:E₂}(hz: z 1 ∈ Ioo 0 Real.pi):
    HasFDerivAt (fun w:E₂=>Real.log (Real.sin (w 1)))
      ((Real.cos (z 1)/Real.sin (z 1)) • EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)) z:=by
  let L:=EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)
  have H:HasDerivAt (fun t:ℝ=>Real.log (Real.sin t))
      (Real.cos (z 1)/Real.sin (z 1)) (L z):=
    (Real.hasDerivAt_sin (z 1)).log (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
  change HasFDerivAt ((fun t:ℝ=>Real.log (Real.sin t)) ∘ ⇑L)
    ((Real.cos (z 1)/Real.sin (z 1)) • L) z
  exact H.comp_hasFDerivAt z L.hasFDerivAt

/-- The exact physical first jet of the regular logarithm. The
identity is local in the angular coordinate, so also holds at
both horizon points of the closed horizontal interval. -/
theorem physicalRegularLogV_fderiv_eq (S:Space){z:E₂}(hz:z 1∈Ioo 0 Real.pi):
    fderiv ℝ (physicalTargetScalar S (regularLogV S)) z=
      fderiv ℝ (physicalTargetScalar S (fun p=>Real.log (S.V p))) z-
      ((Real.cos (z 1)/Real.sin (z 1)) • EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)):=by
  let f:=physicalTargetScalar S (regularLogV S)
  let g:=physicalTargetScalar S (fun p=>Real.log (S.V p))
  let h:=fun w:E₂=>Real.log (Real.sin (w 1))
  have hreg:ContDiff ℝ ∞ f:=(regularLogV_smooth S).comp (physicalTargetPoint_smooth S)
  have hg:g=ᶠ[𝓝 z] fun w=>f w+h w:=by
    filter_upwards [(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hz)] with w hw
    have hs:0<Real.sin (w 1):=Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2
    have hp:0<S.v₀ (physicalTargetPoint S w):=vProfile_pos S _
    change Real.log (Real.sin (w 1)*S.v₀ (physicalTargetPoint S w))=
      Real.log (S.v₀ (physicalTargetPoint S w))+Real.log (Real.sin (w 1))
    rw [Real.log_mul hs.ne' hp.ne',add_comm]
  have hsum:HasFDerivAt g (fderiv ℝ f z+
      ((Real.cos (z 1)/Real.sin (z 1)) • EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2))) z:=
    ((hreg.differentiable (by simp) z).hasFDerivAt.add
      (physicalLogSine_hasFDerivAt hz)).congr_of_eventuallyEq hg
  change fderiv ℝ f z=_
  rw [hsum.fderiv,add_sub_cancel_right]

private theorem physicalLogSine_projection_norm :
    ‖EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)‖≤1:=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w=>by
      change |w 1|≤1*‖w‖
      rw [one_mul]
      exact microscopic_coordinate_abs_le w (1:Fin 2))

private theorem away_sine_lower {δ y:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi/2)
    (hy:y∈Icc δ (Real.pi-δ)):Real.sin δ≤Real.sin y:=by
  by_cases h:y≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hy.1
  · rw [←Real.sin_pi_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith [hy.2])

private theorem away_logSine_norm_le {δ:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi/2)
    {z:E₂}(hz:z 1∈Icc δ (Real.pi-δ)):
    ‖(Real.cos (z 1)/Real.sin (z 1)) • EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)‖
      ≤ (Real.sin δ)⁻¹:=by
  have hs:0<Real.sin δ:=Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hs':0<Real.sin (z 1):=hs.trans_le (away_sine_lower hδ hδπ hz)
  have hco:|Real.cos (z 1)|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hf:|Real.cos (z 1)/Real.sin (z 1)|≤(Real.sin δ)⁻¹:=by
    rw [abs_div,abs_of_pos hs',←one_div]
    exact (div_le_div_of_nonneg_right hco hs'.le).trans
      (one_div_le_one_div_of_le hs (away_sine_lower hδ hδπ hz))
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _≤|Real.cos (z 1)/Real.sin (z 1)| * 1:=
      mul_le_mul_of_nonneg_left physicalLogSine_projection_norm (abs_nonneg _)
    _≤_:=(mul_one _).le.trans hf

private theorem physical_band_convex (S:Space)(δ:ℝ):
    Convex ℝ (cornerPackedRect 0 (S.μ*Real.pi) δ (Real.pi-δ)):=by
  intro x hx y hy a b ha hb hab
  change x 0∈Icc 0 (S.μ*Real.pi)∧x 1∈Icc δ (Real.pi-δ) at hx
  change y 0∈Icc 0 (S.μ*Real.pi)∧y 1∈Icc δ (Real.pi-δ) at hy
  change (a • x+b • y) 0∈Icc 0 (S.μ*Real.pi)∧
    (a • x+b • y) 1∈Icc δ (Real.pi-δ)
  simp only [PiLp.add_apply,PiLp.smul_apply]
  exact ⟨(convex_Icc _ _) hx.1 hy.1 ha hb hab,(convex_Icc _ _) hx.2 hy.2 ha hb hab⟩

/-- Genuine uniform regular-logarithm estimates on the entire
physical closed rectangle away from the axes. No upper bound on
the horizontal modulus is used. The fourth moment conclusion is
local on any admitted finite horizontal subrectangle. -/
theorem fixedSpin_awayAxis_regularLogV_physical_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      let f:=physicalTargetScalar S (regularLogV S)
      let K:=cornerPackedRect 0 (S.μ*Real.pi) δ (Real.pi-δ)
      (∀z∈K,|f z|≤C∧‖fderiv ℝ f z‖≤C)∧
      (∀z∈K,∀w∈K,|f z-f w|≤C*‖z-w‖∧
        |f z-f w|≤2*C*‖z-w‖^(3/5:ℝ))∧
      ∀a b:ℝ,0≤a→a≤b→b≤S.μ*Real.pi→
        let D:=cornerPackedRect a b δ (Real.pi-δ)
        IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) D∧
          (∫z in D,‖fderiv ℝ f z‖^4)≤C^4*volume.real D:=by
  obtain ⟨M,hM,HM⟩:=fixedSpin_regularLogV_uniform_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨B,hB,HB⟩:=fixedSpin_awayAxis_physical_firstJet_bounds (A:=A) hΛ hJ hδ hδπ
  let C:=max M (Real.sqrt B+(Real.sin δ)⁻¹)
  have hC:0≤C:=hM.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro S T hS hT hAl hAr
  let f:=physicalTargetScalar S (regularLogV S)
  let K:=cornerPackedRect 0 (S.μ*Real.pi) δ (Real.pi-δ)
  have fs:ContDiff ℝ ∞ f:=(regularLogV_smooth S).comp (physicalTargetPoint_smooth S)
  have H:∀z∈K,|f z|≤C∧‖fderiv ℝ f z‖≤C:=by
    intro z hz
    change z 0∈Icc 0 (S.μ*Real.pi)∧z 1∈Icc δ (Real.pi-δ) at hz
    have hp:physicalTargetPoint S z∈Icc 0 Real.pi ×ˢ Icc 0 Real.pi:=by
      change (z 0/S.μ,z 1)∈_
      exact ⟨⟨div_nonneg hz.1.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2
        (by linarith [hz.1.2])⟩,⟨hδ.le.trans hz.2.1,by linarith [hz.2.2]⟩⟩
    have hy:z 1∈Ioo 0 Real.pi:=⟨hδ.trans_le hz.2.1,by linarith [hz.2.2]⟩
    have Hjet:=
      (HB S T hS hT hAl hAr z hz.1 hz.2).1
    have Hnonneg:0≤∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i (physicalTargetPoint S z))^2:=
      Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have Hlog:‖fderiv ℝ (physicalTargetScalar S (fun p=>Real.log (S.V p))) z‖≤Real.sqrt B:=by
      have he:=Real.sq_sqrt hB
      nlinarith [norm_nonneg (fderiv ℝ (physicalTargetScalar S (fun p=>Real.log (S.V p))) z),
        Real.sqrt_nonneg B]
    refine ⟨(HM S T hS hT hAl hAr _ hp).trans (le_max_left _ _),?_⟩
    change ‖fderiv ℝ (physicalTargetScalar S (regularLogV S)) z‖≤_
    rw [physicalRegularLogV_fderiv_eq S hy]
    exact (norm_sub_le _ _).trans ((add_le_add Hlog (away_logSine_norm_le hδ hδπ hz.2)).trans
      (le_max_right _ _))
  change (∀z∈K,|f z|≤C∧‖fderiv ℝ f z‖≤C)∧_
  refine ⟨H,?_,?_⟩
  · intro z hz w hw
    have hLip:|f z-f w|≤C*‖z-w‖:=by
      simpa only [Real.norm_eq_abs] using (physical_band_convex S δ).norm_image_sub_le_of_norm_fderiv_le
        (fun x _=>(fs.differentiable (by simp) x)) (fun x hx=>(H x hx).2) hw hz
    refine ⟨hLip,?_⟩
    by_cases hzw:z=w
    · subst w
      simp
    by_cases ht:‖z-w‖≤1
    · have hd:0<‖z-w‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      have hp:‖z-w‖≤‖z-w‖^(3/5:ℝ):=by
        calc
          ‖z-w‖ = ‖z-w‖^(1:ℝ):=(Real.rpow_one _).symm
          _≤_:=Real.rpow_le_rpow_of_exponent_ge hd ht (by norm_num)
      exact hLip.trans ((mul_le_mul_of_nonneg_left hp hC).trans
        (by nlinarith [Real.rpow_nonneg (norm_nonneg (z-w)) (3/5:ℝ)]))
    · have h1:1≤‖z-w‖^(3/5:ℝ):=Real.one_le_rpow (le_of_not_ge ht) (by norm_num)
      have Hzw:|f z-f w|≤|f z|+|f w|:=by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (f z) (-f w)
      exact Hzw.trans (show |f z|+|f w|≤_ by
        calc _≤2*C:=by linarith [(H z hz).1,(H w hw).1]
          _≤_:=by nlinarith)
  · intro a b ha hab hb
    let D:=cornerPackedRect a b δ (Real.pi-δ)
    have hD:IsCompact D:=cornerPackedRect_compact _ _ _ _
    have hsub:D⊆K:=by
      intro z hz
      change z 0∈Icc a b∧z 1∈Icc δ (Real.pi-δ) at hz
      exact ⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,hz.2⟩
    have hInt:IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) D:=
      (((fs.fderiv_right (m:=∞) (by simp)).continuous.norm.pow 4).continuousOn).integrableOn_compact hD
    have hcInt:IntegrableOn (fun _:E₂=>C^4) D:=integrableOn_const hD.measure_lt_top.ne
    refine ⟨hInt,?_⟩
    have Hi:=setIntegral_mono_on hInt hcInt hD.measurableSet fun z hz=>
      pow_le_pow_left₀ (norm_nonneg _) (H z (hsub hz)).2 4
    simpa only [setIntegral_const,smul_eq_mul,mul_comm] using Hi

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
