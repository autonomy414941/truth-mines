/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreModes
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
public import TruthMines.Core.Analysis.HyperbolicPDE.VariationalCauchy
public import Mathlib.MeasureTheory.Integral.Prod
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
import Mathlib.Tactic

/-! # Actual finite-energy angular mode integrability

The angular sections need only be integrable almost everywhere.
Ordinary product Fubini and the squared Cauchy--Schwarz inequality
control the genuine weighted mode on each finite time slab.
The positive-index mean vanishes, making the unit square bounds
independent of any chosen central scalar reference. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval ENNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual product slab measure uses the same closed angular
rectangle, since the time endpoints have zero measure. -/
theorem cornerSlab_product_eq_rect (a b:ℝ):
    (slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))=
      volume.restrict (rect a b (Real.pi/2)):=by
  unfold slab rect
  rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_restrict]
  exact Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioc_ae_eq_Icc EventuallyEq.rfl)

theorem cornerSlab_ae_interior (a b:ℝ):
    ∀ᵐ z∂((slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))),
      z∈Ioc a b×ˢIoo 0 (Real.pi/2):=by
  unfold slab
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)

/-- Local continuity on the actual open angular strip and a finite
ordinary squared integral on the closed rectangle suffice for genuine
L² and L¹ data on the product slab. No pointwise edge data is used. -/
theorem cornerSlab_memLp_two {f:OrbitPlane → ℝ}(a b:ℝ)
    (hf:ContinuousOn f (univ×ˢIoo 0 (Real.pi/2)))
    (h2:IntegrableOn (fun p=>f p^2) (rect a b (Real.pi/2))):
    MemLp f 2 ((slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))):=by
  classical
  let μ:Measure OrbitPlane:=(slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))
  let U:Set OrbitPlane:=univ×ˢIoo 0 (Real.pi/2)
  have hU:MeasurableSet U:=MeasurableSet.univ.prod measurableSet_Ioo
  let F:=U.piecewise f (fun _=>0)
  have hF:Measurable F:=hf.measurable_piecewise continuous_zero.continuousOn hU
  have hEq:F=ᵐ[μ] f:=by
    filter_upwards [cornerSlab_ae_interior a b] with z hz
    exact Set.piecewise_eq_of_mem U f (fun _=>0) ⟨mem_univ _,hz.2⟩
  have hm:AEStronglyMeasurable f μ:=hF.aestronglyMeasurable.congr hEq
  apply (memLp_two_iff_integrable_sq hm).2
  dsimp [μ]
  rw [cornerSlab_product_eq_rect] -- actual equality of integration measures
  exact h2

theorem cornerSlab_integrable_of_square {f:OrbitPlane → ℝ}(a b:ℝ)
    (hf:ContinuousOn f (univ×ˢIoo 0 (Real.pi/2)))
    (h2:IntegrableOn (fun p=>f p^2) (rect a b (Real.pi/2))):
    Integrable f ((slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))):=by
  let : IsFiniteMeasure (slab a b) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Icc 0 (Real.pi/2))) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact (cornerSlab_memLp_two a b hf h2).integrable (by norm_num)

private theorem integral_sq_bound_finite {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[IsFiniteMeasure μ]{f:X → ℝ}(hf:MemLp f 2 μ):
    |∫x,f x ∂μ|^2≤μ.real univ*(∫x,f x^2 ∂μ):=by
  have h1:MemLp (fun _:X=>(1:ℝ)) 2 μ:=memLp_const _
  have H:=integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,←Real.sqrt_eq_rpow,one_pow,
    integral_const,smul_eq_mul,mul_one] at H
  simp_rw [sq_abs] at H
  have J:(∫x,|f x| ∂μ)^2≤μ.real univ*(∫x,f x^2 ∂μ):=by
    have H2:=pow_le_pow_left₀ (integral_nonneg fun _=>abs_nonneg _) H 2
    rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _),Real.sq_sqrt measureReal_nonneg,mul_comm] at H2
    exact H2
  have hnorm:|∫x,f x ∂μ|≤∫x,|f x| ∂μ:=by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) f)
  exact (pow_le_pow_left₀ (abs_nonneg _) hnorm 2).trans J

private theorem cornerMode_weighted_integrable {f:OrbitPlane → ℝ} {a b B:ℝ}(j:ℕ)(_hB:0≤B)
    (hW:∀θ∈Icc 0 (Real.pi/2),|Real.sin (2*θ)*cornerLegendreProfile j θ|≤B)
    (hf:ContinuousOn f (univ×ˢIoo 0 (Real.pi/2)))
    (h2:IntegrableOn (fun p=>f p^2) (rect a b (Real.pi/2))):
    MemLp (fun p:OrbitPlane=>Real.sin (2*p.2)*cornerLegendreProfile j p.2*f p) 2
      ((slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))):=by
  let μ:Measure OrbitPlane:=(slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))
  let W:=fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ
  have hWc:Continuous W:=(Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (cornerLegendreProfile_smooth j).continuous
  have hF:=cornerSlab_memLp_two a b hf h2
  have hm:AEStronglyMeasurable (fun p:OrbitPlane=>W p.2*f p) μ:=
    (hWc.comp continuous_snd).aestronglyMeasurable.mul hF.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have hI:Integrable (fun p:OrbitPlane=>f p^2) μ:=by dsimp [μ];rw [cornerSlab_product_eq_rect];exact h2
  apply (hI.const_mul (B^2)).mono' (hm.pow 2)
  filter_upwards [cornerSlab_ae_interior a b] with p hp
  change |(W p.2*f p)^2|≤B^2*f p^2
  rw [abs_of_nonneg (sq_nonneg _),mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hW p.2 (Ioo_subset_Icc_self hp.2)) 2)
    (sq_nonneg _)

/-- True mode square bound on any finite slab, using only actual
local continuity and the ordinary squared integral of the field. -/
theorem cornerLegendreMode_finite_energy (j:ℕ) {a b B:ℝ}(hB:0≤B)
    (hW:∀θ∈Icc 0 (Real.pi/2),|Real.sin (2*θ)*cornerLegendreProfile j θ|≤B)
    (f:OrbitPlane → ℝ)(hf:ContinuousOn f (univ×ˢIoo 0 (Real.pi/2)))
    (h2:IntegrableOn (fun p=>f p^2) (rect a b (Real.pi/2))):
    Integrable (cornerLegendreMode f j) (slab a b)∧
    Integrable (fun t=>cornerLegendreMode f j t^2) (slab a b)∧
    (∫t,cornerLegendreMode f j t^2 ∂slab a b)≤
      (B^2*(Real.pi/2))*(∫p in rect a b (Real.pi/2),f p^2):=by
  let ν:Measure ℝ:=volume.restrict (Icc 0 (Real.pi/2))
  let μ:Measure ℝ:=slab a b
  let:IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let W:=fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ
  let F:=fun p:OrbitPlane=>W p.2*f p
  have hF:MemLp F 2 (μ.prod ν):=cornerMode_weighted_integrable j hB hW hf h2
  have hFi:Integrable F (μ.prod ν):=hF.integrable (by norm_num)
  have hF2:Integrable (fun p=>F p^2) (μ.prod ν):=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
  have hf2:Integrable (fun p=>f p^2) (μ.prod ν):=by rw [cornerSlab_product_eq_rect];exact h2
  have hfi:Integrable f (μ.prod ν):=cornerSlab_integrable_of_square a b hf h2
  have he:cornerLegendreMode f j=fun t=>∫θ,F (t,θ) ∂ν:=funext fun t=>cornerLegendreMode_eq_integral_Icc f j t
  have hmode:Integrable (cornerLegendreMode f j) μ:=he.symm ▸ hFi.integral_prod_left
  have hpoint:∀ᵐ t ∂μ,cornerLegendreMode f j t^2≤(B^2*(Real.pi/2))*(∫θ,f (t,θ)^2 ∂ν):=by
    filter_upwards [hFi.prod_right_ae,hF2.prod_right_ae,hf2.prod_right_ae] with t ht1 ht2 ht3
    have hFsec:MemLp (fun θ=>F (t,θ)) 2 ν:=(memLp_two_iff_integrable_sq ht1.aestronglyMeasurable).2 ht2
    have H:=integral_sq_bound_finite ν hFsec
    have hvol:ν.real univ=Real.pi/2:=by
      unfold ν
      rw [measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by positivity),sub_zero]
    rw [hvol,←show cornerLegendreMode f j t=∫θ,F (t,θ) ∂ν from congrFun he t,sq_abs] at H
    have HI:(∫θ,F (t,θ)^2 ∂ν)≤B^2*(∫θ,f (t,θ)^2 ∂ν):=by
      rw [←integral_const_mul]
      apply integral_mono_ae ht2 (ht3.const_mul (B^2))
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc 0 (Real.pi/2)))] with θ hθ
      change (W θ*f (t,θ))^2≤B^2*f (t,θ)^2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hW θ hθ) 2) (sq_nonneg _)
    exact H.trans ((mul_le_mul_of_nonneg_left HI (by positivity)).trans_eq (by ring))
  have hJ:Integrable (fun t=>(B^2*(Real.pi/2))*(∫θ,f (t,θ)^2 ∂ν)) μ:=hf2.integral_prod_left.const_mul _
  have hi:Integrable (fun t=>cornerLegendreMode f j t^2) μ:=by
    apply hJ.mono' (hmode.aestronglyMeasurable.pow 2)
    filter_upwards [hpoint] with t ht
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hmode,hi,?_⟩
  calc
    _≤∫t,(B^2*(Real.pi/2))*(∫θ,f (t,θ)^2 ∂ν) ∂μ:=integral_mono_ae hi hJ hpoint
    _=_:=by rw [integral_const_mul,←integral_prod _ hf2,cornerSlab_product_eq_rect]

/-- Actual positive-index angular projection annihilates a central
constant, almost everywhere on each finite time slab. -/
theorem cornerLegendreMode_sub_reference_ae (j:ℕ)(hj:0<j){a b:ℝ}
    (f:OrbitPlane → ℝ)(m:ℝ)(hf:ContinuousOn f (univ×ˢIoo 0 (Real.pi/2)))
    (h2:IntegrableOn (fun p=>f p^2) (rect a b (Real.pi/2))):
    cornerLegendreMode (fun p=>f p-m) j=ᵐ[slab a b] cornerLegendreMode f j:=by
  let W:=fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ
  have hWc:Continuous W:=(Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (cornerLegendreProfile_smooth j).continuous
  obtain ⟨B,hB⟩:=(isCompact_Icc : IsCompact (Icc 0 (Real.pi/2))).exists_bound_of_continuousOn hWc.continuousOn
  have hFis:Integrable (fun p:OrbitPlane=>W p.2*f p) ((slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))):=by
    let:IsFiniteMeasure (slab a b):=isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    let:IsFiniteMeasure (volume.restrict (Icc 0 (Real.pi/2))):=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have hh:∀θ∈Icc 0 (Real.pi/2),|Real.sin (2*θ)*cornerLegendreProfile j θ|≤max B 0:=fun θ hθ=>(hB θ hθ).trans (le_max_left _ _)
    exact (cornerMode_weighted_integrable j (le_max_right _ _) hh hf h2).integrable (by norm_num)
  filter_upwards [hFis.prod_right_ae] with t ht
  rw [cornerLegendreMode_eq_integral_Icc,cornerLegendreMode_eq_integral_Icc]
  change (∫θ in Icc 0 (Real.pi/2),W θ*(f (t,θ)-m))=∫θ in Icc 0 (Real.pi/2),W θ*f (t,θ)
  have E:(fun θ=>W θ*(f (t,θ)-m))=fun θ=>W θ*f (t,θ)-m*W θ:=by funext θ;ring
  have hMi:Integrable (fun θ=>m*W θ) (volume.restrict (Icc 0 (Real.pi/2))):=
    (continuous_const.mul hWc).continuousOn.integrableOn_compact isCompact_Icc
  rw [E,integral_sub ht hMi,integral_const_mul,show (∫θ in Icc 0 (Real.pi/2),W θ)=0 from
    cornerLegendre_profile_weighted_mean_Icc_zero j hj,mul_zero,sub_zero]

/-- A common constant bounds the actual smooth angular weight on its
closed finite interval. -/
private theorem cornerLegendre_weight_bound (j:ℕ):
    ∃B≥0,∀θ∈Icc 0 (Real.pi/2),|Real.sin (2*θ)*cornerLegendreProfile j θ|≤B:=by
  have hW:Continuous (fun θ:ℝ=>Real.sin (2*θ)*cornerLegendreProfile j θ):=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul (cornerLegendreProfile_smooth j).continuous
  obtain ⟨B,hB⟩:=(isCompact_Icc : IsCompact (Icc 0 (Real.pi/2))).exists_bound_of_continuousOn hW.continuousOn
  exact ⟨max B 0,le_max_right _ _,fun θ hθ=>(hB θ hθ).trans (le_max_left _ _)⟩

/-- The actual mode and projected first time derivative have ordinary
local L¹ data on each finite slab, without globally smooth edges. -/
theorem cornerLegendreMode_local_integrability (j:ℕ)(h:OrbitPlane → ℝ)
    (hs:ContDiffOn ℝ ∞ h (univ×ˢIoo 0 (Real.pi/2)))
    (h2:∀a b:ℝ,a<b→IntegrableOn (fun p=>h p^2) (rect a b (Real.pi/2)))
    (ht2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 0 h p^2) (rect a b (Real.pi/2))):
    ∀a b:ℝ,a<b→Integrable (cornerLegendreMode h j) (slab a b)∧
      Integrable (cornerLegendreMode (orbD 0 h) j) (slab a b):=by
  obtain ⟨B,hB,hW⟩:=cornerLegendre_weight_bound j
  have hU:IsOpen (univ×ˢIoo (0:ℝ) (Real.pi/2):Set OrbitPlane):=isOpen_univ.prod isOpen_Ioo
  have ht:ContinuousOn (orbD 0 h) (univ×ˢIoo 0 (Real.pi/2)):=(orbD_locally_smooth hU hs 0).continuousOn
  intro a b hab
  exact ⟨(cornerLegendreMode_finite_energy j hB hW h hs.continuousOn (h2 a b hab)).1,
    (cornerLegendreMode_finite_energy j hB hW (orbD 0 h) ht (ht2 a b hab)).1⟩

/-- Uniform centered finite-energy data on unit rectangles imply
ordinary uniform L² bounds for the actual positive-index angular
mode and its projected time derivative. The arbitrary reference m
is eliminated by the true weighted zero mean, not by a trace limit. -/
theorem cornerLegendreMode_unit_square_bounds (j:ℕ)(hj:0<j){N:ℝ}(hN:0≤N)
    (h:OrbitPlane → ℝ)(hs:ContDiffOn ℝ ∞ h (univ×ˢIoo 0 (Real.pi/2)))
    (h2:∀a b:ℝ,a<b→IntegrableOn (fun p=>h p^2) (rect a b (Real.pi/2)))
    (ht2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 0 h p^2) (rect a b (Real.pi/2)))
    (hθ2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 1 h p^2) (rect a b (Real.pi/2)))
    (hmom:∀s:ℝ,∃m:ℝ,(∫p in rect s (s+1) (Real.pi/2),(h p-m)^2+(orbD 0 h p)^2+(orbD 1 h p)^2)≤N):
    ∃K≥0,∀s:ℝ,
      Integrable (fun t=>cornerLegendreMode h j t^2) (slab s (s+1))∧
      Integrable (fun t=>cornerLegendreMode (orbD 0 h) j t^2) (slab s (s+1))∧
      (∫t,cornerLegendreMode h j t^2+cornerLegendreMode (orbD 0 h) j t^2 ∂slab s (s+1))≤K:=by
  obtain ⟨B,hB,hW⟩:=cornerLegendre_weight_bound j
  let K:=2*(B^2*(Real.pi/2))*N
  have hU:IsOpen (univ×ˢIoo (0:ℝ) (Real.pi/2):Set OrbitPlane):=isOpen_univ.prod isOpen_Ioo
  have ht:ContinuousOn (orbD 0 h) (univ×ˢIoo 0 (Real.pi/2)):=(orbD_locally_smooth hU hs 0).continuousOn
  refine ⟨K,by unfold K;positivity,?_⟩
  intro s
  obtain ⟨m,hm⟩:=hmom s
  let μ:= (slab s (s+1)).prod (volume.restrict (Icc 0 (Real.pi/2)))
  let R:=rect s (s+1) (Real.pi/2)
  let f:=fun p=>h p-m
  have hab:s<s+1:=by linarith
  let :IsFiniteMeasure (slab s (s+1)):=isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let :IsFiniteMeasure (volume.restrict (Icc 0 (Real.pi/2))):=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hL2:MemLp h 2 μ:=cornerSlab_memLp_two s (s+1) hs.continuousOn (h2 _ _ hab)
  have hF2:MemLp f 2 μ:=hL2.sub (memLp_const m)
  have hfi:IntegrableOn (fun p=>f p^2) R:=by
    have H:Integrable (fun p=>f p^2) μ:=(memLp_two_iff_integrable_sq hF2.aestronglyMeasurable).1 hF2
    dsimp [μ] at H
    rw [cornerSlab_product_eq_rect] at H
    exact H
  have hti:IntegrableOn (fun p=>orbD 0 h p^2) R:=ht2 _ _ hab
  have hθi:IntegrableOn (fun p=>orbD 1 h p^2) R:=hθ2 _ _ hab
  change (∫p in R,f p^2+(orbD 0 h p)^2+(orbD 1 h p)^2)≤N at hm
  have hsum:(∫p in R,f p^2+(orbD 0 h p)^2+(orbD 1 h p)^2)=
      (∫p in R,f p^2)+(∫p in R,(orbD 0 h p)^2)+(∫p in R,(orbD 1 h p)^2):=by
    simpa only [Pi.add_apply,integral_add hfi hti] using
      (integral_add (hfi.add hti) hθi)
  rw [hsum] at hm
  have hfN:(∫p in R,f p^2)≤N:=by
    linarith [setIntegral_nonneg (μ:=volume) (s:=R) (by exact measurableSet_Icc.prod measurableSet_Icc) (fun p _=>sq_nonneg (orbD 0 h p)),
      setIntegral_nonneg (μ:=volume) (s:=R) (by exact measurableSet_Icc.prod measurableSet_Icc) (fun p _=>sq_nonneg (orbD 1 h p))]
  have htN:(∫p in R,(orbD 0 h p)^2)≤N:=by
    linarith [setIntegral_nonneg (μ:=volume) (s:=R) (by exact measurableSet_Icc.prod measurableSet_Icc) (fun p _=>sq_nonneg (f p)),
      setIntegral_nonneg (μ:=volume) (s:=R) (by exact measurableSet_Icc.prod measurableSet_Icc) (fun p _=>sq_nonneg (orbD 1 h p))]
  obtain ⟨_,hFs,hFm⟩:=cornerLegendreMode_finite_energy j hB hW f (hs.continuousOn.sub continuousOn_const) hfi
  obtain ⟨_,hTs,hTm⟩:=cornerLegendreMode_finite_energy j hB hW (orbD 0 h) ht hti
  have hAE:cornerLegendreMode f j=ᵐ[slab s (s+1)] cornerLegendreMode h j:=
    cornerLegendreMode_sub_reference_ae j hj h m hs.continuousOn (h2 _ _ hab)
  have hAE2:(fun t=>cornerLegendreMode f j t^2)=ᵐ[slab s (s+1)] (fun t=>cornerLegendreMode h j t^2):=
    hAE.mono (fun t ht=>congrArg (fun v:ℝ=>v^2) ht)
  have hHs:=hFs.congr hAE2
  have hHm:(∫t,cornerLegendreMode h j t^2 ∂slab s (s+1))≤(B^2*(Real.pi/2))*N:=by
    rw [←integral_congr_ae hAE2]
    exact hFm.trans (mul_le_mul_of_nonneg_left hfN (by positivity))
  have hTm':(∫t,cornerLegendreMode (orbD 0 h) j t^2 ∂slab s (s+1))≤(B^2*(Real.pi/2))*N:=
    hTm.trans (mul_le_mul_of_nonneg_left htN (by positivity))
  refine ⟨hHs,hTs,?_⟩
  rw [show (∫t,cornerLegendreMode h j t^2+cornerLegendreMode (orbD 0 h) j t^2 ∂slab s (s+1)) = _ from integral_add hHs hTs]
  unfold K
  linarith only [hHm,hTm']

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
