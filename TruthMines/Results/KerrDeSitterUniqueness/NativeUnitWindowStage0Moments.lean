/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowReflectionTransfer
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerUnconditionalPolarIntegrability
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessUnitWindow
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
import Mathlib.Tactic

/-! # Two actual Stage-0 moment inputs to the unit-window axis estimate

The genuine clipped-unit cubic conformal moment controls the potential
3/2 moment. The earlier weighted energy estimate controls the
weighted L1 of the actual regularized sigma sum. Both estimates
transfer across the physical horizons by even reflection; no modulus
ceiling or global area integral is used.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem clipped_axis_rect_subset (north:Bool){δ a b a' b':ℝ}
    (ha:a'≤a)(hb:b≤b'):
    nativeOpenAxisPhysicalPackedRect north δ a b⊆nativeOpenAxisPhysicalPackedRect north δ a' b':=by
  intro z hz
  change (a≤z 0∧z 0≤b)∧z 1∈Icc _ _ at hz
  change (a'≤z 0∧z 0≤b')∧z 1∈Icc _ _
  exact ⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,hz.2⟩

private theorem physical_horizon_reflect_target (S:Space)(right:Bool)(z:E₂):
    physicalTargetPoint S (horizonAffine (if right then 2*(S.μ*Real.pi) else 0) 0 true z)=
      ((if right then 2*Real.pi-(physicalTargetPoint S z).1 else -(physicalTargetPoint S z).1),
        (physicalTargetPoint S z).2):=by
  have h:=horizonAffine_coords (if right then 2*(S.μ*Real.pi) else 0) 0 true z
  apply Prod.ext
  · change (horizonAffine _ _ _ z) 0/S.μ=(if right then 2*Real.pi-z 0/S.μ else -(z 0/S.μ))
    rw [h.1]
    cases right
    · simp
      field_simp [S.μ_pos.ne']
    · simp
      field_simp [S.μ_pos.ne']
      ring
  · change (horizonAffine _ _ _ z) 1=z 1
    simpa using h.2

private theorem physical_weighted_logs_le_window (S:Space)(T:GlobalTwist S)
    {a b δ:ℝ}(hδπ:δ≤Real.pi)
    (north:Bool):
    let F:=fun z:E₂=>|Real.sin (physicalTargetPoint S z).2| *
      (|S.a (physicalTargetPoint S z)|+|regularLogV S (physicalTargetPoint S z)|)
    let P:=nativeOpenAxisPhysicalPackedRect north δ a b
    (∫z in P,F z)≤S.μ*(∫p in Icc (a/S.μ) (b/S.μ)×ˢIcc (0:ℝ) Real.pi,
      Real.sin p.2*(compactnessEnergy S T p+|S.a p|+|regularLogV S p|)):=by
  intro F P
  let K:=Icc (a/S.μ) (b/S.μ)×ˢIcc (0:ℝ) Real.pi
  let f:OrbitPlane→ℝ:=fun p=>|Real.sin p.2| * (|S.a p|+|regularLogV S p|)
  let g:OrbitPlane→ℝ:=fun p=>Real.sin p.2*(compactnessEnergy S T p+|S.a p|+|regularLogV S p|)
  have hf:Continuous f:=(Real.continuous_sin.comp continuous_snd).abs.mul
    (S.a_smooth.continuous.abs.add (regularLogV_smooth S).continuous.abs)
  have hg:Continuous g:=(Real.continuous_sin.comp continuous_snd).mul
    (((compactnessEnergy_smooth S T).continuous.add S.a_smooth.continuous.abs).add
      (regularLogV_smooth S).continuous.abs)
  have hi:IntegrableOn f K:=hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj:IntegrableOn g K:=hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsub:P⊆physicalTargetPoint S ⁻¹' K:=by
    intro z hz
    change (a≤z 0∧z 0≤b)∧z 1∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ) at hz
    change (a/S.μ≤z 0/S.μ∧z 0/S.μ≤b/S.μ)∧0≤z 1∧z 1≤Real.pi
    refine ⟨⟨(div_le_div_iff_of_pos_right S.μ_pos).2 hz.1.1,
      (div_le_div_iff_of_pos_right S.μ_pos).2 hz.1.2⟩,?_⟩
    cases north
    · change (a≤z 0∧z 0≤b)∧Real.pi-δ≤z 1∧z 1≤Real.pi at hz
      constructor <;> linarith [hz.2.1,hz.2.2]
    · change (a≤z 0∧z 0≤b)∧0≤z 1∧z 1≤δ at hz
      exact ⟨hz.2.1,hz.2.2.trans hδπ⟩
  have hn(z:E₂):0≤F z:=by unfold F;positivity
  calc
    _≤∫z in physicalTargetPoint S ⁻¹' K,F z:=
      setIntegral_mono_set (physicalTargetPoint_integrableOn S hi)
        (Eventually.of_forall hn) hsub.eventuallySubset
    _=S.μ*(∫p in K,f p):=physicalTargetPoint_integral S f K
    _≤S.μ*(∫p in K,g p):=mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hi hj (measurableSet_Icc.prod measurableSet_Icc) (fun p hp=>by
        have hs:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
        unfold f g
        rw [abs_of_nonneg hs]
        apply mul_le_mul_of_nonneg_left _ hs
        linarith [compactnessEnergy_nonneg S T p])) S.μ_pos.le

/-- The same Stage-0 estimate also retains the weighted L1 moment
of the regular axial logarithm on the identical reflected half-disk.
This is a joint actual moment estimate; no derivative energy of the
regular axial logarithm or twist estimate is inferred. -/
theorem fixedSpin_unitWindow_axis_stage0_moments_with_axialLog {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,2*R<Real.pi∧∃M≥0,∃Np≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),c∈Icc 0 (S.μ*Real.pi)→
      let D:=flatUpperHalfDisk R
      let w:=nativeUnitWindowSigmaSum S north c
      let Q:=nativeUnitWindowPotential S north c
      IntegrableOn (fun z=>z 1*|w z|) D∧
      (∫z in D,z 1*|w z|)≤M∧
      IntegrableOn (fun z=>Q z^(3/2:ℝ)) D∧
      (∫z in D,Q z^(3/2:ℝ))≤Np∧
      IntegrableOn (fun z=>z 1*|nativeUnitWindowAxialLog S north c z|) D∧
      (∫z in D,z 1*|nativeUnitWindowAxialLog S north c z|)≤M:=by
  obtain ⟨η,hη,hηδ,C,hC,HP⟩:=fixedSpin_full_physical_clipped_unit_expThree_uniform
    (A:=A) hΛ hJ hδ hδπ
  obtain ⟨ε,hε,Hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨E,hE,HE⟩:=compactness_weighted_unit_window hΛ hJ
  let R:=min (η/2) (min (ε/8) (min (1/4) (Real.pi/8)))
  have hR:0<R:=by unfold R;exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by norm_num) (by positivity)))
  have hRη:R≤η/2:=min_le_left _ _
  have hRε:R≤ε/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hRone:R≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRπ:R≤Real.pi/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsc:ContinuousOn (fun y:ℝ=>|Real.log (sineRatio y)|) (Icc 0 R):=
    ((sineRatio_smooth.continuous.continuousOn.log (fun y hy=>
      (sineRatio_pos ⟨hy.1,hy.2.trans_lt (by linarith [Real.pi_pos])⟩).ne'))).abs
  obtain ⟨y,hy,hB⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) hsc
  let B:=|Real.log (sineRatio y)|
  have hB0:0≤B:=abs_nonneg _
  let D:=flatUpperHalfDisk R
  let M:=6*Real.pi*E+R*B*(volume:Measure E₂).real D
  let Np:=(2*Λ)^(3/2:ℝ)*(3*C)
  refine ⟨R,hR,by linarith [Real.pi_pos],M,by unfold M;positivity,Np,by positivity,?_⟩
  intro S T hS hT hAl hAr north c hc _ w Q
  let L:=S.μ*Real.pi
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hL:ε≤L:=Hfloor S hS hspin
  have hRL:R≤L:=by linarith
  let a:=max (c-R) 0
  let b:=min (c+R) L
  have ha:0≤a:=le_max_right _ _
  have hab:a≤b:=by
    apply max_le
    · exact le_min (by linarith) (by linarith [hc.2])
    · exact le_min (by linarith [hc.1]) (by linarith)
  have hb:b≤L:=min_le_right _ _
  have hlen:b-a≤2*R:=by
    linarith [min_le_left (c+R) L,le_max_left (c-R) (0:ℝ)]
  let P:=nativeOpenAxisPhysicalPackedRect north η a b
  let Amap:=nativeOpenAxisAffine north c
  let f:OrbitPlane→ℝ:=fun p=>|Real.sin p.2| * (|S.a p|+|regularLogV S p|)
  let F:E₂→ℝ:=f∘physicalTargetPoint S
  let G:E₂→ℝ:=fun z=>Real.exp (3*S.a (physicalTargetPoint S z))
  have hf:Continuous f:=(Real.continuous_sin.comp continuous_snd).abs.mul
    (S.a_smooth.continuous.abs.add (regularLogV_smooth S).continuous.abs)
  have hFc:Continuous F:=hf.comp (physicalTargetPoint_smooth S).continuous
  have hGc:Continuous G:=Real.continuous_exp.comp (continuous_const.mul
    (S.a_smooth.continuous.comp (physicalTargetPoint_smooth S).continuous))
  have hF0(z:E₂):0≤F z:=by unfold F f;dsimp;positivity
  have hG0(z:E₂):0≤G z:=(Real.exp_pos _).le
  have hFleft(z:E₂):F (horizonAffine 0 0 true z)=F z:=by
    unfold F f
    simp only [Function.comp_apply]
    rw [show physicalTargetPoint S (horizonAffine 0 0 true z)=(-(physicalTargetPoint S z).1,
      (physicalTargetPoint S z).2) from physical_horizon_reflect_target S false z]
    rw [(S.a_reflected _ _).1,(regularLogV_reflected S _ _).1]
  have hFright(z:E₂):F (horizonAffine (2*L) 0 true z)=F z:=by
    unfold F f
    simp only [Function.comp_apply]
    rw [show physicalTargetPoint S (horizonAffine (2*L) 0 true z)=(2*Real.pi-(physicalTargetPoint S z).1,
      (physicalTargetPoint S z).2) from physical_horizon_reflect_target S true z]
    rw [(S.a_reflected _ _).2.1,(regularLogV_reflected S _ _).2.1]
  have hGleft(z:E₂):G (horizonAffine 0 0 true z)=G z:=by
    unfold G
    rw [show physicalTargetPoint S (horizonAffine 0 0 true z)=(-(physicalTargetPoint S z).1,
      (physicalTargetPoint S z).2) from physical_horizon_reflect_target S false z,(S.a_reflected _ _).1]
  have hGright(z:E₂):G (horizonAffine (2*L) 0 true z)=G z:=by
    unfold G
    rw [show physicalTargetPoint S (horizonAffine (2*L) 0 true z)=(2*Real.pi-(physicalTargetPoint S z).1,
      (physicalTargetPoint S z).2) from physical_horizon_reflect_target S true z,(S.a_reflected _ _).2.1]
  have hFp:(∫z in P,F z)≤2*E:=by
    refine (physical_weighted_logs_le_window S T (a:=a) (b:=b) (δ:=η) (by linarith) north).trans ?_
    have H:=HE S T hS hT (a/S.μ) (b/S.μ) (div_nonneg ha S.μ_pos.le)
      ((div_le_div_iff_of_pos_right S.μ_pos).2 hab)
      ((div_le_iff₀ S.μ_pos).2 (by simpa [L,mul_comm] using hb))
    have eq:S.μ*(b/S.μ-a/S.μ)=b-a:=by field_simp [S.μ_pos.ne']
    rw [eq] at H
    refine H.trans ?_
    nlinarith [mul_nonneg hE.le (show 0≤1-(b-a) by linarith)]
  have hGp:(∫z in P,G z)≤C:=by
    obtain ⟨H,_⟩:=HP S T hS hT hAl hAr (c-R)
    obtain ⟨hi,hbnd⟩:=H north
    exact (setIntegral_mono_set hi (Eventually.of_forall hG0)
      (clipped_axis_rect_subset north le_rfl (min_le_min (by linarith) le_rfl)).eventuallySubset).trans hbnd
  obtain ⟨hFI,hFm⟩:=physicalHalfDisk_reflected_integral_le hR hRL (by linarith: R≤η) hc north F hFc hF0 hFleft hFright
  obtain ⟨hGI,hGm⟩:=physicalHalfDisk_reflected_integral_le hR hRL (by linarith: R≤η) hc north G hGc hG0 hGleft hGright
  have hFmass:(∫z in D,F (Amap z))≤6*E:=by linarith [hFm,hFp]
  have hGmass:(∫z in D,G (Amap z))≤3*C:=by linarith [hGm,hGp]
  have hD:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hDs:D⊆closedBall (0:E₂) R:=fun _ hz=>ball_subset_closedBall hz.1
  have coords(z:E₂)(hz:z∈D):0<z 1∧z 1≤R:=by
    have he:|z 1|≤‖z‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2)
    exact ⟨hz.2,(le_abs_self _).trans (he.trans (mem_ball_zero_iff.mp hz.1).le)⟩
  have hwC:ContinuousOn w (closedBall (0:E₂) R):=
    (nativeUnitWindowSigmaSum_smoothOn S north c).continuousOn.mono (fun z hz=>by
      have he:|z 1|≤‖z‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2)
      exact he.trans_lt ((by simpa only [mem_closedBall,dist_zero_right] using hz:‖z‖≤R).trans_lt
        (by linarith [Real.pi_pos])))
  let v:=nativeUnitWindowAxialLog S north c
  have hvC:ContinuousOn v (closedBall (0:E₂) R):=
    (nativeUnitWindowAxialLog_smoothOn S north c).continuousOn.mono (fun z hz=>by
      have he:|z 1|≤‖z‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2)
      exact he.trans_lt ((by simpa only [mem_closedBall,dist_zero_right] using hz:‖z‖≤R).trans_lt
        (by linarith [Real.pi_pos])))
  have hVI:IntegrableOn (fun z=>z 1*|v z|) D:=
    (((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.continuousOn.mul hvC.abs).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hDs
  have hWI:IntegrableOn (fun z=>z 1*|w z|) D:=
    (((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.continuousOn.mul hwC.abs).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hDs
  have point(z:E₂)(hz:z∈D):z 1*|w z|≤Real.pi*F (Amap z)+R*B:=by
    obtain ⟨hy0,hy1⟩:=coords z hz
    have hs:Real.sin (physicalTargetPoint S (Amap z)).2=Real.sin (z 1):=by
      change Real.sin (nativeOpenAxisChart S north c z).2=_
      rw [nativeOpenAxisChart_coords]
      cases north <;> simp [Real.sin_pi_sub]
    have hyS:0≤Real.sin (z 1):=Real.sin_nonneg_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_pos])
    have hh:=mul_le_mul_of_nonneg_left (Real.mul_le_sin hy0.le (by linarith [Real.pi_pos])) Real.pi_pos.le
    have e:Real.pi*(2/Real.pi*z 1)=2*z 1:=by field_simp [Real.pi_ne_zero]
    rw [e] at hh
    have hsin:z 1≤Real.pi*Real.sin (z 1):=by linarith
    have hlog:|Real.log (sineRatio (z 1))|≤B:=hB ⟨hy0.le,hy1⟩
    let p:=nativeOpenAxisChart S north c z
    have htri:|w z|≤(|S.a p|+|regularLogV S p|)+B:=by
      change |S.a p+(regularLogV S p+Real.log (sineRatio (z 1)))|≤_
      linarith [abs_add_le (S.a p) (regularLogV S p+Real.log (sineRatio (z 1))),
        abs_add_le (regularLogV S p) (Real.log (sineRatio (z 1)))]
    change _≤Real.pi*(|Real.sin p.2| * (|S.a p|+|regularLogV S p|))+R*B
    rw [show Real.sin p.2=Real.sin (z 1) from hs,abs_of_nonneg hyS]
    calc
      _≤z 1*((|S.a p|+|regularLogV S p|)+B):=mul_le_mul_of_nonneg_left htri hy0.le
      _≤_:=by
        have h1:=mul_le_mul_of_nonneg_right hsin (show 0≤|S.a p|+|regularLogV S p| by positivity)
        have h2:=mul_le_mul_of_nonneg_right hy1 hB0
        nlinarith
  have pointV(z:E₂)(hz:z∈D):z 1*|v z|≤Real.pi*F (Amap z)+R*B:=by
    obtain ⟨hy0,hy1⟩:=coords z hz
    have hs:Real.sin (physicalTargetPoint S (Amap z)).2=Real.sin (z 1):=by
      change Real.sin (nativeOpenAxisChart S north c z).2=_
      rw [nativeOpenAxisChart_coords]
      cases north <;> simp [Real.sin_pi_sub]
    have hyS:0≤Real.sin (z 1):=Real.sin_nonneg_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_pos])
    have hh:=mul_le_mul_of_nonneg_left (Real.mul_le_sin hy0.le (by linarith [Real.pi_pos])) Real.pi_pos.le
    have e:Real.pi*(2/Real.pi*z 1)=2*z 1:=by field_simp [Real.pi_ne_zero]
    rw [e] at hh
    have hsin:z 1≤Real.pi*Real.sin (z 1):=by linarith
    have hlog:|Real.log (sineRatio (z 1))|≤B:=hB ⟨hy0.le,hy1⟩
    let p:=nativeOpenAxisChart S north c z
    have htri:|v z|≤(|S.a p|+|regularLogV S p|)+B:=by
      change |regularLogV S p+Real.log (sineRatio (z 1))|≤_
      linarith [abs_add_le (regularLogV S p) (Real.log (sineRatio (z 1))),abs_nonneg (S.a p)]
    change _≤Real.pi*(|Real.sin p.2| * (|S.a p|+|regularLogV S p|))+R*B
    rw [show Real.sin p.2=Real.sin (z 1) from hs,abs_of_nonneg hyS]
    calc
      _≤z 1*((|S.a p|+|regularLogV S p|)+B):=mul_le_mul_of_nonneg_left htri hy0.le
      _≤_:=by
        have h1:=mul_le_mul_of_nonneg_right hsin (show 0≤|S.a p|+|regularLogV S p| by positivity)
        have h2:=mul_le_mul_of_nonneg_right hy1 hB0
        nlinarith
  have hconst:IntegrableOn (fun _ :E₂=>R*B) D:=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 R) |>.mono_set hDs
  have boundIntegral:(∫z in D,Real.pi*F (Amap z)+R*B)≤M:=by
    calc
      _=Real.pi*(∫z in D,F (Amap z))+(R*B)*(volume:Measure E₂).real D:=by
        have hI₁:IntegrableOn (fun z:E₂=>Real.pi*F (Amap z)) D:=hFI.const_mul _
        rw [integral_add hI₁ hconst,integral_const_mul,integral_const,smul_eq_mul]
        congr 1
        rw [mul_comm]
        simp [measureReal_def]
      _≤M:=by unfold M;linarith [mul_le_mul_of_nonneg_left hFmass Real.pi_pos.le]
  have hWmass:(∫z in D,z 1*|w z|)≤M:=
    (setIntegral_mono_on hWI ((hFI.const_mul _).add hconst) hD point).trans boundIntegral
  have hVmass:(∫z in D,z 1*|v z|)≤M:=
    (setIntegral_mono_on hVI ((hFI.const_mul _).add hconst) hD pointV).trans boundIntegral
  have peq(z:E₂):Q z^(3/2:ℝ)=(2*Λ)^(3/2:ℝ)*G (Amap z):=by
    change (2*S.Λ*Real.exp (2*(S.a (nativeOpenAxisChart S north c z))))^(3/2:ℝ)=_
    rw [hS,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 1
    unfold G
    congr 1
    change 2*S.a (nativeOpenAxisChart S north c z)*(3/2)=3*S.a (nativeOpenAxisChart S north c z)
    ring
  refine ⟨hWI,hWmass,?_,?_,hVI,hVmass⟩
  · simp_rw [peq]
    exact hGI.const_mul _
  · simp_rw [peq,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hGmass (Real.rpow_nonneg (by positivity) _)

/-- The original two Stage-0 moments, with the same public contract. -/
theorem fixedSpin_unitWindow_axis_stage0_moments {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,2*R<Real.pi∧∃M≥0,∃Np≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),c∈Icc 0 (S.μ*Real.pi)→
      let D:=flatUpperHalfDisk R
      let w:=nativeUnitWindowSigmaSum S north c
      let Q:=nativeUnitWindowPotential S north c
      IntegrableOn (fun z=>z 1*|w z|) D∧
      (∫z in D,z 1*|w z|)≤M∧
      IntegrableOn (fun z=>Q z^(3/2:ℝ)) D∧
      (∫z in D,Q z^(3/2:ℝ))≤Np:=by
  obtain ⟨R,hR,hRpi,M,hM,Np,hNp,H⟩:=
    fixedSpin_unitWindow_axis_stage0_moments_with_axialLog (A:=A) hΛ hJ hδ hδπ
  refine ⟨R,hR,hRpi,M,hM,Np,hNp,?_⟩
  intro S T hS hT hAl hAr north c hc
  obtain ⟨hWI,hWmass,hQI,hQmass,_,_⟩:=H S T hS hT hAl hAr north c hc
  exact ⟨hWI,hWmass,hQI,hQmass⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
