/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCurrentBounds
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfAnnulusFlux
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Conditional matched edge exponential bound from actual annular moments

The genuine conserved current is controlled by the density ceiling,
its first-gradient moment, and the unweighted regular gradient and
twist energies on the upper annulus. Cauchy--Schwarz and the selected
semicircle flux give (4.12)--(4.13) in the actual matched coordinates.
The annular density/energy hypotheses are retained explicitly.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerUpperAnnulus (R:ℝ):Set E₂:=
  (ball 0 (2*R) \ closedBall 0 R)∩{z|0<z 1}

theorem cornerUpperAnnulus_measurable (R:ℝ):MeasurableSet (cornerUpperAnnulus R):=
  (measurableSet_ball.diff measurableSet_closedBall).inter
    (measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable)

theorem cornerUpperAnnulus_subset_ball (R:ℝ):cornerUpperAnnulus R⊆ball 0 (2*R):=
  fun _ h=>h.1.1

private theorem annulus_nonneg_L1_of_square (R:ℝ){f:E₂→ℝ}
    (hn:∀z,0≤f z)(hi2:IntegrableOn (fun z=>f z^2) (cornerUpperAnnulus R) volume):
    IntegrableOn f (cornerUpperAnnulus R) volume ∧
      (∫z in cornerUpperAnnulus R,f z)≤
        Real.sqrt (∫z in cornerUpperAnnulus R,f z^2)*Real.sqrt (volume.real (cornerUpperAnnulus R)):=by
  let A:=cornerUpperAnnulus R
  let μ:Measure E₂:=volume.restrict A
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
    ((measure_mono (cornerUpperAnnulus_subset_ball R)).trans_lt measure_ball_lt_top).ne
  have hm:AEStronglyMeasurable f μ:=by
    have he:f=Real.sqrt∘(fun z=>f z^2):=funext fun z=>(Real.sqrt_sq (hn z)).symm
    rw [he]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hi2.aestronglyMeasurable
  have h2:MemLp f 2 μ:=(memLp_two_iff_integrable_sq hm).2 hi2
  have h1:MemLp (fun _:E₂=>(1:ℝ)) 2 μ:=memLp_const _
  have H:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using h2)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),abs_one,mul_one,Real.rpow_two,
    ←Real.sqrt_eq_rpow,one_pow,integral_const,smul_eq_mul,μ,measureReal_def,Measure.restrict_apply_univ] at H
  exact ⟨h2.integrable (by norm_num),by simpa only [mul_one,measureReal_def] using H⟩

private theorem cornerCurrentChart_interior (S:Space)(left north upper:Bool)
    {r0 R t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (ht:2*R≤t)(hRθ:2*R<Real.pi/2){z:E₂}
    (hz:z∈ball 0 (2*R)∩{z|0<z 1}):
    logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)∈Exterior:=by
  have hnorm:‖z‖<2*R:=by simpa only [mem_ball,dist_zero_right] using hz.1
  have h0:|z 0|<2*R:= (show |z 0|≤‖z‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0).trans_lt hnorm
  have h1:|z 1|<2*R:= (show |z 1|≤‖z‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 1).trans_lt hnorm
  have hy:0<z 1:=hz.2
  apply logCornerMap_interior S.μ_pos hr hrx hry left north
  · change 0≤t+z 0
    linarith [(abs_lt.mp h0).1]
  · change cornerNormalOffset upper+cornerNormalSign upper*z 1∈Ioo 0 (Real.pi/2)
    cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
      constructor <;> linarith [(abs_lt.mp h1).2,Real.pi_pos]

/-- The smoothness input below follows from the actual nonvanishing
regular denominators on the reflected disk. -/
theorem logCornerHalfDiskCurrent_contDiffOn_regular (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 m t R:ℝ)
    (hreg:∀z∈ball (0:E₂) (3*R),
      let p:=logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)
      S.v₀ p≠0 ∧ 1+relativeAxisSign north*Real.cos p.2≠0 ∧
        (if upper then S.V p else S.U p)≠0):
    ContDiffOn ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) (ball 0 (3*R)):=by
  intro z hz
  exact (logCornerHalfDiskCurrent_smoothAt_regular S T left north upper r0 m t
    (hreg z hz).1 (hreg z hz).2.1 (hreg z hz).2.2).contDiffWithinAt

/-- All norms and weights refer to the same actual matched current and
upper annulus; the real moment inputs are not asserted uniform here. -/
theorem logCornerHalfDiskCurrent_annular_L1_bound (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 R:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hR:0<R)(hRθ:2*R<Real.pi/2)(m t:ℝ)(ht:2*R≤t)
    {B D M1 M2:ℝ}(hB:0≤B)(hD:0≤D)(_hM1:0≤M1)(_hM2:0≤M2)
    (hSmooth:ContDiffOn ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t)
      (ball 0 (3*R)))
    (hb:∀z∈cornerUpperAnnulus R,|logCornerB S T left north r0 (logCornerCurrentChart upper t z)|≤B)
    (hρ:∀z∈cornerUpperAnnulus R,logCornerMatchedR S T left north r0 m (logCornerCurrentChart upper t z)≤D)
    (h1:let g:=fun z:E₂=>currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m)) (logCornerCurrentChart upper t z)
      IntegrableOn g (cornerUpperAnnulus R) volume ∧ (∫z in cornerUpperAnnulus R,g z)≤M1)
    (h2:let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
      let g:=fun z=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
      IntegrableOn g (cornerUpperAnnulus R) volume ∧ (∫z in cornerUpperAnnulus R,g z)≤M2)
    (hT:let g:=fun z=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
      IntegrableOn g (cornerUpperAnnulus R) volume ∧ (∫z in cornerUpperAnnulus R,g z)≤M2):
    let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
    let A:=cornerUpperAnnulus R
    let C:=M1+2*D*(1+B)*(Real.sqrt M2*Real.sqrt (volume.real A))
    IntegrableOn (fun z=>‖G z‖) A volume ∧ (∫z in A,‖G z‖)≤C:=by
  let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
  let A:=cornerUpperAnnulus R
  let p:=logCornerCurrentChart upper t
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let u:=fun z=>currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m)) (p z)
  let v:=fun z=>currentNorm (fun i=>orbD i f) (p z)
  let e:=fun z=>Real.sqrt (logCornerTwistSource S T left north r0 (p z))
  have hu:∀z,0≤u z:=fun _=>norm_nonneg _
  have hv:∀z,0≤v z:=fun _=>norm_nonneg _
  have he:∀z,0≤e z:=fun _=>Real.sqrt_nonneg _
  have hT2:∀z,e z^2=logCornerTwistSource S T left north r0 (p z):=
    fun z=>Real.sq_sqrt (logCornerTwistSource_nonneg S T left north r0 (p z))
  change IntegrableOn u A volume ∧ _≤M1 at h1
  change IntegrableOn (fun z=>v z^2) A volume ∧ _≤M2 at h2
  have h3:IntegrableOn (fun z=>e z^2) A volume ∧ (∫z in A,e z^2)≤M2:=by
    simp_rw [hT2]
    exact hT
  obtain ⟨vi,vn⟩:=annulus_nonneg_L1_of_square R hv h2.1
  obtain ⟨ei,en⟩:=annulus_nonneg_L1_of_square R he h3.1
  let L:=Real.sqrt M2*Real.sqrt (volume.real A)
  have vB:(∫z in A,v z)≤L:=vn.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2.2) (Real.sqrt_nonneg _))
  have eB:(∫z in A,e z)≤L:=en.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h3.2) (Real.sqrt_nonneg _))
  have hGc:ContinuousOn G (closedBall 0 (2*R)):=
    hSmooth.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hGi:IntegrableOn (fun z=>‖G z‖) A volume:=
    (hGc.norm.integrableOn_compact (isCompact_closedBall 0 _)).mono_set
      ((cornerUpperAnnulus_subset_ball R).trans ball_subset_closedBall)
  let H:=fun z=>u z+2*D*(v z+B*e z)
  have hvi:IntegrableOn (fun z=>v z+B*e z) A volume:=vi.add (ei.const_mul B)
  have Hi:IntegrableOn H A volume:=h1.1.add (hvi.const_mul (2*D))
  have hpt:∀z∈A,‖G z‖≤H z:=by
    intro z hz
    have hi:logCornerMap S.μ left north r0 (p z)∈Exterior:=
      cornerCurrentChart_interior S left north upper hr hrx hry ht hRθ ⟨hz.1.1,hz.2⟩
    have hbound:=logCornerHalfDiskCurrent_norm_le S T left north upper hr m t hi (hb z hz)
    change ‖G z‖≤u z+2*logCornerMatchedR S T left north r0 m (p z)*(v z+B*e z) at hbound
    change ‖G z‖≤u z+2*D*(v z+B*e z)
    exact hbound.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hρ z hz) (show (0:ℝ)≤2 by norm_num))
      (add_nonneg (hv z) (mul_nonneg hB (he z)))))
  refine ⟨hGi,(setIntegral_mono_on hGi Hi (cornerUpperAnnulus_measurable R) hpt).trans ?_⟩
  change (∫z in A,H z)≤_
  unfold H
  rw [integral_add h1.1 (hvi.const_mul (2*D)),integral_const_mul,integral_add vi (ei.const_mul B),
    integral_const_mul]
  have hB' := add_le_add vB (mul_le_mul_of_nonneg_left eB hB)
  have hB'' := mul_le_mul_of_nonneg_left hB' (show 0≤2*D by positivity)
  have hM' := add_le_add h1.2 hB''
  change _≤M1+2*D*(1+B)*L
  exact hM'.trans_eq (by ring)

/-- Exact positive trace identity in the translated diameter, with the
actual retained axis or horizon potential. -/
theorem logCornerHalfDiskCurrent_edge_exp_eq (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (B m t x:ℝ)(ht:0≤t+x):
    logCornerHalfDiskCurrent S T left north upper r0 m t (microscopicEuclidean (x,0)) 1=
      Real.exp (cornerRetainedOrbitW S T left north upper r0 B
        (t+x,cornerNormalOffset upper)-m):=by
  let z:=microscopicEuclidean (x,0)
  let p:OrbitPlane:=(t+x,cornerNormalOffset upper)
  let K:=logCornerMatchedCurrent S T left north upper r0 m
  have he:logCornerCurrentChart upper t z=p:=by
    simp [logCornerCurrentChart,z,p,microscopicEuclidean]
  rw [(logCornerHalfDiskCurrent_components S T left north upper r0 m t z).2,he]
  rw [(logCornerMatchedCurrent_edge S T left north upper hr hrx hry m ht 1).2]
  have E:logCornerMatchedR S T left north r0 m=
      fun w=>(Real.exp m)⁻¹*logCornerR S T left north r0 w:=by
    funext w
    unfold logCornerMatchedR
    ring
  rw [E,orbD_scale_local 1 _ ((logCornerR_smooth S T left north r0).differentiable (by simp) p)]
  cases upper
  · have h:=logCorner_axis_trace S T left north hr hrx (axisSquareEta B) ht
    simp only [cornerNormalSign,cornerNormalOffset,Bool.false_eq_true,ite_false,cornerRetainedOrbitW,one_mul,p]
    rw [h.2.2.2,Real.exp_sub,Real.exp_log h.2.2.1,div_eq_mul_inv,mul_comm]
  · have h:=logCorner_horizon_trace S T left north hr hry ht
    simp only [cornerNormalSign,cornerNormalOffset,ite_true,cornerRetainedOrbitW,p]
    rw [h.2.2.2,Real.exp_sub,Real.exp_log (neg_pos.mpr h.2.2.1),div_eq_mul_inv]
    ring

/-- The genuine (4.13) bound. The upper annular moments and actual
regular reflected-domain smoothness are explicit inputs. -/
theorem logCorner_conditional_annular_trace (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 R:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hR:0<R)(hRθ:2*R<Real.pi/2)(m t:ℝ)(ht:2*R≤t)
    {B D M1 M2:ℝ}(hB:0≤B)(hD:0≤D)(hM1:0≤M1)(hM2:0≤M2)
    (hSmooth:ContDiffOn ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t)
      (ball 0 (3*R)))
    (hb:∀z∈cornerUpperAnnulus R,|logCornerB S T left north r0 (logCornerCurrentChart upper t z)|≤B)
    (hρ:∀z∈cornerUpperAnnulus R,logCornerMatchedR S T left north r0 m (logCornerCurrentChart upper t z)≤D)
    (h1:let g:=fun z:E₂=>currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m)) (logCornerCurrentChart upper t z)
      IntegrableOn g (cornerUpperAnnulus R) volume ∧ (∫z in cornerUpperAnnulus R,g z)≤M1)
    (h2:let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
      let g:=fun z=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
      IntegrableOn g (cornerUpperAnnulus R) volume ∧ (∫z in cornerUpperAnnulus R,g z)≤M2)
    (hT:let g:=fun z=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
      IntegrableOn g (cornerUpperAnnulus R) volume ∧ (∫z in cornerUpperAnnulus R,g z)≤M2):
    let W:=fun x=>Real.exp (cornerRetainedOrbitW S T left north upper r0 B
        (t+x,cornerNormalOffset upper)-m)
    let C:=(M1+2*D*(1+B)*(Real.sqrt M2*Real.sqrt (volume.real (cornerUpperAnnulus R))))/R+1
    (IntegrableOn W (Icc (-R) R) volume ∧ (∫x in Icc (-R) R,W x)≤C) ∧
    (IntegrableOn W (Ioo (-R) R) volume ∧ (∫x in Ioo (-R) R,W x)≤C):=by
  let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
  let W:=fun x=>Real.exp (cornerRetainedOrbitW S T left north upper r0 B
        (t+x,cornerNormalOffset upper)-m)
  let C:=M1+2*D*(1+B)*(Real.sqrt M2*Real.sqrt (volume.real (cornerUpperAnnulus R)))
  have hC:0≤C:=by unfold C; positivity
  have hmass: (∫z in cornerUpperAnnulus R,‖G z‖)≤C:=
    (logCornerHalfDiskCurrent_annular_L1_bound S T left north upper hr hrx hry hR hRθ m t ht
      hB hD hM1 hM2 hSmooth hb hρ h1 h2 hT).2
  have hdiv:∀z∈ball (0:E₂) (2*R)∩{z|0<z 1},
      TruthMines.Core.Topology.BrouwerDegree.divergence G z=0:=
    fun z hz=>logCornerHalfDiskCurrent_divergence S T left north upper r0 m t
      (cornerCurrentChart_interior S left north upper hr hrx hry ht hRθ hz)
  have hsign:∀x∈Icc (-2*R) (2*R),0≤G (microscopicEuclidean (x,0)) 1:=by
    intro x hx
    change 0≤logCornerHalfDiskCurrent S T left north upper r0 m t (microscopicEuclidean (x,0)) 1
    rw [logCornerHalfDiskCurrent_edge_exp_eq S T left north upper hr hrx hry B m t x (by linarith [hx.1])]
    positivity
  obtain ⟨hi,hm⟩:=LocalDisk.halfDisk_normal_flux_le_annular_mass hR hC G hSmooth hdiv hsign hmass
  have he:∀x∈Icc (-R) R,G (microscopicEuclidean (x,0)) 1=W x:=by
    intro x hx
    exact logCornerHalfDiskCurrent_edge_exp_eq S T left north upper hr hrx hry B m t x (by linarith [hx.1])
  have hWi:IntegrableOn W (Icc (-R) R) volume:=hi.congr_fun he measurableSet_Icc
  have hWm:(∫x in Icc (-R) R,W x)≤C/R+1:=
    (setIntegral_congr_fun measurableSet_Icc fun x hx=>(he x hx).symm).trans_le hm
  exact ⟨⟨hWi,hWm⟩,hWi.mono_set Ioo_subset_Icc_self,
    (setIntegral_mono_set hWi (Eventually.of_forall fun x=>Real.exp_nonneg _) Ioo_subset_Icc_self.eventuallySubset).trans hWm⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
