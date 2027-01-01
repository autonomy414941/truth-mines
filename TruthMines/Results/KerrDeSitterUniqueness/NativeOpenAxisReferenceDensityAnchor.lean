/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorDensityBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReferenceMeans
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReferenceMeans
import Mathlib.Tactic

/-! # Matching the ordinary-axis reference density to a positive interior anchor

The native physical logarithmic density gradient estimate applies along
the entire convex rectangle joining the reference disk and the interior
anchor. Thus the actual reference mean, without any amplitude bound,
controls the density ratio at that anchor.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine positive interior density is comparable to the
exponential of its original ordinary-axis reference mean. The
constant may depend on the strictly positive anchor height, but
not on the solution or its reference mean. -/
theorem nativeOpenAxis_reference_density_anchor_bounds {Λ J r0 d_in:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hd:0<d_in)(hdle:d_in≤r0/2048):
    ∃L≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → (r0≤S.μ*Real.pi/2) →
      c∈Icc (r0/4) (S.μ*Real.pi-r0/4)→
      ∀s∈Icc (-2*(r0/2048)) (2*(r0/2048)),
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      let w:=microscopicEuclidean (s,d_in)
      let p:=nativeOpenAxisChart S north c w
      |f w-m|≤L ∧ Real.exp (-L)≤S.U p*S.V p/Real.exp m ∧
      S.U p*S.V p/Real.exp m≤Real.exp L:=by
  let ε:=min (d_in/2) (r0/8192)
  let R:=r0/128
  have hε:0<ε:=lt_min (by positivity) (by positivity)
  have hεd:ε≤d_in/2:=min_le_left _ _
  have hεr:ε≤r0/8192:=min_le_right _ _
  have hεπ:ε<Real.pi/2:=by linarith [Real.pi_pos]
  obtain ⟨C,hC,H⟩:=nativeInterior_density_harnack_gradient hΛ hJ hε hεπ
    (show 0<ε/16 by positivity) (show 4*(ε/16)≤ε/2 by linarith)
  let L:=C*(4*R)
  have hR:0<R:=by positivity
  have hL:0≤L:=by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  intro S T north c hS hT _hrx hc s hs
  let D:=nativeOpenAxisReferenceDisk (r0/4)
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  let g:=fun z:E₂=>Real.log (physicalCoord S T 0 z)
  let A:=nativeOpenAxisAffine north c
  let w:=microscopicEuclidean (s,d_in)
  let K:=euclideanPlane ⁻¹' (Icc (-R) R×ˢ Icc ε R)
  have hKc:Convex ℝ K:=((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage euclideanPlane.toLinearMap
  have hKm(z:E₂)(hz:z∈K):z 0∈Icc (-R) R∧z 1∈Icc ε R:=hz
  have hAw(z:E₂)(hz:z∈K):
      A z 0∈Icc ε (S.μ*Real.pi-ε)∧ A z 1∈Icc ε (Real.pi-ε):=by
    have hk:=hKm z hz
    have h:=polarAffine_coords c (if north then 0 else Real.pi) (!north) z
    change (polarAffine c (if north then 0 else Real.pi) (!north) z) 0∈_∧
      (polarAffine c (if north then 0 else Real.pi) (!north) z) 1∈_
    rw [h.1,h.2]
    dsimp [R] at hk
    constructor
    · exact ⟨by linarith [hc.1,hk.1.1],by linarith [hc.2,hk.1.2]⟩
    · cases north <;> simp <;> constructor <;> linarith [hk.2.1,hk.2.2,Real.pi_pos]
  have hAi(z:E₂)(hz:z∈K):A z∈interiorDomain2 S:=by
    have hk:=hAw z hz
    change (A z 0,A z 1)∈Ioo (0:ℝ) (S.μ*Real.pi)×ˢIoo (0:ℝ) Real.pi
    exact ⟨⟨by linarith [hk.1.1],by linarith [hk.1.2]⟩,
      ⟨by linarith [hk.2.1],by linarith [hk.2.2]⟩⟩
  have hf:f=g∘A:=by
    funext z
    change Real.log (S.U (physicalTargetPoint S (A z))*S.V (physicalTargetPoint S (A z)))=
      Real.log ((actualTargetBackground S T).ρ (physicalTargetPoint S (A z)))
    exact congrArg Real.log (congrFun (nativeRegularFields_rho S T) (physicalTargetPoint S (A z))).symm
  have hgD(z:E₂)(hz:z∈K):ContDiffAt ℝ ∞ g (A z):=
    ((physicalCoord_smoothOn S T 0).contDiffAt ((interiorDomain2_open S).mem_nhds (hAi z hz))).log
      (physicalCoord_rho_pos S T (hAi z hz)).ne'
  have hfs(z:E₂)(hz:z∈K):ContDiffAt ℝ ∞ f z:=by
    rw [hf]
    exact (hgD z hz).comp z (polarAffine_smooth c (if north then 0 else Real.pi) (!north)).contDiffAt
  have hfg(z:E₂)(hz:z∈K):‖fderiv ℝ f z‖≤C:=by
    rw [hf]
    change ‖fderiv ℝ (g∘polarAffine c (if north then 0 else Real.pi) (!north)) z‖≤C
    rw [polarAffine_fderiv_norm c (if north then 0 else Real.pi) (!north)
      ((hgD z hz).differentiableAt (by simp))]
    exact ((H S T (A z) hS hT (hAw z hz).1 (hAw z hz).2).2
      (A z) (mem_closedBall_self (by positivity))).2.2
  have hwK:w∈K:=by
    change (s,d_in)∈Icc (-R) R×ˢIcc ε R
    exact ⟨⟨by dsimp [R];linarith [hs.1],by dsimp [R];linarith [hs.2]⟩,
      ⟨by linarith,by dsimp [R];linarith⟩⟩
  have hDK:D⊆K:=by
    intro z hz
    let v:=microscopicEuclidean (0,(r0/4/128)/2)
    have hb:‖z-v‖≤(r0/4/128)/8:=by
      simpa only [mem_closedBall,dist_eq_norm] using
        (show z∈closedBall v ((r0/4/128)/8) from hz)
    have h0:|z 0|≤(r0/4/128)/8:=by
      exact (show |z 0|≤‖z-v‖ by
        simpa [v,microscopicEuclidean,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-v) (0:Fin 2)).trans hb
    have h1:|z 1-(r0/4/128)/2|≤(r0/4/128)/8:=by
      exact (show |z 1-(r0/4/128)/2|≤‖z-v‖ by
        simpa [v,microscopicEuclidean,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-v) (1:Fin 2)).trans hb
    rw [abs_le] at h0 h1
    change (z 0,z 1)∈Icc (-R) R×ˢIcc ε R
    exact ⟨⟨by dsimp [R];linarith [h0.1],by dsimp [R];linarith [h0.2]⟩,
      ⟨by linarith [h1.1],by dsimp [R];linarith [h1.2]⟩⟩
  have hKn(z:E₂)(hz:z∈K):‖z‖≤2*R:=by
    have hk:=hKm z hz
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hprod0 := mul_nonneg (sub_nonneg.mpr hk.1.2) (show 0≤R+z 0 by linarith [hk.1.1])
    have hprod1 := mul_nonneg (sub_nonneg.mpr hk.2.2) (show 0≤R+z 1 by linarith [hk.2.1])
    have hz0:(z 0)^2≤R^2:=by nlinarith
    have hz1:(z 1)^2≤R^2:=by nlinarith
    nlinarith
  have hpoint(z:E₂)(hz:z∈D):|f w-f z|≤L:=by
    have hb:=hKc.norm_image_sub_le_of_norm_fderiv_le
      (fun p hp=>(hfs p hp).differentiableAt (by simp)) hfg (hDK hz) hwK
    have hdist:‖w-z‖≤4*R:=(norm_sub_le _ _).trans (by linarith [hKn w hwK,hKn z (hDK hz)])
    simpa only [Real.norm_eq_abs,L] using hb.trans (mul_le_mul_of_nonneg_left hdist (by linarith:C≥0))
  have hvol:0<(volume:Measure E₂).real D:=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ (show 0<(r0/4/128)/8 by positivity)).ne'
      measure_closedBall_lt_top.ne
  have hvoltop:volume D≠⊤:=measure_closedBall_lt_top.ne
  have hD:IsCompact D:=isCompact_closedBall _ _
  have hfi:IntegrableOn f D:=(show ContinuousOn f D from fun z hz=>
    (hfs z (hDK hz)).continuousAt.continuousWithinAt).integrableOn_compact hD
  let m:=(∫z in D,f z)/volume.real D
  have hm:|f w-m|≤L:=by
    have hdif:IntegrableOn (fun z=>f w-f z) D:=(integrableOn_const hvoltop).sub hfi
    have Hm:=reference_mean_abs_bound hD.measurableSet hvol hvoltop hdif hpoint
    rw [integral_sub (integrableOn_const hvoltop) hfi] at Hm
    have hconst:(∫z in D,f w)=(volume:Measure E₂).real D*f w:=by simp [mul_comm]
    rw [hconst] at Hm
    have hEq:((volume:Measure E₂).real D*f w-(∫z in D,f z))/volume.real D=f w-m:=by
      dsimp [m]
      field_simp [hvol.ne']
    rwa [hEq] at Hm
  have hp:0<S.U (nativeOpenAxisChart S north c w)*S.V (nativeOpenAxisChart S north c w):=
    mul_pos (U_pos S (physicalTargetPoint_mem_exterior S (hAi w hwK)))
      (V_pos S (physicalTargetPoint_mem_exterior S (hAi w hwK)))
  have he:Real.exp (f w-m)=S.U (nativeOpenAxisChart S north c w)*S.V (nativeOpenAxisChart S north c w)/Real.exp m:=by
    rw [Real.exp_sub]
    congr 1
    exact Real.exp_log hp
  exact ⟨hm,by rw [←he];exact Real.exp_le_exp.mpr (abs_le.mp hm).1,
    by rw [←he];exact Real.exp_le_exp.mpr (abs_le.mp hm).2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
