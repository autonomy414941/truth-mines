/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDistancePotential
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Actual matched axial logarithm in compact interior windows

The distance-weighted field estimates bound the true first derivatives
and the signed Poisson source on each compact angular band. A single
actual matched regular-field disk anchors the same additive gauge on
the whole translated rectangle. This gives local C¹ Hölder estimates
without postulating convergence or any regularity across either rod.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem derivative_norm_sq (u:E₂→ℝ)(z:E₂):
    ‖fderiv ℝ u z‖^2=gradSq u z:=gradientMagnitude_sq_eq_gradSq u z

private theorem partial_abs_le_norm (u:E₂→ℝ)(z:E₂)(i:Fin 2):
    |partialDeriv i u z|≤‖fderiv ℝ u z‖:=by
  unfold partialDeriv
  simpa [Real.norm_eq_abs,norm_stdBasis] using (fderiv ℝ u z).le_opNorm (stdBasis i)

private theorem matched_p_fourth_norm {r D:ℝ}(hr:0<r)(_hD:0≤D)(c:E₂)(u:E₂→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball c (4*r)))
    (hΔ:∀z∈ball c (3*r),|Δ u z|≤D):
    MemLp (Δ u) 4 (volume.restrict (ball c (3*r)))∧
      lpNorm (Δ u) 4 (volume.restrict (ball c (3*r)))≤
        (D^4*(Real.pi*(3*r)^2))^(1/4:ℝ):=by
  obtain ⟨v,hv,_,he⟩:=exists_smooth_disk_extension (by positivity : 0<3*r)
    (by linarith : 3*r<4*r) hu
  let μ:Measure E₂:=volume.restrict (ball c (3*r))
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm:MemLp (Δ v) 4 μ:=MemLp.of_bound (laplacian_continuous hv).aestronglyMeasurable D (by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) measurableSet_ball] with x hx
    rw [he hx,Real.norm_eq_abs]
    exact hΔ x hx)
  have hAe:Δ v=ᵐ[μ] Δ u:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) measurableSet_ball] with x hx
    exact he hx
  have hm':MemLp (Δ u) 4 μ:=hm.ae_eq hAe
  refine ⟨hm',?_⟩
  rw [←diskFourthNorm_eq_lpNorm hm'.aestronglyMeasurable]
  unfold diskFourthNorm
  apply Real.rpow_le_rpow (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _)
    ?_ (by norm_num)
  have hi:IntegrableOn (fun z=>|Δ v z|^(4:ℝ)) (ball c (3*r)):=
    continuous_integrableOn_ball ((laplacian_continuous hv).abs.rpow_const (by norm_num)) _ _
  have hc:IntegrableOn (fun _:E₂=>D^4) (ball c (3*r)):=integrableOn_const measure_ball_lt_top.ne
  calc
    _=∫ z in ball c (3*r),|Δ v z|^(4:ℝ):=
      setIntegral_congr_fun measurableSet_ball (fun z hz=>by rw [he hz])
    _≤∫ _z in ball c (3*r),D^4:=setIntegral_mono_on hi hc measurableSet_ball (fun z hz=>by
      change |Δ v z|^(4:ℝ)≤D^4
      calc
        _≤D^(4:ℝ):=Real.rpow_le_rpow (abs_nonneg _) (by rw [he hz];exact hΔ z hz) (by norm_num)
        _=D^4:=by norm_num)
    _=D^4*(Real.pi*(3*r)^2):=by
      rw [integral_const,smul_eq_mul]
      simp only [measureReal_def,Measure.restrict_apply_univ]
      change volume.real (ball c (3*r))*D^4=_
      rw [plane_ball_real_volume c (by positivity)]
      ring

set_option maxHeartbeats 600000 in
/-- The genuine matched axial field, with the reference mean at the
central time, has uniform local C¹ Hölder control at all centers of a
fixed compact interior substrip. -/
theorem nativeCorner_matchedP_interior_C1_Holder_uniform {Λ r0 δ B d Mmax L η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hL:0≤L)(hη:0<η)(_hη':η<Real.pi/4)(left north:Bool):
    ∃tmin≥2,∃r>0,∃M≥0,∃H:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀c∈cornerPackedRect (-L) L η (Real.pi/2-η),
      let p:=fun z:E₂=>cornerNormalizedPull 1 t (logCornerP S T left north r0) z-
        nativeCornerRetainedReference S T left north r0 t/2
      ContDiffOn ℝ ∞ p (ball c (4*r))∧
      (∀z∈closedBall c r,|p z|≤M∧‖fderiv ℝ p z‖≤M)∧
      HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ p) (closedBall c r):=by
  let e:=min (η/2) (Real.pi/24)
  have he:0<e:=lt_min (by positivity) (by positivity)
  have heη:e≤η/2:=min_le_left _ _
  have heπ:e≤Real.pi/24:=min_le_right _ _
  let r:=min (e/8) (1/16)
  have hr':0<r:=lt_min (by positivity) (by norm_num)
  have hre:r≤e/8:=min_le_left _ _
  have hr1:r≤1/16:=min_le_right _ _
  obtain ⟨tA,htA,N,hN,HA⟩:=nativeCorner_interior_matched_disk_inputs hΛ hr hry hrδ hδ hδπ hB hd hMmax
    (η:=Real.pi/12) (R:=r) (by positivity) hr'
    (by linarith) (by linarith) (by linarith)
  obtain ⟨tE,htE,E,hE,HE⟩:=nativeCorner_halfPlane_distance_energy_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨tF,htF,F,hF,_,_,HF⟩:=nativeCorner_halfPlane_window_coefficients
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨tQ,htQ,Q,hQ,HQ⟩:=nativeCorner_halfPlane_distance_potential_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let t0:=max tA (max tE (max tF tQ))
  let tmin:=t0+L+1
  let P:=E/e
  let Df:=F/e
  let D:=2*Df*P+2*P^2+Q/e^2
  have hP:0≤P:=by positivity
  have hDf:0≤Df:=by positivity
  have hD:0≤D:=by positivity
  let C:=N/(Real.pi*r^2)+P*r+P*(2*(L+1+Real.pi/2))+P
  have hC:0≤C:=by positivity
  obtain ⟨H,HH⟩:=bounded_poisson_local_derivative_holder hr' hC
    (Real.rpow_nonneg (show 0≤D^4*(Real.pi*(3*r)^2) by positivity) (1/4:ℝ))
  refine ⟨tmin,by dsimp [tmin,t0];linarith [le_max_left tA (max tE (max tF tQ))],
    r,hr',C,hC,H,?_⟩
  intro S T t ht hS hrx hb hM
  let A:=horizonAffine t 0 false
  let p0:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
  let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
  let m:=nativeCornerRetainedReference S T left north r0 t
  let p:=fun z:E₂=>cornerNormalizedPull 1 t (logCornerP S T left north r0) z-m/2
  let K:=cornerPackedRect (-L-1) (L+1) e (Real.pi/2-e)
  let U:=logCornerDifferenceDomain S left north r0
  have hpEq:p=fun z=>p0 (A z)-m/2:=by
    funext z
    change logCornerP S T left north r0 (cornerShiftEquiv t z)/1-m/2=
      logCornerP S T left north r0 (euclideanPlane (horizonAffine t 0 false z))-m/2
    rw [div_one]
    rfl
  have hKc:Convex ℝ K:=by
    change Convex ℝ (euclideanPlane ⁻¹' (Icc (-L-1) (L+1) ×ˢ Icc e (Real.pi/2-e)))
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage euclideanPlane.toLinearMap
  have geom(z:E₂)(hz:z∈K):
      t0≤(A z) 0∧(A z) 1∈Ioo 0 (Real.pi/2)∧
      e≤cornerAngularDistance ((A z) 1)∧A z∈U:=by
    have h:=horizonAffine_coords t 0 false z
    simp only [Bool.false_eq_true,ite_false,zero_add] at h
    have htime:t0≤(A z) 0:=by change t0≤horizonAffine t 0 false z 0;rw [h.1];dsimp [tmin] at ht;linarith [hz.1.1]
    have hang:(A z) 1∈Ioo 0 (Real.pi/2):=by rw [h.2];exact ⟨he.trans_le hz.2.1,by linarith [hz.2.2]⟩
    have hed:e≤cornerAngularDistance ((A z) 1):=by
      change e≤min (horizonAffine t 0 false z 1) (Real.pi/2-horizonAffine t 0 false z 1)
      rw [h.2];exact le_min hz.2.1 (by linarith [hz.2.2])
    have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
    have hy:r0<Real.pi:=by linarith [Real.pi_pos]
    have ht02:2≤t0:=htA.trans (le_max_left _ _)
    have hdom:A z∈U:=by
      change logCornerMap S.μ left north r0 (euclideanPlane (A z))∈Exterior
      rw [euclideanPlane_apply]
      exact logCornerMap_interior S.μ_pos hr hx hy left north (by linarith) hang
    exact ⟨htime,hang,hed,hdom⟩
  have hs0(z:E₂)(hz:z∈K):ContDiffAt ℝ ∞ p0 (A z):=
    (nativeLogCorner_halfPlane_fields_smooth S T left north hr).1.contDiffAt
      ((logCornerDifferenceDomain_open S left north r0).mem_nhds (geom z hz).2.2.2)
  have hps(z:E₂)(hz:z∈K):ContDiffAt ℝ ∞ p z:=by
    rw [hpEq]
    exact ((hs0 z hz).comp z (horizonAffine_smooth t 0 false).contDiffAt).sub contDiffAt_const
  have jets(z:E₂)(hz:z∈K):‖fderiv ℝ p z‖≤P∧|Δ p z|≤D:=by
    let w:=A z
    have hw:=geom z hz
    have htE':tE≤w 0:=(le_max_left _ _).trans ((le_max_right _ _).trans hw.1)
    have htF':tF≤w 0:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw.1))
    have htQ':tQ≤w 0:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw.1))
    have heE:=HE S T (w 0) htE' hS hrx hb hM (w 1) hw.2.1
    have hept:microscopicEuclidean (w 0,w 1)=w:=by ext i;fin_cases i<;>rfl
    rw [hept] at heE
    change cornerAngularDistance (w 1)*Real.sqrt (hyperbolicEnergy p0 Y w)≤E at heE
    have hwK:w∈cornerPackedRect (w 0-1/2) (w 0+1/2) 0 (Real.pi/2):=
      ⟨⟨by linarith,by linarith⟩,hw.2.1.1.le,hw.2.1.2.le⟩
    have heF:cornerAngularDistance (w 1)*Real.sqrt (gradSq f w)≤F:=
      (HF S T (w 0) htF' hS hrx hb hM).1 w hwK hw.2.1
    have heQ:=HQ S T (w 0) htQ' hS hrx hb hM (w 1) hw.2.1
    rw [←euclideanPlane_apply] at heQ
    have hE':Real.sqrt (hyperbolicEnergy p0 Y w)≤P:=(le_div_iff₀ he).2
      (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hw.2.2.1 (Real.sqrt_nonneg _)).trans heE)
    have hF':Real.sqrt (gradSq f w)≤Df:=(le_div_iff₀ he).2 (by
      calc
        _=e*Real.sqrt (gradSq f w):=mul_comm _ _
        _≤_:= (mul_le_mul_of_nonneg_right hw.2.2.1 (Real.sqrt_nonneg _)).trans heF)
    have hEn:hyperbolicEnergy p0 Y w≤P^2:=by
      rw [←Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hE' 2
    have hpG:‖fderiv ℝ p0 w‖≤P:=by
      have hn:‖fderiv ℝ p0 w‖^2≤P^2:=by
        rw [derivative_norm_sq]
        unfold hyperbolicEnergy at hEn
        linarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>sq_nonneg (hyperbolicZ p0 Y i w))]
      nlinarith [norm_nonneg (fderiv ℝ p0 w)]
    have hfG:‖fderiv ℝ f w‖≤Df:=by
      rw [←derivative_norm_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at hF'
      exact hF'
    have hTw:(∑i:Fin 2,(hyperbolicZ p0 Y i w)^2)≤P^2:=by
      unfold hyperbolicEnergy at hEn
      linarith [gradSq_nonneg p0 w]
    have hΛs:0<S.Λ:=by rw [hS];exact hΛ
    have hQn:0≤logCornerQ S left north r0 (euclideanPlane w):=by unfold logCornerQ;positivity
    have hVn:0≤V w:=div_nonneg hQn (by norm_num)
    have hV:V w≤Q/e^2:=by
      apply (le_div_iff₀ (sq_pos_of_pos he)).2
      have hq:=mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ he.le hw.2.2.1 2) hQn
      calc
        V w*e^2≤logCornerQ S left north r0 (euclideanPlane w)*e^2:=
          mul_le_mul_of_nonneg_right (by dsimp [V];linarith only [hQn]) (sq_nonneg _)
        _=e^2*logCornerQ S left north r0 (euclideanPlane w):=mul_comm _ _
        _≤Q:=hq.trans heQ
    have H:=nativeLogCorner_halfPlane_system S T left north hr hw.2.2.2
    have hΔ:|Δ p0 w|≤D:=by
      have H0:Δ p0 w=halfPlanePSource p0 Y (fun z i=>partialDeriv i f z) V w:=H.1
      rw [H0,halfPlanePSource,halfPlaneDriftDot]
      simp only [Fin.sum_univ_two]
      have hprod(i:Fin 2):|partialDeriv i f w*partialDeriv i p0 w|≤Df*P:=by
        rw [abs_mul]
        exact mul_le_mul ((partial_abs_le_norm f w i).trans hfG)
          ((partial_abs_le_norm p0 w i).trans hpG) (abs_nonneg _) hDf
      have hTw':(hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2≤P^2:=by simpa [Fin.sum_univ_two] using hTw
      calc
        _≤|partialDeriv 0 f w*partialDeriv 0 p0 w|+|partialDeriv 1 f w*partialDeriv 1 p0 w|+
          2*((hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2)+V w:=by
            have J:=abs_add_le (V w) (2*((hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2)+
              (partialDeriv 0 f w*partialDeriv 0 p0 w+partialDeriv 1 f w*partialDeriv 1 p0 w))
            have J2:=abs_add_le (2*((hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2))
              (partialDeriv 0 f w*partialDeriv 0 p0 w+partialDeriv 1 f w*partialDeriv 1 p0 w)
            have J3:=abs_add_le (partialDeriv 0 f w*partialDeriv 0 p0 w) (partialDeriv 1 f w*partialDeriv 1 p0 w)
            rw [abs_of_nonneg hVn] at J
            rw [abs_of_nonneg (by positivity : 0≤2*((hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2))] at J2
            have Eq:-( -(partialDeriv 0 f w*partialDeriv 0 p0 w+partialDeriv 1 f w*partialDeriv 1 p0 w)-
                2*((hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2)-V w)=
                V w+(2*((hyperbolicZ p0 Y 0 w)^2+(hyperbolicZ p0 Y 1 w)^2)+
                (partialDeriv 0 f w*partialDeriv 0 p0 w+partialDeriv 1 f w*partialDeriv 1 p0 w)):=by ring
            rw [←Eq,abs_neg] at J
            linarith only [J,J2,J3]
        _≤D:=by dsimp [D];linarith only [hprod 0,hprod 1,hTw',hV]
    have hd0:‖fderiv ℝ p z‖=‖fderiv ℝ p0 w‖:=by
      rw [hpEq,fderiv_sub_const]
      have hA:∀v:E₂,A v=v+microscopicEuclidean (t,0):=by
        intro v
        have h:=horizonAffine_coords t 0 false v
        simp only [Bool.false_eq_true,ite_false,zero_add] at h
        ext i;fin_cases i
        · rw [PiLp.add_apply]
          change horizonAffine t 0 false v 0=v 0+t
          rw [h.1];ring
        · rw [PiLp.add_apply]
          change horizonAffine t 0 false v 1=v 1+0
          rw [h.2,add_zero]
      simp only [hA,w,fderiv_comp_add_right]
    have hLap:Δ p z=Δ p0 w:=by
      rw [hpEq]
      change Δ ((p0∘A)-(fun _:E₂=>m/2)) z=Δ p0 w
      have hcomp:ContDiffAt ℝ 2 (p0∘A) z:=((hs0 z hz).comp z (horizonAffine_smooth t 0 false).contDiffAt).of_le (by simp)
      rw [hcomp.laplacian_sub (contDiffAt_const (c:=m/2)),InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
      exact horizonAffine_laplacian t 0 false (hs0 z hz)
    exact ⟨hd0.trans_le hpG,by rw [hLap];exact hΔ⟩
  let c0:=microscopicEuclidean (0,Real.pi/3)
  have hc0:c0∈cornerPackedRect (-1/2) (1/2) (Real.pi/12) (Real.pi/2-Real.pi/12):=by
    change (0:ℝ)∈Icc (-1/2) (1/2)∧Real.pi/3∈Icc (Real.pi/12) (Real.pi/2-Real.pi/12)
    constructor
    · norm_num
    · constructor<;>linarith [Real.pi_pos]
  have hA0:=HA S T left north t (by dsimp [tmin,t0] at ht;linarith [le_max_left tA (max tE (max tF tQ))]) hS hrx hb hM c0 hc0
  have hupper:cornerInteriorUpper c0=true:=by
    unfold cornerInteriorUpper
    simp only [decide_eq_true_eq]
    change Real.pi/4<Real.pi/3
    linarith [Real.pi_pos]
  have eqAnchor:∀z:E₂,nativeCornerInteriorP S T left north r0 t c0 z=p (c0+z):=by
    intro z
    unfold nativeCornerInteriorP
    rw [hupper,cornerRetainedOrbitA,cornerInteriorCenterEquiv_apply]
    simp only [ite_true]
    dsimp [p,cornerNormalizedPull]
    rw [cornerShiftEquiv_apply,div_one]
    rfl
  have hc0K:c0∈K:=by
    change (0:ℝ)∈Icc (-L-1) (L+1)∧Real.pi/3∈Icc e (Real.pi/2-e)
    exact ⟨⟨by linarith,by linarith⟩,by linarith [heπ,Real.pi_pos],by linarith [heπ,Real.pi_pos]⟩
  have hAnchorK(z:E₂)(hz:z∈ball 0 r):c0+z∈K:=by
    have hn:‖z‖<r:=by simpa [mem_ball,dist_zero_right] using hz
    have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hn)
    have h1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hn)
    change (c0+z) 0∈Icc (-L-1) (L+1)∧(c0+z) 1∈Icc e (Real.pi/2-e)
    simp only [PiLp.add_apply]
    change 0+z 0∈Icc (-L-1) (L+1)∧Real.pi/3+z 1∈Icc e (Real.pi/2-e)
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith [heπ,Real.pi_pos]⟩
  have hLip(x y:E₂)(hx:x∈K)(hy:y∈K):|p x-p y|≤P*‖x-y‖:=by
    simpa [Real.norm_eq_abs] using hKc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hps z hz).differentiableAt (by simp)) (fun z hz=>(jets z hz).1) hy hx
  have hMass:(∫z in ball 0 r,|p (c0+z)|)≤N:=by
    simpa only [eqAnchor] using hA0.2.2.2.2.1
  have hInt:IntegrableOn (fun z=>|p (c0+z)|) (ball 0 r):=
    (hA0.1.continuousOn.mono (closedBall_subset_ball (by linarith : r<4*r))).abs.integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall |>.congr_fun (fun z _=>by change |nativeCornerInteriorP S T left north r0 t c0 z|=|p (c0+z)|;rw [eqAnchor]) measurableSet_ball
  have hConst:IntegrableOn (fun _:E₂=>|p c0|-P*r) (ball 0 r):=integrableOn_const measure_ball_lt_top.ne
  have hAnchor:|p c0|≤N/(Real.pi*r^2)+P*r:=by
    have hb0:=setIntegral_mono_on hConst hInt measurableSet_ball (fun z hz=>by
      have J:=hLip c0 (c0+z) hc0K (hAnchorK z hz)
      rw [show c0-(c0+z)=-z by abel,norm_neg] at J
      have hn:‖z‖≤r:=(mem_ball_zero_iff.mp hz).le
      have J':|p c0-p (c0+z)|≤P*r:=J.trans (mul_le_mul_of_nonneg_left hn hP)
      linarith [abs_sub_abs_le_abs_sub (p c0) (p (c0+z))])
    rw [integral_const,smul_eq_mul] at hb0
    simp only [measureReal_def,Measure.restrict_apply_univ] at hb0
    change volume.real (ball (0:E₂) r)*(|p c0|-P*r)≤_ at hb0
    rw [plane_ball_real_volume 0 hr'.le] at hb0
    have hpv:0<Real.pi*r^2:=by positivity
    have HH:|p c0|-P*r≤N/(Real.pi*r^2):=(le_div_iff₀ hpv).2 (by
      rw [mul_comm];exact hb0.trans hMass)
    linarith
  have hNorm(z:E₂)(hz:z∈K):‖z‖≤L+1+Real.pi/2:=by
    have E:z=microscopicEuclidean (z 0,z 1):=by ext i;fin_cases i<;>rfl
    conv_lhs=>rw [E]
    have J:=microscopicEuclidean_norm_le (z 0,z 1)
    have h0:|z 0|≤L+1:=abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩
    have h1:|z 1|≤Real.pi/2:=by rw [abs_of_pos (he.trans_le hz.2.1)];linarith [hz.2.2]
    exact J.trans (by linarith)
  have hVal(z:E₂)(hz:z∈K):|p z|≤C:=by
    have h:=hLip z c0 hz hc0K
    have hdist:‖z-c0‖≤2*(L+1+Real.pi/2):=(norm_sub_le _ _).trans (by linarith [hNorm z hz,hNorm c0 hc0K])
    have hdiff:=h.trans (mul_le_mul_of_nonneg_left hdist hP)
    dsimp [C]
    linarith [abs_sub_abs_le_abs_sub (p z) (p c0),hAnchor]
  intro c hc
  have hsub:closedBall c (4*r)⊆K:=by
    intro z hz
    have hdist:‖z-c‖≤4*r:=by simpa [mem_closedBall,dist_eq_norm] using hz
    have h0:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 0).trans hdist)
    have h1:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 1).trans hdist)
    simp only [PiLp.sub_apply] at h0 h1
    exact ⟨⟨by linarith [hc.1.1],by linarith [hc.1.2]⟩,by linarith [hc.2.1],by linarith [hc.2.2]⟩
  have hu:ContDiffOn ℝ ∞ p (ball c (4*r)):=fun z hz=>(hps z (hsub (ball_subset_closedBall hz))).contDiffWithinAt
  have hs:∀z∈closedBall c (3*r),|p z|≤C:=fun z hz=>hVal z (hsub (closedBall_subset_closedBall (by linarith) hz))
  have hΔ:∀z∈ball c (3*r),|Δ p z|≤D:=fun z hz=>(jets z (hsub (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz))).2
  obtain ⟨hm,hn⟩:=matched_p_fourth_norm hr' hD c p hu hΔ
  refine ⟨hu,?_,HH c p hu hs hm hn⟩
  intro z hz
  have hzK:=hsub (closedBall_subset_closedBall (by linarith) hz)
  exact ⟨hVal z hzK,(jets z hzK).1.trans (by dsimp [C];linarith only [show 0≤N/(Real.pi*r^2) by positivity,show 0≤P*r by positivity,show 0≤P*(2*(L+1+Real.pi/2)) by positivity])⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
