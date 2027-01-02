/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDensityC1
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Actual interior matched density C¹ and Hölder first jets

The actual value bound and fourth potential moment are placed on a
common smaller disk. The native density equation then bounds the
ordinary fourth Laplacian moment for the local Poisson estimate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Uniform genuine positive value, first derivative, and Hölder
first derivative bounds on a common smaller centered interior disk.
The constants precede all fields in the fixed admissible class. -/
theorem nativeCornerInterior_density_C1_Holder_uniform {Λ r0 δ B d Mmax η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hη:0<η)(hη':η<Real.pi/4):
    ∃tmin≥2,∃r>0,∃m>0,∃C≥0,∃H:ℝ≥0,
      4*r≤η/2∧4*r≤1/2∧4*r≤Real.pi/24∧
      ∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
        tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
        nativePolarNormalization S T r0 δ B d≤Mmax→
        ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
        let u:=nativeCornerInteriorDensity S T left north r0 t c
        (∀z∈closedBall (0:E₂) r,m≤u z∧u z≤C∧‖fderiv ℝ u z‖≤C)∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ u) (closedBall (0:E₂) r):=by
  obtain ⟨tC,htC,RC,hRC,m,hm,C,hC,hCη,hC1,hCπ,HC⟩:=
    nativeCornerInterior_density_C1_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
  obtain ⟨tQ,htQ,RQ,hRQ,N,hN,hQη,hQ1,hQπ,HQ⟩:=
    nativeCorner_interior_conformal_exponential_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
      (k:=8) (by norm_num)
  let r:=min (RC/12) (RQ/12)
  have hR:0<r:=lt_min (by positivity) (by positivity)
  have hrC:r≤RC/12:=min_le_left _ _
  have hrQ:r≤RQ/12:=min_le_right _ _
  have hRη:4*r≤η/2:=by linarith
  have hR1:4*r≤1/2:=by linarith
  have hRπ:4*r≤Real.pi/24:=by linarith
  obtain ⟨tu,htu,Nu,hNu,Hu⟩:=nativeCornerInterior_density_disk_moments
    hr hry hη hR hRη hR1 hRπ (k:=1) (by norm_num)
  let M:=(C^(4:ℝ)*N)^(1/4:ℝ)
  have hM0:0≤M:=Real.rpow_nonneg (by positivity) _
  obtain ⟨H,HH⟩:=bounded_poisson_local_derivative_holder (R:=r) hR hC hM0
  refine ⟨max tu (max tC tQ),htu.trans (le_max_left _ _),r,hR,m,hm,C,hC,H,hRη,hR1,hRπ,?_⟩
  intro S T left north t ht hΛ' hrx hb hM c hc
  let u:=nativeCornerInteriorDensity S T left north r0 t c
  let Q:=nativeCornerInteriorPotential S left north r0 t c
  have hlateC:tC≤t:=(le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hlateQ:tQ≤t:=(le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hval:=HC S T left north t hlateC hΛ' hrx hb hM c hc
  have hQmom:IntegrableOn (fun z=>Q z^(4:ℝ)) (ball (0:E₂) RQ)∧
      (∫z in ball (0:E₂) RQ,Q z^(4:ℝ))≤N:=by
    have h:=(HQ S T left north t hlateQ hΛ' hrx hb hM c hc).2.2.2
    change IntegrableOn (fun z=>Q z^(8/2:ℝ)) (ball (0:E₂) RQ)∧
      (∫z in ball (0:E₂) RQ,Q z^(8/2:ℝ))≤N at h
    simpa only [show (8/2:ℝ)=4 by norm_num] using h
  obtain ⟨hu,hQs,hP,_,_⟩:=Hu S T left north t ((le_max_left _ _).trans ht) hrx c hc
  have hUs:ContDiff ℝ ∞ u:=by
    unfold u nativeCornerInteriorDensity
    apply (logCornerMatchedR_smooth S T left north r0 _).comp
    have E:(cornerInteriorCenterEquiv t c:E₂→OrbitPlane)=fun z=>euclideanPlane (horizonAffine t 0 false c+z):=
      funext (cornerInteriorCenterEquiv_plane t c)
    rw [E]
    fun_prop
  have hLapC:Continuous (Δ u):=laplacian_continuous hUs
  have hBc:closedBall (0:E₂) (3*r)⊆closedBall 0 (RC/4):=closedBall_subset_closedBall (by linarith)
  have hBq:ball (0:E₂) (3*r)⊆ball 0 RQ:=ball_subset_ball (by linarith)
  have hB4:ball (0:E₂) (3*r)⊆ball 0 (4*r):=ball_subset_ball (by linarith)
  have hvs:∀z∈closedBall (0:E₂) (3*r),|u z|≤C:=by
    intro z hz
    have J:=hval z (hBc hz)
    exact (abs_of_pos (hm.trans_le J.1)).trans_le J.2.1
  have hQi:IntegrableOn (fun z=>Q z^(4:ℝ)) (ball (0:E₂) (3*r)):=hQmom.1.mono_set hBq
  have hQp:∫z in ball (0:E₂) (3*r),Q z^(4:ℝ)≤N:=(setIntegral_mono_set hQmom.1
    (Eventually.of_forall fun z=>by change 0≤Q z^(4:ℝ);rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast];exact Even.pow_nonneg (by decide : Even (4:ℕ)) _) (Eventually.of_forall hBq)).trans hQmom.2
  have hI:IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) (ball (0:E₂) (3*r)):=
    continuous_integrableOn_ball (hLapC.abs.rpow_const (fun _=>Or.inr (by norm_num))) _ _
  have hPmom:(∫z in ball (0:E₂) (3*r),|Δ u z|^(4:ℝ))≤C^(4:ℝ)*N:=by
    calc
      _≤∫z in ball (0:E₂) (3*r),C^(4:ℝ)*Q z^(4:ℝ):=by
        apply setIntegral_mono_on hI (hQi.const_mul _) measurableSet_ball
        intro z hz
        obtain ⟨_,hq,hE⟩:=hP z (hB4 hz)
        change 0≤Q z at hq
        change Δ u z= -Q z*u z at hE
        change |Δ u z|^(4:ℝ)≤C^(4:ℝ)*Q z^(4:ℝ)
        rw [hE,abs_mul,abs_neg,abs_of_nonneg hq,Real.mul_rpow hq (abs_nonneg _),mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hvs z (ball_subset_closedBall hz)) (by norm_num))
          (Real.rpow_nonneg hq _)
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hQp (Real.rpow_nonneg hC _)
  have hmeas:AEStronglyMeasurable (Δ u) (volume.restrict (ball (0:E₂) (3*r))):=hLapC.aestronglyMeasurable
  have hMem:MemLp (Δ u) 4 (volume.restrict (ball (0:E₂) (3*r))):=by
    apply (integrable_norm_rpow_iff hmeas (by norm_num) (by norm_num)).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,IntegrableOn] using hI
  have hnorm:lpNorm (Δ u) 4 (volume.restrict (ball (0:E₂) (3*r)))≤M:=by
    rw [←diskFourthNorm_eq_lpNorm hmeas]
    exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) hPmom (by norm_num)
  exact ⟨fun z hz=>hval z (closedBall_subset_closedBall (by linarith) hz),HH 0 u hu hvs hMem hnorm⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
