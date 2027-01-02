/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftNewtonSmallness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowStage0Moments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalDensity4
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
import Mathlib.Tactic

/-! # Exact local truncation of the physical density potentials

The closed inward half of the stage-zero window contains the actual
radial projection, including the collapsed axis. Its flat integral is
unchanged by adding the null coordinate hyperplane. All chart changes
are the actual coordinate permutations or reflections preserving
Lebesgue measure.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def closedInwardHalfDisk (R:ℝ):Set E₂:=ball 0 R∩{z|0≤z 1}

theorem closedInwardHalfDisk_measurable (R:ℝ):MeasurableSet (closedInwardHalfDisk R):=
  measurableSet_ball.inter (measurableSet_le measurable_const
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).measurable)

theorem euclidean_coordinate_ae_ne_zero (i:Fin 2):
    ∀ᵐ z: E₂ ∂volume,z i≠0:=by
  have H:(volume:Measure (Fin 2→ℝ)) {x|x i=0}=0:=by
    exact Measure.pi_hyperplane (μ:=fun _ : Fin 2=>(volume:Measure ℝ)) i 0
  have hm:MeasurableSet {z:E₂|z i=0}:=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜:=ℝ) i).measurable measurable_const
  have hp:volume {z:E₂|z i=0}=0:=by
    rw [←(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
    exact H
  rw [ae_iff]
  simpa only [not_ne_iff] using hp

theorem closedInwardHalfDisk_ae_eq (R:ℝ):
    closedInwardHalfDisk R=ᵐ[(volume:Measure E₂)]flatUpperHalfDisk R:=by
  filter_upwards [euclidean_coordinate_ae_ne_zero 1] with z hz
  apply propext
  change (z∈ball 0 R∧0≤z 1)↔(z∈ball 0 R∧0<z 1)
  constructor
  · exact fun h=>⟨h.1,lt_of_le_of_ne h.2 hz.symm⟩
  · exact fun h=>⟨h.1,h.2.le⟩

/-- Moment of a zero-extended local nonnegative potential. -/
theorem flatPotentialMomentThreeHalves_indicator {D:Set E₂}(hD:MeasurableSet D)
    {Q:E₂→ℝ}(hQ:∀x,0≤Q x)
    (hI:IntegrableOn (fun z=>Q z^(3/2:ℝ)) D):
    flatPotentialMomentThreeHalves (D.indicator Q)=
      ENNReal.ofReal (∫ z in D,Q z^(3/2:ℝ)):=by
  have E(x:E₂):(ENNReal.ofReal (D.indicator Q x))^(3/2:ℝ)=
      D.indicator (fun z=>ENNReal.ofReal (Q z^(3/2:ℝ))) x:=by
    by_cases hx:x∈D
    · rw [indicator_of_mem hx,indicator_of_mem hx,ENNReal.ofReal_rpow_of_nonneg (hQ x) (by norm_num)]
    · simp [hx,ENNReal.zero_rpow_of_pos (by norm_num : 0<(3/2:ℝ))]
  unfold flatPotentialMomentThreeHalves
  simp_rw [E]
  rw [lintegral_indicator hD,←ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun z=>Real.rpow_nonneg (hQ z) _)]

/-- Literal pullback of the closed half-window and of its potential,
with no extension of positive-volume support. -/
theorem stage0_reordered_potential_moment {R N:ℝ}
    (Q:E₂→ℝ)(hQm:Measurable Q)(hQ:∀z,0≤Q z)
    (hI:IntegrableOn (fun z=>Q z^(3/2:ℝ)) (flatUpperHalfDisk R))
    (hN:(∫ z in flatUpperHalfDisk R,Q z^(3/2:ℝ))≤N)
    (e:E₂≃ᵐ E₂)(he:MeasurePreserving e volume volume):
    let P:=e ⁻¹' closedInwardHalfDisk R
    let V:=P.indicator (Q∘e)
    Measurable V ∧ (∀z,0≤V z) ∧ flatPotentialMomentThreeHalves V≤ENNReal.ofReal N ∧
      EqOn V (Q∘e) P:=by
  intro P V
  have hP:MeasurableSet P:=e.measurable (closedInwardHalfDisk_measurable R)
  have hV:Measurable V:=(hQm.comp e.measurable).indicator hP
  have hV0(x:E₂):0≤V x:=by
    unfold V
    by_cases hx:x∈P <;> simp [hx,hQ]
  have hI':IntegrableOn (fun z=>Q z^(3/2:ℝ)) (closedInwardHalfDisk R):=by
    rwa [IntegrableOn,Measure.restrict_congr_set (closedInwardHalfDisk_ae_eq R)]
  have hIp:IntegrableOn (fun z=>(Q∘e) z^(3/2:ℝ)) P:=
    (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hI'
  refine ⟨hV,hV0,?_,fun x hx=>indicator_of_mem hx _⟩
  rw [show V=P.indicator (Q∘e) from rfl,
    flatPotentialMomentThreeHalves_indicator (Q:=Q∘e) hP (fun z=>hQ (e z)) hIp]
  apply ENNReal.ofReal_le_ofReal
  change (∫ z in e ⁻¹' closedInwardHalfDisk R,(fun w=>Q w^(3/2:ℝ)) (e z))≤N
  rw [←e.measurableEmbedding.setIntegral_map (fun w=>Q w^(3/2:ℝ)) (closedInwardHalfDisk R),he.map_eq,
    setIntegral_congr_set (closedInwardHalfDisk_ae_eq R)]
  exact hN

/-- Existing actual normal-first coordinate swap is the canonical
permutation isometry. -/
def axisNormalSwapIso:E₂≃ₗᵢ[ℝ] E₂:=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0:Fin 2) 1)

theorem axisNormalSwapIso_apply (z:E₂):axisNormalSwapIso z=axisNormalSwap z:=by
  rw [axisNormalSwap_apply]
  ext i
  fin_cases i <;> rfl

theorem axisNormalSwap_mem_closedHalfDisk {R:ℝ}{z:E₂}
    (hz:z∈ball 0 R)(hn:0≤z 0):
    axisNormalSwapIso z∈closedInwardHalfDisk R:=by
  refine ⟨?_,?_⟩
  · rw [mem_ball_zero_iff,(axisNormalSwapIso.norm_map z)]
    exact mem_ball_zero_iff.mp hz
  · rw [axisNormalSwapIso_apply,axisNormalSwap_apply]
    exact hn

theorem horizontalReflect_mem_closedHalfDisk (right:Bool){R:ℝ}{z:E₂}
    (hz:z∈ball 0 R)(hn:0≤z 1):
    horizonAffine 0 0 right z∈closedInwardHalfDisk R:=by
  have H:=horizonAffine_coords 0 0 right z
  have E:‖horizonAffine 0 0 right z‖=‖z‖:=by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_two,H.1,H.2]
    cases right <;> simp
  refine ⟨mem_ball_zero_iff.mpr (E ▸ mem_ball_zero_iff.mp hz),?_⟩
  change 0≤(horizonAffine 0 0 right z) 1
  simpa only [H.2,zero_add] using hn

theorem stage0_axis_normal_potential_eq (S:Space)(north:Bool)(c:ℝ)(z:E₂):
    nativeOpenAxisNormalPotential S north c z=
      nativeUnitWindowPotential S north c (axisNormalSwapIso z):=by
  rw [axisNormalSwapIso_apply]
  rfl

theorem stage0_corner_potential_eq (S:Space)(right north:Bool)(z:E₂):
    cornerPhysicalDensityPotential S right north (euclideanPlane z)=
      nativeUnitWindowPotential S north (if right then S.μ*Real.pi else 0)
        (horizonAffine 0 0 right z):=by
  have H:=horizonAffine_coords 0 0 right z
  have E:cornerPhysicalOrbit S right north (euclideanPlane z)=
    nativeOpenAxisChart S north (if right then S.μ*Real.pi else 0) (horizonAffine 0 0 right z):=by
    rw [cornerPhysicalOrbit_coords,nativeOpenAxisChart_coords,H.1,H.2]
    apply Prod.ext
    · cases right
      · simp [euclideanPlane_apply]
      · simp [euclideanPlane_apply]
        field_simp [S.μ_pos.ne']
        ring
    · cases north <;> simp [euclideanPlane_apply]
  unfold cornerPhysicalDensityPotential nativeUnitWindowPotential nativeOpenAxisReflectedSigma
  change 2*S.Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north (euclideanPlane z)))=
    2*S.Λ*Real.exp (2*S.a (nativeOpenAxisChart S north (if right then S.μ*Real.pi else 0) (horizonAffine 0 0 right z)))
  rw [E]

theorem doubleRadialFlatProjection6_eq (z:Euclidean 6):
    doubleRadialFlatProjection 1 1 z=microscopicEuclidean (radialPoint6 z):=by
  have hA:(euclideanTwoBlockSplit 3 3 z).1=radialProj6Left z:=by
    ext i
    rw [euclideanTwoBlockSplit_fst_apply,radialProj6Left_apply]
  have hB:(euclideanTwoBlockSplit 3 3 z).2=radialProj6Right z:=by
    ext i
    rw [euclideanTwoBlockSplit_snd_apply,radialProj6Right_apply]
  unfold doubleRadialFlatProjection radialPoint6
  rw [hA,hB]
  rfl

theorem radialSignedFlatProjection4_eq (z:E₄):
    radialSignedFlatProjection 1 z=microscopicEuclidean (radialPoint4 z):=by
  have hA:(euclideanTwoBlockSplit 3 1 z).1=radialProj4 z:=by
    ext i
    rw [euclideanTwoBlockSplit_fst_apply,radialProj4_apply]
    rfl
  have hB:euclideanOneSignedIso ((euclideanTwoBlockSplit 3 1 z).2)=z 3:=rfl
  unfold radialSignedFlatProjection euclideanRadialSignedSplit radialPoint4
  change microscopicEuclidean (‖(euclideanTwoBlockSplit 3 1 z).1‖,
    euclideanOneSignedIso (euclideanTwoBlockSplit 3 1 z).2)=_
  rw [hA,hB]

theorem doubleRadialFlatProjection6_norm (z:Euclidean 6):
    ‖doubleRadialFlatProjection 1 1 z‖=‖z‖:=by
  have HD:=euclideanTwoBlockSplit_distance 3 3 z 0
  rw [sub_zero] at HD
  rw [←HD]
  unfold doubleRadialFlatProjection orbitProductDistance
  have H:euclideanTwoBlockSplit 3 3 0=(0,0):=by
    unfold euclideanTwoBlockSplit
    rw [map_zero]
    rfl
  rw [H]
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [microscopicEuclidean]

theorem radialSignedFlatProjection4_norm (z:E₄):
    ‖radialSignedFlatProjection 1 z‖=‖z‖:=by
  have HD:=euclideanRadialSignedSplit_distance 3 z 0
  rw [sub_zero] at HD
  rw [←HD]
  unfold radialSignedFlatProjection orbitProductDistance
  have H:euclideanRadialSignedSplit 3 0=(0,0):=by
    unfold euclideanRadialSignedSplit euclideanTwoBlockSplit
    rw [map_zero]
    rfl
  rw [H,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [microscopicEuclidean,Real.norm_eq_abs,sq_abs]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
