/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanTwoBlockSplit
import Mathlib.Tactic

/-! # Actual lifted Green and gradient kernels bounded by flat convolution

All three genuine two-block lift types use the Euclidean Haar split
and the proved coarea cap inequality. The source is the literal
composition with the signed/radial meridional projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def doubleRadialFlatProjection (i j:ℕ)(x:Euclidean ((i+2)+(j+2))):Euclidean 2:=
  microscopicEuclidean (‖(euclideanTwoBlockSplit (i+2) (j+2) x).1‖,
    ‖(euclideanTwoBlockSplit (i+2) (j+2) x).2‖)

def signedRadialFlatProjection (j:ℕ)(x:Euclidean (1+(j+2))):Euclidean 2:=
  microscopicEuclidean ((euclideanSignedRadialSplit (j+2) x).1,
    ‖(euclideanSignedRadialSplit (j+2) x).2‖)

def radialSignedFlatProjection (i:ℕ)(x:Euclidean ((i+2)+1)):Euclidean 2:=
  microscopicEuclidean (‖(euclideanRadialSignedSplit (i+2) x).1‖,
    (euclideanRadialSignedSplit (i+2) x).2)

theorem doubleRadialFlatProjection_measurable (i j:ℕ):
    Measurable (doubleRadialFlatProjection i j):=
  microscopicMeasureEquiv.measurable.comp
    ((continuous_norm.measurable.comp (measurable_fst.comp
      (euclideanTwoBlockSplit_measurePreserving (i+2) (j+2)).measurable)).prodMk
      (continuous_norm.measurable.comp (measurable_snd.comp
      (euclideanTwoBlockSplit_measurePreserving (i+2) (j+2)).measurable)))

theorem signedRadialFlatProjection_measurable (j:ℕ):
    Measurable (signedRadialFlatProjection j):=
  microscopicMeasureEquiv.measurable.comp
    ((measurable_fst.comp (euclideanSignedRadialSplit_measurePreserving (j+2)).measurable).prodMk
      (continuous_norm.measurable.comp (measurable_snd.comp
      (euclideanSignedRadialSplit_measurePreserving (j+2)).measurable)))

theorem radialSignedFlatProjection_measurable (i:ℕ):
    Measurable (radialSignedFlatProjection i):=
  microscopicMeasureEquiv.measurable.comp
    ((continuous_norm.measurable.comp (measurable_fst.comp
      (euclideanRadialSignedSplit_measurePreserving (i+2)).measurable)).prodMk
      (measurable_snd.comp (euclideanRadialSignedSplit_measurePreserving (i+2)).measurable))

/-- The two actual pointwise convolution bounds for a lifted Euclidean
source. The kernel order p is the dimension minus two. -/
def HasFlatLiftKernelBounds {n:ℕ}(projection:Euclidean n→Euclidean 2)(p:ℕ)(C:ℝ):Prop:=
  ∀ (c:Euclidean n) (r:ℝ) (f:Euclidean 2→ℝ≥0∞), Measurable f →
    ((∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^p)⁻¹)*f (projection y))≤
      ENNReal.ofReal C * positiveEuclideanConvolution f
        (fun y=>ENNReal.ofReal (flatLogKernel r y)) (projection c)) ∧
    ((∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^(p+1))⁻¹)*f (projection y))≤
      ENNReal.ofReal C * positiveEuclideanConvolution f
        (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c))

private theorem restricted_majorant_to_full (I J:Set ℝ)(m k:ℕ)(C R a b:ℝ)
    (f:Euclidean 2→ℝ≥0∞):
    (∫⁻ r in I,∫⁻ t in J,orbitPotentialMajorant m k C R
      (meridionalDistance a b r t)*f (microscopicEuclidean (r,t)))≤
    ∫⁻ r:ℝ,∫⁻ t:ℝ,orbitPotentialMajorant m k C R
      (meridionalDistance a b r t)*f (microscopicEuclidean (r,t)):=by
  apply (setLIntegral_le_lintegral _ _).trans
  apply lintegral_mono
  intro r
  exact setLIntegral_le_lintegral _ _

private theorem actual_flat_lift_bounds {n:ℕ}{A B:Type*}
    [NormedAddCommGroup A][NormedAddCommGroup B][MeasurableSpace A][MeasurableSpace B]
    [BorelSpace A][BorelSpace B][SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)(I J:Set ℝ)(split:Euclidean n→A×B)
    (hmp:MeasurePreserving split volume (μ.prod ν))
    (hD:∀x y,orbitProductDistance (split x).1 (split x).2 (split y)=‖x-y‖)
    (u:A→ℝ)(v:B→ℝ)(hu:Measurable u)(hv:Measurable v)
    (m:ℕ){C:ℝ}(hC:0<C)
    (hCo:∀(a:A)(b:B)(R:ℝ)(k:ℕ)(f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(m+k))⁻¹)*f (u z.1,v z.2) ∂μ.prod ν)≤
       ∫⁻ r in I,∫⁻ t in J,orbitPotentialMajorant m k C R (meridionalDistance (u a) (v b) r t)*f (r,t)):
    HasFlatLiftKernelBounds (fun z=>microscopicEuclidean (u (split z).1,v (split z).2)) m (C*(2+m)):=by
  intro c r f hf
  have hfm:Measurable (fun p:ℝ×ℝ=>f (microscopicEuclidean p)):=
    hf.comp microscopicMeasureEquiv.measurable
  have hp (k:ℕ): (∫⁻ y in ball c r,
        ENNReal.ofReal ((‖c-y‖^(m+k))⁻¹)*f (microscopicEuclidean (u (split y).1,v (split y).2)))≤
      ∫⁻ s:ℝ,∫⁻ t:ℝ,orbitPotentialMajorant m k C r
        (meridionalDistance (u (split c).1) (v (split c).2) s t)*f (microscopicEuclidean (s,t)):=by
    rw [euclidean_block_kernel_lintegral μ ν split hmp hD hu hv c r (m+k) hf]
    exact (hCo (split c).1 (split c).2 r k _ hfm).trans
      (restricted_majorant_to_full I J m k C r _ _ f)
  constructor
  · have H:=(hp 0).trans (orbitPotentialMajorant_critical_convolution m hC.le
      (u (split c).1) (v (split c).2) hf)
    simp only [Nat.add_zero] at H
    refine H.trans ?_
    gcongr
    linarith
  · exact (hp 1).trans (orbitPotentialMajorant_inverse_convolution m hC.le
      (u (split c).1) (v (split c).2) hf)

theorem doubleRadialFlatProjection_kernel_bounds (i j:ℕ):
    ∃C>0,HasFlatLiftKernelBounds (doubleRadialFlatProjection i j) (i+1+(j+1)) C:=by
  obtain ⟨C,hC,H⟩:=double_radial_flat_kernel_bound i j
  exact ⟨C*(2+((i+1+(j+1):ℕ):ℝ)),by positivity,
    actual_flat_lift_bounds volume volume (Ioi 0) (Ioi 0)
      (euclideanTwoBlockSplit (i+2) (j+2))
      (euclideanTwoBlockSplit_measurePreserving _ _) (euclideanTwoBlockSplit_distance _ _)
      norm norm continuous_norm.measurable continuous_norm.measurable _ hC H⟩

theorem signedRadialFlatProjection_kernel_bounds (j:ℕ):
    ∃C>0,HasFlatLiftKernelBounds (signedRadialFlatProjection j) (j+1) C:=by
  obtain ⟨C,hC,H⟩:=signed_radial_flat_kernel_bound j
  exact ⟨C*(2+((j+1:ℕ):ℝ)),by positivity,
    actual_flat_lift_bounds volume volume univ (Ioi 0) (euclideanSignedRadialSplit (j+2))
      (euclideanSignedRadialSplit_measurePreserving _) (euclideanSignedRadialSplit_distance _)
      id norm measurable_id continuous_norm.measurable _ hC
      (fun a b R k f hf=>by simpa only [Measure.restrict_univ,id_eq] using H a b R k f hf)⟩

theorem radialSignedFlatProjection_kernel_bounds (i:ℕ):
    ∃C>0,HasFlatLiftKernelBounds (radialSignedFlatProjection i) (i+1) C:=by
  obtain ⟨C,hC,H⟩:=radial_signed_flat_kernel_bound i
  exact ⟨C*(2+((i+1:ℕ):ℝ)),by positivity,
    actual_flat_lift_bounds volume volume (Ioi 0) univ (euclideanRadialSignedSplit (i+2))
      (euclideanRadialSignedSplit_measurePreserving _) (euclideanRadialSignedSplit_distance _)
      norm id continuous_norm.measurable measurable_id _ hC
      (fun a b R k f hf=>by simpa only [Measure.restrict_univ,id_eq] using H a b R k f hf)⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
