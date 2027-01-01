/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeZeroTraceOddPoisson
import Mathlib.Tactic

/-! # Odd parity for a continuous representative of the true odd extension

The normal reflection preserves measure and an actual axis-centered
ball. Almost-everywhere equality with the literal odd extension
determines the continuous representative's odd parity pointwise,
including its zero value at the edge. No value of the original
function on the edge is prescribed here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The literal zero-trace extension is odd at every point,
irrespective of the regularity of the original function. -/
theorem zeroTraceOddExtension_reflect (r:ℝ)(u:E₂→ℝ)(z:E₂):
    zeroTraceOddExtension r u (angularReflect 0 z)= -zeroTraceOddExtension r u z:=by
  have H:angularReflect 0 (angularReflect 0 z)=z:=by
    rw [←angularReflect_symm]
    exact (angularReflect 0).symm_apply_apply z
  unfold zeroTraceOddExtension
  rw [H]
  ring

private theorem oddRep_reflection_axis_fix (s:ℝ):
    angularReflect 0 (microscopicEuclidean (s,0))=microscopicEuclidean (s,0):=by
  ext i
  fin_cases i
  · exact (angularReflect_coords 0 _).1
  · change (angularReflect 0 (microscopicEuclidean (s,0))) 1=0
    rw [(angularReflect_coords 0 _).2]
    norm_num [microscopicEuclidean]

private theorem oddRep_reflection_distance (s:ℝ)(z:E₂):
    dist (angularReflect 0 z) (microscopicEuclidean (s,0))=dist z (microscopicEuclidean (s,0)):=by
  let o:=microscopicEuclidean (s,0)
  have H0:(angularReflect 0 z-o) 0=(z-o) 0:=by
    change (angularReflect 0 z) 0-o 0=z 0-o 0
    rw [(angularReflect_coords 0 z).1]
  have H1:(angularReflect 0 z-o) 1= -(z-o) 1:=by
    change (angularReflect 0 z) 1-o 1= -(z 1-o 1)
    rw [(angularReflect_coords 0 z).2]
    simp [o,microscopicEuclidean]
  change dist (angularReflect 0 z) o=dist z o
  rw [dist_eq_norm,dist_eq_norm,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,H0,H1,abs_neg]

/-- Almost-everywhere equality with the true odd extension on a
genuine axis-centered ball forces the continuous representative
to be odd on the entire ball, hence zero at its axis center. -/
theorem zeroTraceOddExtension_continuous_rep_odd {r R:ℝ}(hR:0<R)(s:ℝ)
    (u v:E₂→ℝ)
    (hv:ContinuousOn v (ball (microscopicEuclidean (s,0)) R))
    (hAE:zeroTraceOddExtension r u=ᵐ[volume.restrict (ball (microscopicEuclidean (s,0)) R)] v):
    (∀z∈ball (microscopicEuclidean (s,0)) R,v (angularReflect 0 z)= -v z)∧
      v (microscopicEuclidean (s,0))=0:=by
  let o:=microscopicEuclidean (s,0)
  let B:=ball o R
  let H:=angularReflect 0
  let w:=zeroTraceOddExtension r u
  have hmap:MapsTo H B B:=by
    intro z hz
    change dist (angularReflect 0 z) o<R
    rw [oddRep_reflection_distance]
    exact hz
  have hAll:∀ᵐ z∂volume,z∈B→w z=v z:=(ae_restrict_iff' measurableSet_ball).mp hAE
  have hRef:∀ᵐ z∂volume,H z∈B→w (H z)=v (H z):=by
    apply (H.measurableEmbedding.ae_map_iff (p:=fun z=>z∈B→w z=v z)).mp
    rw [(angularReflect_preserving 0).map_eq]
    exact hAll
  have hOddAE:(fun z=>v (H z))=ᵐ[volume.restrict B] fun z=> -v z:=by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [hAll,hRef] with z hz hzr hb
    exact (hzr (hmap hb)).symm.trans ((zeroTraceOddExtension_reflect r u z).trans (congrArg Neg.neg (hz hb)))
  have hOdd:EqOn (fun z=>v (H z)) (fun z=> -v z) B:=
    Measure.eqOn_open_of_ae_eq hOddAE isOpen_ball
      (hv.comp (angularReflect_smooth 0).continuous.continuousOn hmap) hv.neg
  refine ⟨hOdd,?_⟩
  have h:=hOdd (mem_ball_self hR)
  change v (angularReflect 0 o)= -v o at h
  rw [oddRep_reflection_axis_fix] at h
  change v o=0
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
