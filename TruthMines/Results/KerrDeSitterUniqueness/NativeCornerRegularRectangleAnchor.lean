/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
import Mathlib.Tactic

/-! # Actual regular-field rectangle anchor

The regular lower and upper reflected fields are transported through
the genuine area-preserving product chart. The common closed Whitney
disk is a positive-area reference set for the fixed rectangle. The
explicit reference-mean and gradient moments thus bound the actual
quadratic value moment.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual regular field on either of the fixed reflected corner
rectangles has a bounded quadratic value moment at the supplied
common reference level, from the true Dirichlet mass and mean input. -/
theorem nativeCorner_regular_rectangle_sq_anchor (upper:Bool) {a b N C : ℝ}
    (hab:a<b) (hN:0≤N) (hC:0≤C)
    (ha:a≤ -(Real.pi/512)) (hb:Real.pi/512≤b) :
    ∃ Kbound≥0,∀ (S:Space) (T:GlobalTwist S) (left north:Bool) (r0 t_ref m:ℝ),
      0<r0 → r0<S.μ*Real.pi → r0<Real.pi → 0<t_ref+a →
      let q := cornerNormalizedPull 1 t_ref
        (if upper then logCornerP S T left north r0 else logCornerA S left north r0)
      let K := cornerPackedRect a b (cornerAnchorLower upper)
        (cornerAnchorLower upper+cornerAnchorWidth upper)
      let D := closedBall (microscopicEuclidean (0,Real.pi/8)) (Real.pi/512)
      IntegrableOn (fun z=>‖planarGradient q z‖^2) K →
      (∫ z in K, ‖planarGradient q z‖^2)≤N →
      |(∫ z in D,q z)/volume.real D-m/2|≤C →
      IntegrableOn (fun z=>(q z-m/2)^2) K ∧
      (∫ z in K,(q z-m/2)^2)≤Kbound := by
  let ell := cornerAnchorWidth upper
  let l := cornerAnchorLower upper
  let K := cornerPackedRect a b l (l+ell)
  let D := closedBall (microscopicEuclidean (0,Real.pi/8)) (Real.pi/512)
  let F := cornerProductChart l
  let R := NativeStrip.rect a b ell
  let E := F ⁻¹' D
  let v0 := Real.pi*(Real.pi/512)^2
  have hv0 : 0<v0 := by dsimp [v0]; positivity
  have hell : 0<ell := by cases upper <;> dsimp [ell,cornerAnchorWidth] <;> linarith [Real.pi_pos]
  have hK : IsCompact K := cornerPackedRect_compact a b l (l+ell)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDK : D⊆K := by
    change closedBall _ _⊆K
    rw [←closure_ball _ (by positivity : Real.pi/512≠0)]
    exact closure_minimal (cornerAnchor_reference_disk_subset upper ha hb) hK.isClosed
  have hvolD : v0≤volume.real D := by
    dsimp [v0]
    rw [←plane_ball_real_volume (microscopicEuclidean (0,Real.pi/8)) (by positivity : 0≤Real.pi/512)]
    exact measureReal_mono ball_subset_closedBall hD.measure_ne_top
  have hE : MeasurableSet E := hD.measurableSet.preimage F.measurable
  have hER : E⊆R := by
    change F ⁻¹' D⊆NativeStrip.rect a b ell
    rw [←cornerProductChart_preimage_rect a b l ell]
    exact preimage_mono hDK
  have hvolE : volume.real E=volume.real D := by
    unfold E
    rw [measureReal_def,measureReal_def,
      (cornerProductChart_preserving l).measure_preimage hD.measurableSet.nullMeasurableSet]
  obtain ⟨Kbound,hKb,H⟩ := NativeStrip.fixed_rectangle_sq_bound_of_reference_mean
    hab hell (show 0≤2*N by positivity) hC hv0
  refine ⟨Kbound,hKb,?_⟩
  intro S T left north r0 t_ref m hr hrx hry ht q _ _ hgi hgrad hmean
  let O := if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
    else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)
  let U := O∩{z:E₂|0<t_ref+z 0}
  have hO : IsOpen O := by cases upper <;> exact nativeCornerStrip_open _ _
  have hU : IsOpen U := hO.inter
    (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (0:Fin 2)).continuous))
  have hKU : K⊆U := by
    intro z hz
    refine ⟨cornerAnchor_rect_in_patch upper a b hz,?_⟩
    have hz0 : a≤z 0 := hz.1.1
    exact show 0<t_ref+z 0 by linarith
  have hqs (z:E₂) (hz:z∈U) : ContDiffAt ℝ ∞ q z := by
    let p := cornerShiftEquiv t_ref z
    have hp0 : 0≤p.1 := by
      rw [show p=(t_ref+z 0,z 1) from cornerShiftEquiv_apply t_ref z]
      exact hz.2.le
    have hp1 : p.2=z 1 := by rw [show p=(t_ref+z 0,z 1) from cornerShiftEquiv_apply t_ref z]
    have hθ := hz.1
    cases upper
    · change -(5*Real.pi/12)<z 1 ∧ z 1<5*Real.pi/12 at hθ
      have hrad : p.2∈Ioo (-(Real.pi/2)) (Real.pi/2) := by
        rw [hp1]
        exact ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_pos]⟩
      exact cornerNormalizedPull_smoothAt 1 t_ref
        (logCornerA_reflected_smoothAt S T left north hr hrx hry hp0 hrad)
    · change Real.pi/12<z 1 ∧ z 1<11*Real.pi/12 at hθ
      have hrad : p.2∈Ioo 0 Real.pi := by
        rw [hp1]
        exact ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_pos]⟩
      exact cornerNormalizedPull_smoothAt 1 t_ref
        (logCornerP_reflected_smoothAt S T left north hr hrx hry hp0 hrad)
  obtain ⟨Q,hQ,_,eqQ⟩ := exists_compact_smooth_extension hK hU hKU hqs
  let u := Q∘F
  have hu : ContDiff ℝ ∞ u := hQ.comp (cornerProductChart_smooth l)
  have hder (i:Fin 2) (z:E₂) (hz:z∈K) : partialDeriv i Q z=partialDeriv i q z := by
    unfold partialDeriv
    rw [(eqQ z hz).fderiv_eq]
  have hI (i:Fin 2) : IntegrableOn (fun z=>(partialDeriv i Q z)^2) K :=
    ((partialDeriv_smooth hQ i).continuous.pow 2).continuousOn.integrableOn_compact hK
  have hcomp (i:Fin 2) : (∫ p in R,(orbD i u p)^2)≤N := by
    have hpt (z:E₂) (hz:z∈K) : (partialDeriv i Q z)^2≤‖planarGradient q z‖^2 := by
      rw [hder i z hz]
      have H : |partialDeriv i q z|≤‖planarGradient q z‖ := by
        simpa [planarGradient] using microscopic_coordinate_abs_le (planarGradient q z) i
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    calc
      (∫ p in R,(orbD i u p)^2)=∫ p in R,(partialDeriv i Q (F p))^2 := by
        apply setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).measurableSet
        intro p _
        change (orbD i (Q∘cornerProductChart l) p)^2=(partialDeriv i Q (cornerProductChart l p))^2
        rw [cornerProductChart_orbD l ((hQ.differentiable (by simp)) _) i]
      _=∫ z in K,(partialDeriv i Q z)^2 :=
        (cornerPackedRect_integral (fun z=>(partialDeriv i Q z)^2) a b l ell).symm
      _≤_ := (setIntegral_mono_on (hI i) hgi hK.measurableSet hpt).trans hgrad
  have hgrad' : (∫ p in R,(orbD 0 u p)^2)+(∫ p in R,(orbD 1 u p)^2)≤2*N :=
    by linarith [hcomp 0,hcomp 1]
  have hmeanEq : NativeStrip.referenceMean E u=(∫ z in D,q z)/volume.real D := by
    unfold NativeStrip.referenceMean
    rw [hvolE]
    congr 1
    calc
      (∫ p in E,u p)=(∫ z in D,Q z) := by
        conv_rhs => rw [←(cornerProductChart_preserving l).map_eq,setIntegral_map_equiv]
        rfl
      _=(∫ z in D,q z) :=
        setIntegral_congr_fun hD.measurableSet (fun z hz=>(eqQ z (hDK hz)).eq_of_nhds)
  have hanchor : |NativeStrip.referenceMean E u-m/2|≤C := by
    rw [hmeanEq]
    exact hmean
  obtain ⟨hInt,hbound⟩ := H u hu hgrad' E (m/2) hE hER
    (hvolE.symm ▸ hvolD) hanchor
  have hn (z:E₂) (hz:z∈K) : (Q z-m/2)^2=(q z-m/2)^2 := by
    rw [(eqQ z hz).eq_of_nhds]
  have hInt' : IntegrableOn (fun z=>(Q z-m/2)^2) K :=
    (cornerPackedRect_integrableOn (fun z=>(Q z-m/2)^2) a b l ell).mpr hInt
  refine ⟨hInt'.congr_fun hn hK.measurableSet,?_⟩
  calc
    (∫ z in K,(q z-m/2)^2)=(∫ z in K,(Q z-m/2)^2) :=
      (setIntegral_congr_fun hK.measurableSet hn).symm
    _=∫ p in R,(u p-m/2)^2 :=
      cornerPackedRect_integral (fun z=>(Q z-m/2)^2) a b l ell
    _≤_ := hbound

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
