/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceSmallBall
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedBand
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic

/-! # Actual corner sources on common small interior disks

The genuine packed H/G sources are controlled by the actual
log-density, logarithmic difference and relative-twist energies.
Their existing conditional nested-disk estimates give one common
small radius. The outer field bounds remain explicit hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerAxisSourcePlane (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 B : ℝ) (z : E₂) : ℝ :=
  -Laplacian.laplacian (logCornerW S T left north r0 (axisSquareEta B)∘euclideanPlane) z

def logCornerHorizonSourcePlane (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) (z : E₂) : ℝ :=
  -Laplacian.laplacian (logCornerw S T left north r0∘euclideanPlane) z

/-- Exact packed source control and the true logarithmic-gradient
parallelogram identity at a mapped interior point. -/
theorem logCorner_packed_sources_upper (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 B : ℝ} (hr : 0<r0) (hB : 0≤B) {z:E₂}
    (hz : z∈logCornerDifferenceDomain S left north r0)
    (hb : |logCornerTwistPlane S T left north r0 z|≤B) :
    let Q := logCornerQ S left north r0 (euclideanPlane z)
    let A := logCornerA S left north r0∘euclideanPlane
    let P := logCornerP S T left north r0∘euclideanPlane
    let b := logCornerTwistPlane S T left north r0
    let f := logCornerLogDensityPlane S T left north r0
    let h := logCornerDifferencePlane S T left north r0
    let V := logCornerTwistEnergyPlane S T left north r0 z
    let H := logCornerAxisSourcePlane S T left north r0 B z
    let G := logCornerHorizonSourcePlane S T left north r0 z
    0≤H ∧ 0≤G ∧
    H≤40*(Q+‖planarGradient A z‖^2+V+‖planarGradient b z‖^2) ∧
    G=Q/2+‖planarGradient P z‖^2+V ∧
    ‖planarGradient A z‖^2+‖planarGradient P z‖^2=
      (‖fderiv ℝ f z‖^2+‖planarGradient h z‖^2)/2 := by
  let q := euclideanPlane z
  let p := logCornerMap S.μ left north r0 q
  let Aphys := actualTargetBackground S T
  let R2 := (logCornerRadius r0 q)^2
  let A0 := logCornerA S left north r0
  let P0 := logCornerP S T left north r0
  let b0 := logCornerB S T left north r0
  let A := A0∘euclideanPlane
  let P := P0∘euclideanPlane
  let b := logCornerTwistPlane S T left north r0
  let f := logCornerLogDensityPlane S T left north r0
  let h := logCornerDifferencePlane S T left north r0
  let V := logCornerTwistEnergyPlane S T left north r0 z
  let Q := logCornerQ S left north r0 q
  let H := logCornerAxisSourcePlane S T left north r0 B z
  let G := logCornerHorizonSourcePlane S T left north r0 z
  have hp : p∈Exterior := hz
  have hms := (logCornerMap_smooth S.μ left north r0).contDiffAt (x:=q)
  have hAs : ContDiffAt ℝ ∞ A0 q := by
    have hs : ContDiffAt ℝ ∞ (nativeAxisLogLapse S) p :=
      (U_smooth S).contDiffAt.log (U_pos S hp).ne'
    exact (hs.comp q hms).sub contDiffAt_const
  have hPs : ContDiffAt ℝ ∞ P0 q := by
    have hs : ContDiffAt ℝ ∞ Aphys.p p :=
      (nativeRegularFields S T).logAxial_smoothOn.contDiffAt
        ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hp)
    exact hs.comp q hms
  have hbs : ContDiffAt ℝ ∞ b0 q := corner_b_smooth S T left north r0 hp
  have hW := logCornerW_smoothAt_interior S T left north hr (axisSquareEta B) hp
  have hw := logCornerw_smoothAt_interior S T left north hr hp
  have hA : ‖planarGradient A z‖^2=
      R2*(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2) := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (planarGradient (A0∘euclideanPlane) z) (planarGradient (A0∘euclideanPlane) z)=_
    rw [cornerPacked_dot (hAs.differentiableAt (by simp)) (hAs.differentiableAt (by simp))]
    exact logCornerA_energy S left north r0 hp
  have hP : ‖planarGradient P z‖^2=R2*(∑i:Fin 2,(d S.μ i Aphys.p p)^2) := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (planarGradient (P0∘euclideanPlane) z) (planarGradient (P0∘euclideanPlane) z)=_
    rw [cornerPacked_dot (hPs.differentiableAt (by simp)) (hPs.differentiableAt (by simp))]
    exact logCornerP_energy S T left north r0 hp
  have hDb : ‖planarGradient b z‖^2=R2*(∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2) := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (planarGradient (b0∘euclideanPlane) z) (planarGradient (b0∘euclideanPlane) z)=_
    rw [cornerPacked_dot (hbs.differentiableAt (by simp)) (hbs.differentiableAt (by simp))]
    have hs := (native_b_data S T north hp).differentiableAt (by simp)
    change conformalDot 1 (nativeAxisNormalizedTwist S T north∘logCornerMap S.μ left north r0)
      (nativeAxisNormalizedTwist S T north∘logCornerMap S.μ left north r0) q=_
    rw [logCornerPull_dot _ _ _ _ hs hs]
    simp [targetGradientDot,pow_two,R2,p]
  have hV : V=R2*(∑i:Fin 2,(targetB S.μ Aphys i p)^2) := by
    unfold V logCornerTwistEnergyPlane
    rw [targetTwistEnergy_eq_sum_B]
  have hQ : Q=R2*(2*targetPotential Aphys p) := logCornerQ_eq S T left north r0 hr
  have hH : H= -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) q := by
    unfold H logCornerAxisSourcePlane
    rw [cornerPacked_laplacian hW]
  have hG : G= -conformalLaplacian 1 (logCornerw S T left north r0) q := by
    unfold G logCornerHorizonSourcePlane
    rw [cornerPacked_laplacian hw]
  have hEc :
      R2*(2*targetPotential Aphys p+(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
        (∑i:Fin 2,(targetB S.μ Aphys i p)^2)+
        (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2))=
      Q+‖planarGradient A z‖^2+V+‖planarGradient b z‖^2 := by
    rw [hQ,hA,hV,hDb]; ring
  have hC := logCorner_coercivity S T left north r0 hB hr hp hb
  change axisSquareEta B/10*
    (R2*(2*targetPotential Aphys p+(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ Aphys i p)^2)+
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2)))≤
    -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) q ∧
    -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) q≤
      40*(R2*(2*targetPotential Aphys p+(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ Aphys i p)^2)+
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2))) at hC
  rw [hEc,←hH] at hC
  have hGeq : G=Q/2+‖planarGradient P z‖^2+V := by
    rw [hG,logCorner_horizonPotential_equation S T left north r0 hr hp,hQ,hP,hV]
    ring
  have hQ0 : 0≤Q := by unfold Q logCornerQ; exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
  have hV0 : 0≤V := logCornerTwistEnergyPlane_nonneg S T left north r0 z
  have hH0 : 0≤H := (mul_nonneg (div_nonneg (axisSquareEta_pos B).le (by norm_num))
    (show 0≤Q+‖planarGradient A z‖^2+V+‖planarGradient b z‖^2 by positivity)).trans hC.1
  have hG0 : 0≤G := by rw [hGeq]; positivity
  refine ⟨hH0,hG0,hC.2,hGeq,?_⟩
  have hfg : f=ᶠ[𝓝 z] (fun x=>A x+P x) := by
    filter_upwards [(logCornerDifferenceDomain_open S left north r0).mem_nhds hz] with w hw
    exact logCorner_density_log_eq S T left north r0 hw
  have hAh := (hAs.comp z euclideanPlane.contDiff.contDiffAt).differentiableAt (by simp)
  have hPh := (hPs.comp z euclideanPlane.contDiff.contDiffAt).differentiableAt (by simp)
  have hfi (i : Fin 2) : partialDeriv i f z=partialDeriv i A z+partialDeriv i P z := by
    calc
      _=partialDeriv i (fun x=>A x+P x) z := by unfold partialDeriv; rw [hfg.fderiv_eq]
      _=_ := partialDeriv_add hAh hPh
  have hhi (i : Fin 2) : partialDeriv i h z=partialDeriv i P z-partialDeriv i A z :=
    partialDeriv_sub hPh hAh
  change ‖planarGradient A z‖^2+‖planarGradient P z‖^2=
    (‖fderiv ℝ f z‖^2+‖planarGradient h z‖^2)/2
  have hn (u:E₂→ℝ) : ‖planarGradient u z‖^2=gradSq u z := by
    rw [planarGradient_norm_fderiv]
    exact gradientMagnitude_sq_eq_gradSq u z
  have hfN : ‖fderiv ℝ f z‖^2=gradSq f z := gradientMagnitude_sq_eq_gradSq f z
  rw [hn A,hn P,hn h,hfN]
  unfold gradSq
  simp only [Fin.sum_univ_two,hfi,hhi]
  ring

/-- Common small-ball bound for the actual two raw sources under
the explicitly bounded outer difference and twist fields. -/
theorem logCorner_interior_source_smallBall_uniform {R Bdiff Btwist : ℝ}
    (hR : 0<R) (hBd : 0≤Bdiff) (hBt : 0≤Btwist) :
    ∀ε>0,∃r>0,r≤R∧
      ∀ (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},0<r0→∀c:E₂,
        closedBall c R⊆logCornerDifferenceDomain S left north r0→
        (∀z∈closedBall c R,|logCornerDifferencePlane S T left north r0 z|≤Bdiff)→
        (∀z∈closedBall c R,|logCornerTwistPlane S T left north r0 z|≤Btwist)→
        let K:=closedBall c r
        let H:=logCornerAxisSourcePlane S T left north r0 Btwist
        let G:=logCornerHorizonSourcePlane S T left north r0
        (IntegrableOn H K ∧ (0≤ᵐ[volume.restrict K] H) ∧ (∫z in K,H z)≤ε) ∧
        (IntegrableOn G K ∧ (0≤ᵐ[volume.restrict K] G) ∧ (∫z in K,G z)≤ε) := by
  intro ε hε
  let α := ε/120
  have hα : 0<α := by dsimp [α]; positivity
  obtain ⟨C,hC,HC⟩ := logCorner_interior_smallBall_energy hR
  obtain ⟨n,hn⟩ := exists_nat_gt (C/α)
  have hCn : C/((n:ℝ)+1)≤α := by
    rw [div_le_iff₀ (by positivity)]
    have H := (div_lt_iff₀ hα).mp hn
    nlinarith only [H,hα]
  let d := R*Real.exp (-((n:ℝ)+1))
  have hd : 0<d := by dsimp [d]; positivity
  have hdR : d≤R := mul_le_of_le_one_right hR.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨r1,hr1,hr1R,H1⟩ := logCorner_interior_twist_smallBall_uniform hR hBt α hα
  obtain ⟨r2,hr2,hr2R,H2⟩ := logCorner_interior_difference_smallBall_uniform hR hBd hBt α hα
  let r := min d (min r1 r2)
  have hr : 0<r := lt_min hd (lt_min hr1 hr2)
  have hrd : r≤d := min_le_left _ _
  have hr₁ : r≤r1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r≤r2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrR : r≤R := hrd.trans hdR
  refine ⟨r,hr,hrR,?_⟩
  intro S T left north r0 hr0 c hc hh hb
  let K := closedBall c r
  let H := logCornerAxisSourcePlane S T left north r0 Btwist
  let G := logCornerHorizonSourcePlane S T left north r0
  let f := logCornerLogDensityPlane S T left north r0
  let Q := fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)
  let b := logCornerTwistPlane S T left north r0
  let h := logCornerDifferencePlane S T left north r0
  let V := logCornerTwistEnergyPlane S T left north r0
  let E0 := fun z=>Q z+‖fderiv ℝ f z‖^2/2
  let E1 := fun z=>‖planarGradient b z‖^2+V z
  let E2 := fun z=>‖planarGradient h z‖^2
  have hKR : K⊆closedBall c R := closedBall_subset_closedBall hrR
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨i0,n0,m0⟩ := HC S T left north hr0 c hc n
  obtain ⟨i1,n1,m1⟩ := H1 S T left north hr0 c hc hb
  obtain ⟨i2,m2⟩ := H2 S T left north hr0 c hc hh hb
  have s0 : K⊆closedBall c d := closedBall_subset_closedBall hrd
  have s1 : K⊆closedBall c r1 := closedBall_subset_closedBall hr₁
  have s2 : K⊆closedBall c r2 := closedBall_subset_closedBall hr₂
  have i0' : IntegrableOn E0 K := i0.mono_set s0
  have i1' : IntegrableOn E1 K := i1.mono_set s1
  have i2' : IntegrableOn E2 K := i2.mono_set s2
  have m0' : (∫z in K,E0 z)≤α :=
    (setIntegral_mono_set i0 n0 s0.eventuallySubset).trans (m0.trans hCn)
  have m1' : (∫z in K,E1 z)≤α :=
    (setIntegral_mono_set i1 n1 s1.eventuallySubset).trans m1
  have m2' : (∫z in K,E2 z)≤α :=
    (setIntegral_mono_set i2 (Eventually.of_forall fun _=>sq_nonneg _) s2.eventuallySubset).trans m2
  have hp (z:E₂) (hz:z∈K) : z∈logCornerDifferenceDomain S left north r0 := hc (hKR hz)
  have hPoint (z:E₂) (hz:z∈K) := logCorner_packed_sources_upper S T left north hr0 hBt
    (hp z hz) (hb z (hKR hz))
  have hHi : IntegrableOn H K :=
    (show ContinuousOn H K from fun z hz=>
      (retainedBand_laplacian_continuousAt
        ((logCornerW_smoothAt_interior S T left north hr0 (axisSquareEta Btwist) (hp z hz)).comp
          z euclideanPlane.contDiff.contDiffAt)).neg.continuousWithinAt).integrableOn_compact hK
  have hGi : IntegrableOn G K :=
    (show ContinuousOn G K from fun z hz=>
      (retainedBand_laplacian_continuousAt
        ((logCornerw_smoothAt_interior S T left north hr0 (hp z hz)).comp
          z euclideanPlane.contDiff.contDiffAt)).neg.continuousWithinAt).integrableOn_compact hK
  have hdom (z:E₂) (hz:z∈K) :
      H z≤40*(E0 z+E1 z+E2 z) ∧ G z≤40*(E0 z+E1 z+E2 z) := by
    obtain ⟨hH,hG,hH',hG',hE⟩ := hPoint z hz
    have hA0 := sq_nonneg (‖planarGradient (logCornerA S left north r0∘euclideanPlane) z‖)
    have hP0 := sq_nonneg (‖planarGradient (logCornerP S T left north r0∘euclideanPlane) z‖)
    have hQ0 : 0≤Q z := by dsimp [Q,logCornerQ]; exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
    have hV0 : 0≤V z := logCornerTwistEnergyPlane_nonneg S T left north r0 z
    have hb0 := sq_nonneg (‖planarGradient b z‖)
    have hf0 := sq_nonneg (‖fderiv ℝ f z‖)
    have hh0 := sq_nonneg (‖planarGradient h z‖)
    change H z≤40*(Q z+‖planarGradient (logCornerA S left north r0∘euclideanPlane) z‖^2+
      V z+‖planarGradient b z‖^2) at hH'
    change G z=Q z/2+‖planarGradient (logCornerP S T left north r0∘euclideanPlane) z‖^2+V z at hG'
    change ‖planarGradient (logCornerA S left north r0∘euclideanPlane) z‖^2+
      ‖planarGradient (logCornerP S T left north r0∘euclideanPlane) z‖^2=
        (‖fderiv ℝ f z‖^2+‖planarGradient h z‖^2)/2 at hE
    dsimp [E0,E1,E2]
    constructor <;> linarith only [hH',hG',hE,hA0,hP0,hQ0,hV0,hb0,hf0,hh0]
  have i01 : IntegrableOn (fun z=>E0 z+E1 z) K :=
    (i0'.add i1').congr (Eventually.of_forall fun _=>rfl)
  have i012 : IntegrableOn (fun z=>E0 z+E1 z+E2 z) K :=
    (i01.add i2').congr (Eventually.of_forall fun _=>rfl)
  have Ibound : (∫z in K,40*(E0 z+E1 z+E2 z))≤ε := by
    rw [integral_const_mul,integral_add i01 i2',integral_add i0' i1']
    dsimp [α] at m0' m1' m2'
    linarith
  refine ⟨⟨hHi,(ae_restrict_mem hK.measurableSet).mono (fun z hz=>(hPoint z hz).1),?_⟩,
    ⟨hGi,(ae_restrict_mem hK.measurableSet).mono (fun z hz=>(hPoint z hz).2.1),?_⟩⟩
  · exact (setIntegral_mono_on hHi (i012.const_mul 40) hK.measurableSet
      (fun z hz=>(hdom z hz).1)).trans Ibound
  · exact (setIntegral_mono_on hGi (i012.const_mul 40) hK.measurableSet
      (fun z hz=>(hdom z hz).2)).trans Ibound

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
