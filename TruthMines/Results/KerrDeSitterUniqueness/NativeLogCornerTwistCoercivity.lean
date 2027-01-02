/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWhitney
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDriftCutoffEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis

/-! # Actual interior axis-twist coercivity in the logarithmic corner

The two completed squares control the true relative-twist
gradient and target twist energy. The corner pullback carries
the drift to the ordinary flat Laplacian plus the gradient of
the actual log density. The compact cutoff estimate consequently
applies on any interior open patch with bounded normalized twist.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual coercivity from the two native completed squares. -/
theorem nativeAxisNormalizedTwist_square_coercive (S : Space) (T : GlobalTwist S)
    (north : Bool) {z : OrbitPlane} (hz : z∈Exterior) :
    let A := actualTargetBackground S T
    let b := nativeAxisNormalizedTwist S T north
    conformalDot S.μ b b z+targetTwistEnergy S.μ A z≤
      drift S.μ A.ρ (fun w=>b w^2) z := by
  let A := actualTargetBackground S T
  let b := nativeAxisNormalizedTwist S T north
  let b' := targetRelativeTwist A (relativeAxisTwistValue T north)
  obtain ⟨_,ps,Ys,_,_⟩ := actual_target_relative_data S T north hz
  have he : b=ᶠ[𝓝 z]b' := nativeAxisNormalizedTwist_germ S T north hz
  have hd (i : Fin 2) : d S.μ i b z=d S.μ i b' z := d_local_eq S.μ i he
  have hplus := targetRelativeTwist_twistEnergy_identity S.μ A
    (relativeAxisTwistValue T north) ps Ys
  change 4*targetTwistEnergy S.μ A z=∑i:Fin 2,(d S.μ i b' z+2*b' z*d S.μ i A.p z)^2 at hplus
  simp only [←hd,←he.self_of_nhds] at hplus
  have hminus := nativeAxisNormalizedTwist_square_identity S T north hz
  change drift S.μ A.ρ (fun w=>b w^2) z-4*targetTwistEnergy S.μ A z=
    (∑i:Fin 2,(d S.μ i b z-2*b z*d S.μ i A.p z)^2)+
      2*b z^2*(2*targetPotential A z+4*targetTwistEnergy S.μ A z) at hminus
  have hT : 0≤targetTwistEnergy S.μ A z := by
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hQ : 0≤targetPotential A z := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hremain : 0≤2*b z^2*(2*targetPotential A z+4*targetTwistEnergy S.μ A z) := by positivity
  have hn : 0≤∑i:Fin 2,(d S.μ i b z-2*b z*d S.μ i A.p z)^2 :=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hsum :
      (∑i:Fin 2,(d S.μ i b z-2*b z*d S.μ i A.p z)^2)+
      (∑i:Fin 2,(d S.μ i b z+2*b z*d S.μ i A.p z)^2) =
      2*conformalDot S.μ b b z+8*b z^2*conformalDot S.μ A.p A.p z := by
    simp only [dot_eq_dsum,Fin.sum_univ_two]
    ring
  have hP : 0≤conformalDot S.μ A.p A.p z := by
    rw [dot_eq_dsum]
    exact Finset.sum_nonneg fun _ _=>mul_self_nonneg _
  have hnonneg : 0≤8*b z^2*conformalDot S.μ A.p A.p z := by positivity
  change conformalDot S.μ b b z+targetTwistEnergy S.μ A z≤drift S.μ A.ρ (fun w=>b w^2) z
  linarith

/-- Packed actual twist field and the radius-squared physical twist energy. -/
def logCornerTwistPlane (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) : E₂→ℝ :=
  logCornerB S T left north r0∘euclideanPlane

def logCornerTwistEnergyPlane (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) (z : E₂) : ℝ :=
  (logCornerRadius r0 (euclideanPlane z))^2*
    targetTwistEnergy S.μ (actualTargetBackground S T) (logCornerMap S.μ left north r0 (euclideanPlane z))

theorem logCornerTwistEnergyPlane_nonneg (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) (z : E₂) :
    0≤logCornerTwistEnergyPlane S T left north r0 z := by
  unfold logCornerTwistEnergyPlane
  rw [targetTwistEnergy_eq_sum_B]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)

private theorem cornerTwist_packed_dot {f g : OrbitPlane→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (euclideanPlane z))
    (hg : DifferentiableAt ℝ g (euclideanPlane z)) :
    inner ℝ (planarGradient (f∘euclideanPlane) z) (planarGradient (g∘euclideanPlane) z)=
      conformalDot 1 f g (euclideanPlane z) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [planarGradient,dotProduct,plane_partial hf,plane_partial hg,Fin.sum_univ_two,mul_comm]
  change _=(1:ℝ)⁻¹^2*(orbD 0 f (euclideanPlane z)*orbD 0 g (euclideanPlane z))+
    orbD 1 f (euclideanPlane z)*orbD 1 g (euclideanPlane z)
  ring

/-- The actual corner drift uses the true log of the scaled density,
not a separate surrogate or a rescaled source chosen by assumption. -/
theorem logCornerAxisTwist_square_coercive (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) {z : E₂}
    (hz : logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior) :
    let b := logCornerTwistPlane S T left north r0
    let f := logCornerLogDensityPlane S T left north r0
    ‖planarGradient b z‖^2+logCornerTwistEnergyPlane S T left north r0 z≤
      Laplacian.laplacian (fun x=>b x^2) z+
        inner ℝ (planarGradient f z) (planarGradient (fun x=>b x^2) z) := by
  let A := actualTargetBackground S T
  let m := logCornerMap S.μ left north r0
  let q := euclideanPlane z
  let p := m q
  let b := nativeAxisNormalizedTwist S T north
  let κ := logCornerKappa S left
  let f := fun w=>Real.log (A.ρ w/κ)
  let ρs := logCornerRadius r0 q
  obtain ⟨hρs,_,_,hρ,hbs⟩ := actual_target_relative_data S T north hz
  have hκ : 0<κ := logCornerKappa_pos S left
  have hms := (logCornerMap_smooth S.μ left north r0).contDiffAt (x:=q)
  have hfs : ContDiffAt ℝ ∞ f p := (hρs.div_const κ).log (div_ne_zero hρ.ne' hκ.ne')
  have hbcs : ContDiffAt ℝ ∞ (b∘m) q := hbs.comp q hms
  have hfcs : ContDiffAt ℝ ∞ (f∘m) q := hfs.comp q hms
  have hb2cs : ContDiffAt ℝ ∞ ((fun w=>b w^2)∘m) q := (hbs.pow 2).comp q hms
  have hfd : HasDerivAt (fun u:ℝ=>Real.log (u/κ)) (A.ρ p)⁻¹ (A.ρ p) := by
    have hn : A.ρ p≠0 := hρ.ne'
    have hd := (Real.hasDerivAt_log (div_ne_zero hn hκ.ne')).comp (A.ρ p)
      ((hasDerivAt_id (A.ρ p)).div_const κ)
    change HasDerivAt (fun u:ℝ=>Real.log (u/κ)) ((A.ρ p/κ)⁻¹*(1/κ)) (A.ρ p) at hd
    have he : (A.ρ p/κ)⁻¹*(1/κ)=(A.ρ p)⁻¹ := by field_simp [hn,hκ.ne']
    rw [he] at hd
    exact hd
  have hdot : targetGradientDot S.μ f (fun w=>b w^2) p =
      conformalDot S.μ A.ρ (fun w=>b w^2) p / A.ρ p := by
    unfold targetGradientDot
    rw [←dot_eq_dsum, dot_comm S.μ f _, dot_chain_right S.μ _
      (hρs.differentiableAt (by simp)) hfd, dot_comm S.μ _ A.ρ]
    ring
  have h1 := nativeAxisNormalizedTwist_square_coercive S T north hz
  have H := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρs)
  change ρs^2*(conformalDot S.μ b b p+targetTwistEnergy S.μ A p)≤
    ρs^2*drift S.μ A.ρ (fun w=>b w^2) p at H
  change ‖planarGradient ((b∘m)∘euclideanPlane) z‖^2+
      ρs^2*targetTwistEnergy S.μ A p≤
    Laplacian.laplacian (((fun w=>b w^2)∘m)∘euclideanPlane) z+
      inner ℝ (planarGradient ((f∘m)∘euclideanPlane) z)
        (planarGradient (((fun w=>b w^2)∘m)∘euclideanPlane) z)
  rw [←real_inner_self_eq_norm_sq, cornerTwist_packed_dot (hbcs.differentiableAt (by simp))
    (hbcs.differentiableAt (by simp)),
    cornerPacked_laplacian hb2cs,
    cornerTwist_packed_dot (hfcs.differentiableAt (by simp)) (hb2cs.differentiableAt (by simp))]
  rw [logCornerPull_dot S.μ r0 left north (hbs.differentiableAt (by simp))
    (hbs.differentiableAt (by simp)),
    logCornerPull_laplacian S.μ r0 left north (hbs.pow 2),
    logCornerPull_dot S.μ r0 left north (hfs.differentiableAt (by simp))
      ((hbs.pow 2).differentiableAt (by simp)),hdot]
  unfold targetGradientDot
  rw [←dot_eq_dsum]
  unfold drift at H
  convert H using 1 <;> ring

/-- The actual fields are smooth on an interior pullback patch. -/
theorem logCornerTwist_fields_smoothAt (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) {z : E₂}
    (hz : logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior) :
    ContDiffAt ℝ ∞ (logCornerTwistPlane S T left north r0) z ∧
    ContDiffAt ℝ ∞ (logCornerLogDensityPlane S T left north r0) z ∧
    ContDiffAt ℝ ∞ (logCornerTwistEnergyPlane S T left north r0) z := by
  let A := actualTargetBackground S T
  let m := logCornerMap S.μ left north r0∘euclideanPlane
  have hm : ContDiff ℝ ∞ m :=
    (logCornerMap_smooth S.μ left north r0).comp euclideanPlane.contDiff
  obtain ⟨_,hps,hYs,_,hbs⟩ := actual_target_relative_data S T north hz
  have hb := hbs.comp z hm.contDiffAt
  have hf := ((logCornerR_smooth S T left north r0).comp euclideanPlane.contDiff).contDiffAt
    (x:=z)
  have ht : ContDiffAt ℝ ∞ (targetTwistEnergy S.μ A) (m z) := by
    rw [funext (targetTwistEnergy_eq_sum_B S.μ A)]
    exact ContDiffAt.sum fun i _=>(targetB_smoothAt S.μ A i hps hYs).pow 2
  exact ⟨hb,hf.log (logCornerR_pos S T left north r0 hz).ne',
    (((logCornerRadius_smooth r0).comp euclideanPlane.contDiff).contDiffAt.pow 2).mul
      (ht.comp z hm.contDiffAt)⟩

/-- The unweighted cutoff bound (4.5) for the genuine corner
fields on any actual interior open patch with bounded relative twist. -/
theorem logCornerAxisTwist_cutoff_energy (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) {U : Set E₂} (hU : IsOpen U)
    (hgeom : ∀z∈U, logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior)
    {B : ℝ} (hB : 0≤B) (hb : ∀z∈U, |logCornerTwistPlane S T left north r0 z|≤B)
    (φ : E₂→ℝ) (hφ : IsSmoothTestOn U φ) :
    let b := logCornerTwistPlane S T left north r0
    let f := logCornerLogDensityPlane S T left north r0
    let V := logCornerTwistEnergyPlane S T left north r0
    (∫z,φ z^2*(‖planarGradient b z‖^2+V z))≤
      (32*B^2)*((∫z,‖planarGradient φ z‖^2)+∫z,φ z^2*‖planarGradient f z‖^2) := by
  let b := logCornerTwistPlane S T left north r0
  let f := logCornerLogDensityPlane S T left north r0
  let V := logCornerTwistEnergyPlane S T left north r0
  have hs (z : E₂) (hz : z∈U) := logCornerTwist_fields_smoothAt S T left north r0 (hgeom z hz)
  have hbs : ContDiffOn ℝ ∞ b U := fun z hz=>(hs z hz).1.contDiffWithinAt
  have hfs : ContDiffOn ℝ ∞ f U := fun z hz=>(hs z hz).2.1.contDiffWithinAt
  have hVs : ContinuousOn V U := fun z hz=>(hs z hz).2.2.continuousAt.continuousWithinAt
  have hVi : IntegrableOn V (tsupport φ) :=
    (hVs.mono hφ.2.2).integrableOn_compact hφ.2.1
  have H := drift_twist_cutoff_energy hU hB (by norm_num : (0:ℝ)<1)
    b f V φ hbs hfs hφ hVi (fun z hz=>⟨hb z hz,
      logCornerTwistEnergyPlane_nonneg S T left north r0 z,by
      rw [one_mul]; exact logCornerAxisTwist_square_coercive S T left north r0 (hgeom z hz)⟩)
  simpa using H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
