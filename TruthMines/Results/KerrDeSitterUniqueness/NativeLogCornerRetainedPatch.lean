/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity

/-! # Actual normal-disc fields and their joint coercivity

The actual logarithmic corner fields are evaluated in inward normal
and tangential Euclidean coordinates. The comparison is valid on
the reflected patch, not an assumed flat-metric model.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem cornerNormal_laplacianAt (upper : Bool) {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ ∞ f (cornerNormalOrbit upper p)) :
    conformalLaplacian 1 (f∘cornerNormalOrbit upper) p =
      conformalLaplacian 1 f (cornerNormalOrbit upper p) := by
  let R := cornerNormalOrbit upper
  have he : ∀ᶠ v in 𝓝 p,DifferentiableAt ℝ f (R v) :=
    (cornerNormalOrbit_smooth upper).continuous.continuousAt.tendsto.eventually
      (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono
        fun _ h=>h.differentiableAt (by norm_num))
  have H (i : Fin 2) : orbD i (orbD i (f∘R)) p =
      orbD (cornerNormalSlot i) (orbD (cornerNormalSlot i) f) (R p) := by
    have E : orbD i (f∘R)=ᶠ[𝓝 p] fun v =>
        cornerNormalCoefficient upper i*(orbD (cornerNormalSlot i) f∘R) v := by
      filter_upwards [he] with v hv
      exact cornerNormal_partial upper hv i
    have hdi : ContDiffAt ℝ ∞ (orbD (cornerNormalSlot i) f) (R p) :=
      (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have EE : orbD i (orbD i (f∘R)) p =
        orbD i (fun v=>cornerNormalCoefficient upper i*(orbD (cornerNormalSlot i) f∘R) v) p :=
      directional_congr _ E
    rw [EE,orbD_scale_local i (cornerNormalCoefficient upper i)
      ((hdi.comp p (cornerNormalOrbit_smooth upper).contDiffAt).differentiableAt (by simp)),
      cornerNormal_partial upper (hdi.differentiableAt (by simp))]
    cases upper <;> fin_cases i <;> simp [cornerNormalCoefficient,cornerNormalSign,R]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘R)) p+orbD 1 (orbD 1 (f∘R)) p =
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) (R p)+orbD 1 (orbD 1 f) (R p)
  rw [H 0,H 1]
  simp [cornerNormalSlot]
  ring

private theorem cornerNormal_dotAt (upper : Bool) {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f (cornerNormalOrbit upper p)) :
    conformalDot 1 (f∘cornerNormalOrbit upper) (f∘cornerNormalOrbit upper) p =
      conformalDot 1 f f (cornerNormalOrbit upper p) := by
  let R := cornerNormalOrbit upper
  change (1:ℝ)⁻¹^2*(orbD 0 (f∘R) p*orbD 0 (f∘R) p)+orbD 1 (f∘R) p*orbD 1 (f∘R) p =
    (1:ℝ)⁻¹^2*(orbD 0 f (R p)*orbD 0 f (R p))+orbD 1 f (R p)*orbD 1 f (R p)
  rw [cornerNormal_partial upper hf 0,cornerNormal_partial upper hf 1]
  cases upper <;> norm_num [cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign,R] <;> ring

private theorem cornerNormalPacked_laplacianAt (upper : Bool) {f : OrbitPlane→ℝ} {z : E₂}
    (hf : ContDiffAt ℝ ∞ f (cornerNormalOrbit upper (euclideanPlane z))) :
    Δ ((f∘cornerNormalOrbit upper)∘euclideanPlane) z =
      conformalLaplacian 1 f (cornerNormalOrbit upper (euclideanPlane z)) := by
  rw [cornerPacked_laplacian (hf.comp _ (cornerNormalOrbit_smooth upper).contDiffAt),
    cornerNormal_laplacianAt upper hf]

private theorem cornerNormalPacked_gradient_sq (upper : Bool) {f : OrbitPlane→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (cornerNormalOrbit upper (euclideanPlane z))) :
    gradientMagnitude ((f∘cornerNormalOrbit upper)∘euclideanPlane) z ^ 2 =
      conformalDot 1 f f (cornerNormalOrbit upper (euclideanPlane z)) := by
  have hnon : 0≤conformalDot 1 f f (cornerNormalOrbit upper (euclideanPlane z)) := by
    let p := cornerNormalOrbit upper (euclideanPlane z)
    change 0≤(1:ℝ)⁻¹^2*(orbD 0 f p*orbD 0 f p)+orbD 1 f p*orbD 1 f p
    simp only [inv_one,one_pow,one_mul,←pow_two]
    positivity
  unfold gradientMagnitude
  rw [cornerPacked_gradient_norm (hf.comp _ ((cornerNormalOrbit_smooth upper).differentiable (by simp) _)),
    cornerNormal_dotAt upper hf,Real.sq_sqrt hnon]

def retainedCornerConstant (B : ℝ) : ℝ := max (10/axisSquareEta B) 2

theorem retainedCornerConstant_two_le (B : ℝ) : 2≤retainedCornerConstant B := le_max_right _ _

def cornerRetainedOrbitW (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B : ℝ) : OrbitPlane→ℝ :=
  if upper then logCornerw S T left north r0
  else logCornerW S T left north r0 (axisSquareEta B)

def cornerRetainedOrbitA (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 : ℝ) : OrbitPlane→ℝ :=
  if upper then logCornerP S T left north r0 else logCornerA S left north r0

def cornerRetainedOrbitF (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B : ℝ) : OrbitPlane→ℝ :=
  if upper then fun _=>0 else logCornerAxisCorrection S T left north r0 B

def cornerRetainedW (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B : ℝ) : E₂→ℝ :=
  (cornerRetainedOrbitW S T left north upper r0 B∘cornerNormalOrbit upper)∘euclideanPlane

def cornerRetainedA (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 : ℝ) : E₂→ℝ :=
  (cornerRetainedOrbitA S T left north upper r0∘cornerNormalOrbit upper)∘euclideanPlane

def cornerRetainedF (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B : ℝ) : E₂→ℝ :=
  (cornerRetainedOrbitF S T left north upper r0 B∘cornerNormalOrbit upper)∘euclideanPlane

def cornerRetainedH (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B : ℝ) (z : E₂) : ℝ := -Δ (cornerRetainedW S T left north upper r0 B) z

theorem cornerRetained_potential_eq (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B : ℝ) (z : E₂) :
    cornerNormalPotential S left north upper r0 z =
      2*S.Λ*Real.exp (2*(cornerRetainedW S T left north upper r0 B z-
        cornerRetainedA S T left north upper r0 z+cornerRetainedF S T left north upper r0 B z)) := by
  unfold cornerNormalPotential cornerRetainedW cornerRetainedA cornerRetainedF
  unfold cornerRetainedOrbitW cornerRetainedOrbitA cornerRetainedOrbitF
  cases upper
  · simp only [Bool.false_eq_true,ite_false,Function.comp_apply]
    rw [logCornerA_eq_reflected S T left north r0 B]
    unfold logCornerQ
    congr 2
    ring
  · simp only [ite_true,Function.comp_apply]
    rw [logCornerP_eq_reflected]
    unfold logCornerQ
    congr 2
    ring

private theorem corner_axis_angle {z : E₂} (hx : |z 0|<Real.pi/2) :
    (cornerNormalOrbit false (euclideanPlane z)).2∈Ioo (-(Real.pi/2)) (Real.pi/2) := by
  rw [abs_lt] at hx
  simpa [cornerNormalOrbit_apply,euclideanPlane_apply,cornerNormalOffset,cornerNormalSign] using hx

private theorem corner_horizon_angle {z : E₂} (hx : |z 0|<Real.pi/2) :
    (cornerNormalOrbit true (euclideanPlane z)).2∈Ioo 0 Real.pi := by
  rw [abs_lt] at hx
  simp [cornerNormalOrbit_apply,euclideanPlane_apply,cornerNormalOffset,cornerNormalSign]
  constructor <;> linarith [hx.1,hx.2]

private theorem corner_normal_time (upper : Bool) (z : E₂) :
    (cornerNormalOrbit upper (euclideanPlane z)).1=z 1 := by
  simp [cornerNormalOrbit_apply,euclideanPlane_apply]

theorem cornerRetained_actual_patch (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    {r0 B : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi) (hB : 0≤B)
    (hb : ∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B)
    {z : E₂} (ht : 0≤z 1) (hx : |z 0|<Real.pi/2) :
    ContDiffAt ℝ ∞ (cornerRetainedW S T left north upper r0 B) z ∧
    ContDiffAt ℝ ∞ (cornerRetainedA S T left north upper r0) z ∧
    |cornerRetainedF S T left north upper r0 B z|≤retainedCorrectionBound B ∧
    0≤cornerRetainedH S T left north upper r0 B z ∧
    cornerNormalPotential S left north upper r0 z+
      (gradientMagnitude (cornerRetainedA S T left north upper r0) z)^2≤
      retainedCornerConstant B*cornerRetainedH S T left north upper r0 B z := by
  let R := cornerNormalOrbit upper
  let p := R (euclideanPlane z)
  let W := cornerRetainedOrbitW S T left north upper r0 B
  let a := cornerRetainedOrbitA S T left north upper r0
  have ht' : 0≤p.1 := by rw [show p.1=z 1 from corner_normal_time upper z]; exact ht
  have H : ContDiffAt ℝ ∞ W p ∧ ContDiffAt ℝ ∞ a p ∧
      |cornerRetainedOrbitF S T left north upper r0 B p|≤retainedCorrectionBound B ∧
      0≤ -conformalLaplacian 1 W p ∧
      logCornerQ S left north r0 p+conformalDot 1 a a p≤
        retainedCornerConstant B*(-conformalLaplacian 1 W p) := by
    cases upper
    · have hθ := corner_axis_angle hx
      have hW := logCornerW_reflected_smoothAt S T left north hr hrx hry (axisSquareEta B) ht' hθ
      have ha := logCornerA_reflected_smoothAt S T left north hr hrx hry ht' hθ
      have hF := logCornerAxisCorrection_bound S T left north
        (logCornerB_reflected_bound S T left north hr hrx hry hB hb ht' hθ)
      have hH := neg_nonneg.mpr (logCornerW_reflected_superharmonic S T left north hr hrx hry hB hb ht' hθ)
      have hE := (logCorner_axis_retained_energy S T left north hr hrx hry hB hb ht' hθ).trans
        (mul_le_mul_of_nonneg_right (le_max_left (10/axisSquareEta B) (2:ℝ)) hH)
      exact ⟨hW,ha,hF,hH,hE⟩
    · have hθ := corner_horizon_angle hx
      have hW := logCornerw_reflected_smoothAt S T left north hr hrx hry ht' hθ
      have ha := logCornerP_reflected_smoothAt S T left north hr hrx hry ht' hθ
      have hH := neg_nonneg.mpr (logCornerw_reflected_superharmonic S T left north hr hrx hry ht' hθ)
      have hE := (logCorner_horizon_retained_energy S T left north hr hrx hry ht' hθ).trans
        (mul_le_mul_of_nonneg_right (retainedCornerConstant_two_le B) hH)
      exact ⟨hW,ha,by simpa [cornerRetainedOrbitF] using retainedCorrectionBound_nonneg B,hH,hE⟩
  obtain ⟨hWs,has,hF,hH,hE⟩ := H
  have hWs' : ContDiffAt ℝ ∞ (W∘cornerNormalOrbit upper) (euclideanPlane z) :=
    hWs.comp (euclideanPlane z) (cornerNormalOrbit_smooth upper).contDiffAt
  have has' : ContDiffAt ℝ ∞ (a∘cornerNormalOrbit upper) (euclideanPlane z) :=
    has.comp (euclideanPlane z) (cornerNormalOrbit_smooth upper).contDiffAt
  refine ⟨hWs'.comp z euclideanPlane.contDiff.contDiffAt,
    has'.comp z euclideanPlane.contDiff.contDiffAt,hF,?_,?_⟩
  · unfold cornerRetainedH cornerRetainedW
    rw [cornerNormalPacked_laplacianAt upper hWs]
    exact hH
  · unfold cornerRetainedH cornerRetainedW cornerRetainedA cornerNormalPotential
    rw [cornerNormalPacked_laplacianAt upper hWs,
      cornerNormalPacked_gradient_sq upper (has.differentiableAt (by simp))]
    exact hE

theorem cornerRetained_ball_coordinates {t₀ R : ℝ} (ht : R≤t₀) (hR : R≤Real.pi/2)
    {z : E₂} (hz : z∈ball (microscopicEuclidean (0,t₀)) R) :
    0≤z 1 ∧ |z 0|<Real.pi/2 := by
  let c := microscopicEuclidean (0,t₀)
  have H : ‖z-c‖<R := by simpa [c,mem_ball,dist_eq_norm] using hz
  have H₀ := (microscopic_coordinate_abs_le (z-c) 0).trans_lt H
  have H₁ := (microscopic_coordinate_abs_le (z-c) 1).trans_lt H
  change |z 0-c 0|<_ at H₀
  change |z 1-c 1|<_ at H₁
  have hc₀ : c 0=0 := rfl
  have hc₁ : c 1=t₀ := rfl
  rw [hc₀,sub_zero] at H₀
  rw [hc₁,abs_lt] at H₁
  exact ⟨by linarith [H₁.1],H₀.trans_le hR⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
