/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskLogMean
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials

/-! # Native reflected density data on a logarithmic corner edge

The normal and tangential coordinates are the signed affine swap of
the logarithmic corner coordinates. The actual density is odd and
the actual potential even, with positive inward derivative and the
true Euclidean equation on the positive half disk. No window moment
bound is inferred here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- False denotes the axis, true the horizon. -/
def cornerNormalSign (upper : Bool) : ℝ := if upper then -1 else 1

def cornerNormalOffset (upper : Bool) : ℝ := if upper then Real.pi/2 else 0

def cornerNormalCLM (upper : Bool) : OrbitPlane →L[ℝ] OrbitPlane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (cornerNormalSign upper • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Inward normal first, logarithmic time second, mapped to (t,θ). -/
def cornerNormalOrbit (upper : Bool) (p : OrbitPlane) : OrbitPlane :=
  cornerNormalCLM upper p+(0,cornerNormalOffset upper)

theorem cornerNormalOrbit_apply (upper : Bool) (p : OrbitPlane) :
    cornerNormalOrbit upper p = (p.2,cornerNormalOffset upper+cornerNormalSign upper*p.1) := by
  ext <;> simp [cornerNormalOrbit,cornerNormalCLM,add_comm]

theorem cornerNormalOrbit_smooth (upper : Bool) : ContDiff ℝ ∞ (cornerNormalOrbit upper) :=
  by
    change ContDiff ℝ ∞ (fun p => cornerNormalCLM upper p+(0,cornerNormalOffset upper))
    exact (cornerNormalCLM upper).contDiff.add contDiff_const

private theorem cornerNormalOrbit_deriv (upper : Bool) (p : OrbitPlane) :
    HasFDerivAt (cornerNormalOrbit upper) (cornerNormalCLM upper) p :=
  by
    change HasFDerivAt (fun q => cornerNormalCLM upper q+(0,cornerNormalOffset upper))
      (cornerNormalCLM upper) p
    exact (cornerNormalCLM upper).hasFDerivAt.add_const _

private def cornerNormalSlot (i : Fin 2) : Fin 2 := if i=0 then 1 else 0
private def cornerNormalCoefficient (upper : Bool) (i : Fin 2) : ℝ :=
  if i=0 then cornerNormalSign upper else 1

private theorem cornerNormal_basis (upper : Bool) (i : Fin 2) :
    cornerNormalCLM upper (planarBasis i) =
      cornerNormalCoefficient upper i • planarBasis (cornerNormalSlot i) := by
  cases upper <;> fin_cases i <;> ext <;>
    norm_num [cornerNormalCLM,cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign,planarBasis]

private theorem cornerNormal_partial (upper : Bool) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f (cornerNormalOrbit upper p)) (i : Fin 2) :
    orbD i (f∘cornerNormalOrbit upper) p =
      cornerNormalCoefficient upper i*orbD (cornerNormalSlot i) f (cornerNormalOrbit upper p) := by
  unfold orbD
  rw [(hf.hasFDerivAt.comp p (cornerNormalOrbit_deriv upper p)).fderiv,
    ContinuousLinearMap.comp_apply,cornerNormal_basis,map_smul,smul_eq_mul]

/-- The sign and coordinate swap preserve the native flat Laplacian. -/
theorem cornerNormal_laplacian (upper : Bool) {f : OrbitPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : OrbitPlane) :
    conformalLaplacian 1 (f∘cornerNormalOrbit upper) p =
      conformalLaplacian 1 f (cornerNormalOrbit upper p) := by
  let R := cornerNormalOrbit upper
  have H (i : Fin 2) : orbD i (orbD i (f∘R)) p =
      orbD (cornerNormalSlot i) (orbD (cornerNormalSlot i) f) (R p) := by
    have E : orbD i (f∘R) =
        fun z => cornerNormalCoefficient upper i*(orbD (cornerNormalSlot i) f∘R) z := by
      funext z
      exact cornerNormal_partial upper (hf.differentiable (by simp) _) i
    rw [E,orbD_scale_local i (cornerNormalCoefficient upper i)
      (((orbD_smooth hf (cornerNormalSlot i)).comp (cornerNormalOrbit_smooth upper)).differentiable
        (by simp) p),cornerNormal_partial upper
          ((orbD_smooth hf (cornerNormalSlot i)).differentiable (by simp) _) i]
    cases upper <;> fin_cases i <;> simp [cornerNormalCoefficient,cornerNormalSign,R]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘R)) p+orbD 1 (orbD 1 (f∘R)) p =
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) (R p)+orbD 1 (orbD 1 f) (R p)
  rw [H 0,H 1]
  simp [cornerNormalSlot]
  ring

private theorem cornerNormal_reflect (upper : Bool) (x t : ℝ) :
    cornerNormalOrbit upper (-x,t) =
      cornerThetaReflect (cornerNormalOffset upper) (cornerNormalOrbit upper (x,t)) := by
  rw [cornerNormalOrbit_apply,cornerNormalOrbit_apply]
  unfold cornerThetaReflect
  congr 1
  ring

/-- The actual density is odd across both physical angular edges. -/
theorem logCornerR_reflected_axis (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) (z : OrbitPlane) :
    logCornerR S T left north r0 (cornerThetaReflect 0 z) =
      -logCornerR S T left north r0 z := by
  let p := logCornerMap S.μ left north r0 z
  have E : (actualTargetBackground S T).ρ=fun w=>S.U w*S.V w :=
    nativeRegularFields_rho S T
  unfold logCornerR
  rw [corner_map_reflect_axis,E]
  change (S.U (p.1,2*logCornerSide north-p.2)*S.V (p.1,2*logCornerSide north-p.2)) /
    logCornerKappa S left = -(S.U p*S.V p/logCornerKappa S left)
  have U := S.u₀_reflected p.1 p.2
  have V := S.v₀_reflected p.1 p.2
  cases north <;> simp [logCornerSide,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,U.2.2.1,U.2.2.2,V.2.2.1,V.2.2.2,
    Real.sin_sub] <;> ring

theorem logCornerR_reflected_horizon (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) (z : OrbitPlane) :
    logCornerR S T left north r0 (cornerThetaReflect (Real.pi/2) z) =
      -logCornerR S T left north r0 z := by
  let p := logCornerMap S.μ left north r0 z
  have E : (actualTargetBackground S T).ρ=fun w=>S.U w*S.V w :=
    nativeRegularFields_rho S T
  unfold logCornerR
  rw [corner_map_reflect_horizon,E]
  change (S.U (2*logCornerSide left-p.1,p.2)*S.V (2*logCornerSide left-p.1,p.2)) /
    logCornerKappa S left = -(S.U p*S.V p/logCornerKappa S left)
  have U := S.u₀_reflected p.1 p.2
  have V := S.v₀_reflected p.1 p.2
  cases left <;> simp [logCornerSide,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,U.1,U.2.1,V.1,V.2.1,
    Real.sin_sub] <;> ring

/-- The actual Euclidean density and potential in inward normal coordinates. -/
def cornerNormalDensity (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 : ℝ) (z : E₂) : ℝ :=
  logCornerR S T left north r0 (cornerNormalOrbit upper (euclideanPlane z))

def cornerNormalPotential (S : Space) (left north upper : Bool) (r0 : ℝ) (z : E₂) : ℝ :=
  logCornerQ S left north r0 (cornerNormalOrbit upper (euclideanPlane z))

theorem cornerNormalDensity_smooth (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 : ℝ) : ContDiff ℝ ∞ (cornerNormalDensity S T left north upper r0) :=
  (logCornerR_smooth S T left north r0).comp
    ((cornerNormalOrbit_smooth upper).comp euclideanPlane.contDiff)

theorem cornerNormalPotential_smooth (S : Space) (left north upper : Bool)
    {r0 : ℝ} (hr : 0<r0) :
    ContDiff ℝ ∞ (cornerNormalPotential S left north upper r0) := by
  have H : ContDiff ℝ ∞ (logCornerQ S left north r0) := by
    unfold logCornerQ logCornerSigma
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      ((S.a_smooth.comp (logCornerMap_smooth S.μ left north r0)).add (logCorner_logRadius_smooth hr))))
  exact H.comp ((cornerNormalOrbit_smooth upper).comp euclideanPlane.contDiff)

theorem cornerNormalDensity_odd (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 x t : ℝ) :
    cornerNormalDensity S T left north upper r0 (microscopicEuclidean (-x,t)) =
      -cornerNormalDensity S T left north upper r0 (microscopicEuclidean (x,t)) := by
  simp only [cornerNormalDensity,microscopicEuclidean_plane,cornerNormal_reflect]
  cases upper
  · exact logCornerR_reflected_axis S T left north r0 _
  · exact logCornerR_reflected_horizon S T left north r0 _

theorem cornerNormalPotential_even (S : Space) (left north upper : Bool) (r0 x t : ℝ) :
    cornerNormalPotential S left north upper r0 (microscopicEuclidean (-x,t)) =
      cornerNormalPotential S left north upper r0 (microscopicEuclidean (x,t)) := by
  simp only [cornerNormalPotential,microscopicEuclidean_plane,cornerNormal_reflect]
  unfold logCornerQ
  cases upper
  · have H := congrFun (logCornerSigma_reflect_axis S left north r0) (cornerNormalOrbit false (x,t))
    change logCornerSigma S left north r0 (cornerThetaReflect 0 (cornerNormalOrbit false (x,t))) = _ at H
    rw [show cornerNormalOffset false=0 from rfl,H]
  · have H := congrFun (logCornerSigma_reflect_horizon S left north r0) (cornerNormalOrbit true (x,t))
    change logCornerSigma S left north r0 (cornerThetaReflect (Real.pi/2) (cornerNormalOrbit true (x,t))) = _ at H
    rw [show cornerNormalOffset true=Real.pi/2 from rfl,H]

private theorem cornerNormal_ball_bounds {t₀ h : ℝ} (hh : 0<h) (ht : h<t₀)
    {z : E₂} (hz : z∈ball (microscopicEuclidean (0,t₀)) (h/2)) :
    0≤z 1 ∧ |z 0|<h/2 := by
  let c := microscopicEuclidean (0,t₀)
  have H : ‖z-c‖ < h/2 := by simpa [c,mem_ball,dist_eq_norm] using hz
  have H₀ := (microscopic_coordinate_abs_le (z-c) 0).trans_lt H
  have H₁ := (microscopic_coordinate_abs_le (z-c) 1).trans_lt H
  change |z 0-c 0|<_ at H₀
  change |z 1-c 1|<_ at H₁
  have hc₀ : c 0=0 := rfl
  have hc₁ : c 1=t₀ := rfl
  rw [hc₀,sub_zero] at H₀
  rw [hc₁,abs_lt] at H₁
  exact ⟨by linarith [H₁.1],H₀⟩

private theorem cornerNormal_interior (S : Space) (left north upper : Bool)
    {r0 h t₀ : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    (hh : 0<h) (ht : h<t₀) (hθ : h≤Real.pi/4)
    {z : E₂} (hz : z∈ball (microscopicEuclidean (0,t₀)) (h/2)) (hx : 0<z 0) :
    logCornerMap S.μ left north r0 (cornerNormalOrbit upper (euclideanPlane z)) ∈ Exterior := by
  obtain ⟨ht₁,hx₁⟩ := cornerNormal_ball_bounds hh ht hz
  rw [abs_of_pos hx] at hx₁
  apply logCornerMap_interior S.μ_pos hr hrx hry left north
  · rw [cornerNormalOrbit_apply,euclideanPlane_apply]
    exact ht₁
  · rw [cornerNormalOrbit_apply,euclideanPlane_apply]
    cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
      constructor <;> linarith [Real.pi_pos]

private theorem cornerNormal_packed_eq (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 : ℝ) :
    cornerNormalDensity S T left north upper r0∘microscopicEuclidean =
      logCornerR S T left north r0∘cornerNormalOrbit upper := by
  funext p
  simp [cornerNormalDensity,microscopicEuclidean_plane]

/-- Genuine local reflected data for either logarithmic corner edge:
no good-centre or normalized moment hypothesis has been introduced. -/
theorem actualCorner_retainedOddDensityData (S : Space) (T : GlobalTwist S)
    (left north upper : Bool) {r0 h t₀ : ℝ}
    (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    (hh : 0<h) (ht : h<t₀) (hθ : h≤Real.pi/4) :
    RetainedOddDensityData (cornerNormalDensity S T left north upper r0)
      (cornerNormalPotential S left north upper r0) t₀ h := by
  let f := cornerNormalDensity S T left north upper r0
  let Q := cornerNormalPotential S left north upper r0
  let R := logCornerR S T left north r0
  let P := cornerNormalOrbit upper
  have fs : ContDiff ℝ ∞ f := cornerNormalDensity_smooth S T left north upper r0
  have Qs : ContDiff ℝ ∞ Q := cornerNormalPotential_smooth S left north upper hr
  have Rs : ContDiff ℝ ∞ R := logCornerR_smooth S T left north r0
  have E : f∘microscopicEuclidean=R∘P := cornerNormal_packed_eq S T left north upper r0
  refine ⟨fs.contDiffOn,Qs.contDiffOn,?_,?_,?_,?_,?_,?_⟩
  · intro x t _
    exact cornerNormalDensity_odd S T left north upper r0 x t
  · intro x t _
    exact cornerNormalPotential_even S left north upper r0 x t
  · intro z hz hx
    exact logCornerR_pos S T left north r0 (cornerNormal_interior S left north upper hr hrx hry hh ht hθ hz hx)
  · intro z hz hx
    obtain ⟨ht₁,_⟩ := cornerNormal_ball_bounds hh ht hz
    have hf : DifferentiableAt ℝ f (microscopicEuclidean (euclideanPlane z)) :=
      fs.differentiable (by simp) _
    have H := retainedPacked_orbD_at hf 0
    rw [microscopicEuclidean_leftInv,E,cornerNormal_partial upper (Rs.differentiable (by simp) _) 0] at H
    have H₁ : cornerNormalOrbit upper (euclideanPlane z)=(z 1,cornerNormalOffset upper) := by
      rw [cornerNormalOrbit_apply,euclideanPlane_apply,hx,mul_zero,add_zero]
    change 0<partialDeriv 0 f z
    rw [← H,H₁]
    cases upper
    · simpa [cornerNormalCoefficient,cornerNormalSlot,cornerNormalOffset,cornerNormalSign,R] using
        (logCorner_axis_trace S T left north hr hrx 0 ht₁).2.2.1
    · have hneg := (logCorner_horizon_trace S T left north hr hry ht₁).2.2.1
      simpa [cornerNormalCoefficient,cornerNormalSlot,cornerNormalOffset,cornerNormalSign,R] using
        (neg_pos.mpr hneg)
  · intro z hz hx
    have H := retainedPacked_laplacianOn (U:=univ) isOpen_univ fs.contDiffOn
      (show microscopicEuclidean (euclideanPlane z)∈(univ:Set E₂) by simp)
    rw [microscopicEuclidean_leftInv,E,cornerNormal_laplacian upper Rs] at H
    have HE := (logCorner_density_equations S T left north r0 hr
      (cornerNormal_interior S left north upper hr hrx hry hh ht hθ hz hx)).1
    change Δ f z=-(Q z*f z)
    rw [← H]
    change conformalLaplacian 1 R (P (euclideanPlane z)) =
      -(logCornerQ S left north r0 (P (euclideanPlane z))*R (P (euclideanPlane z)))
    linarith only [HE]
  · intro z _
    unfold cornerNormalPotential logCornerQ
    exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
