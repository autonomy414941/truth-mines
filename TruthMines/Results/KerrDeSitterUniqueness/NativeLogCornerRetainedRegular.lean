/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic

/-! # The actual regular fields on reflected corner patches

The axis relative twist extends evenly, and the regular lapse field
is recovered from the already reflected potential and the true
bounded relative-twist correction. The horizon regular axial field
is the actual difference w minus Sigma.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCornerB_reflect_axis (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) : logCornerB S T left north r0∘cornerThetaReflect 0=logCornerB S T left north r0 := by
  funext z
  unfold Function.comp logCornerB
  rw [corner_map_reflect_axis]
  have H := nativeAxisNormalizedTwist_reflected S T north
    (logCornerMap S.μ left north r0 z).1 (logCornerMap S.μ left north r0 z).2
  cases north
  · rw [show logCornerSide false=Real.pi from rfl,H.2.2.2]
  · rw [show logCornerSide true=0 from rfl,mul_zero,zero_sub,H.2.2.1]

private theorem logCornerB_axis_zero (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 t : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (ht : 0≤t) :
    logCornerB S T left north r0 (t,0)=0 := by
  obtain ⟨_,hy⟩ := logCornerMap_axis_edge S.μ_pos hr hrx left north ht
  let p := logCornerMap S.μ left north r0 (t,0)
  change p.2=logCornerSide north at hy
  have E : p=(p.1,if north then 0 else Real.pi) := Prod.ext rfl hy
  change nativeAxisNormalizedTwist S T north p=0
  rw [E]
  exact nativeAxisNormalizedTwist_axis S T north _

private theorem logCornerB_smooth_nonnegative (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 t θ : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    (ht : 0≤t) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) :
    ContDiffAt ℝ ∞ (logCornerB S T left north r0) (t,θ) := by
  let p := logCornerMap S.μ left north r0 (t,θ)
  have hm := (logCornerMap_smooth S.μ left north r0).contDiffAt (x:=(t,θ))
  rcases hθ.eq_or_lt with h0|hp
  · subst θ
    obtain ⟨_,hy⟩ := logCornerMap_axis_edge S.μ_pos hr hrx left north ht
    have hd : 1+relativeAxisSign north*Real.cos p.2≠0 := by
      change p.2=logCornerSide north at hy
      rw [hy]
      cases north <;> norm_num [relativeAxisSign,logCornerSide]
    exact (nativeAxisNormalizedTwist_smoothAt S T north (z:=p) (vProfile_pos S p).ne' hd).comp (t,0) hm
  · have hi := logCornerMap_interior (z:=(t,θ)) S.μ_pos hr hrx hry left north ht ⟨hp,hθ'⟩
    exact (native_b_data S T north hi).comp (t,θ) hm

theorem logCornerB_reflected_smoothAt (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    {z : OrbitPlane} (ht : 0≤z.1) (hθ : z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)) :
    ContDiffAt ℝ ∞ (logCornerB S T left north r0) z := by
  rcases z with ⟨t,θ⟩
  by_cases h : 0≤θ
  · exact logCornerB_smooth_nonnegative S T left north hr hrx hry ht h hθ.2
  · have H : ContDiffAt ℝ ∞ (logCornerB S T left north r0) (cornerThetaReflect 0 (t,θ)) := by
      change ContDiffAt ℝ ∞ _ (t,2*0-θ)
      exact logCornerB_smooth_nonnegative S T left north hr hrx hry ht (by linarith)
        (by linarith [hθ.1])
    rw [← logCornerB_reflect_axis S T left north r0]
    exact H.comp _ (cornerThetaReflect_smooth 0).contDiffAt

theorem logCornerB_reflected_bound (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 B : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi) (hB : 0≤B)
    (hb : ∀ p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B)
    {z : OrbitPlane} (ht : 0≤z.1) (hθ : z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)) :
    |logCornerB S T left north r0 z|≤B := by
  rcases z with ⟨t,θ⟩
  have H (θ' : ℝ) (h0 : 0≤θ') (h1 : θ'<Real.pi/2) :
      |logCornerB S T left north r0 (t,θ')|≤B := by
    rcases h0.eq_or_lt with h|h
    · subst θ'
      rw [logCornerB_axis_zero S T left north hr hrx ht,abs_zero]
      exact hB
    · exact hb _ (logCornerMap_mem_collar S left north hr hrx hry ht ⟨h,h1⟩)
  by_cases h : 0≤θ
  · exact H θ h hθ.2
  · have E := congrFun (logCornerB_reflect_axis S T left north r0) (t,θ)
    change logCornerB S T left north r0 (t,2*0-θ)=_ at E
    rw [← E]
    exact H _ (by linarith) (by linarith [hθ.1])

/-- The bounded relative-twist correction at the axis, absent on the horizon. -/
def logCornerAxisCorrection (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 B : ℝ) (z : OrbitPlane) : ℝ :=
  Real.log (1+(logCornerB S T left north r0 z)^2)+
    axisSquareEta B*(logCornerB S T left north r0 z)^2

def retainedCorrectionBound (B : ℝ) : ℝ := Real.log (1+B^2)+axisSquareEta B*B^2

theorem retainedCorrectionBound_nonneg (B : ℝ) : 0≤retainedCorrectionBound B :=
  add_nonneg (Real.log_nonneg (by linarith [sq_nonneg B])) (mul_nonneg (axisSquareEta_pos B).le (sq_nonneg B))

theorem logCornerAxisCorrection_bound (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 B : ℝ} {z : OrbitPlane} (hb : |logCornerB S T left north r0 z|≤B) :
    |logCornerAxisCorrection S T left north r0 B z|≤retainedCorrectionBound B := by
  let b := logCornerB S T left north r0 z
  have H := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at H
  have hnon : 0≤logCornerAxisCorrection S T left north r0 B z :=
    add_nonneg (Real.log_nonneg (by linarith [sq_nonneg b] : 1≤1+b^2))
      (mul_nonneg (axisSquareEta_pos B).le (sq_nonneg b))
  rw [abs_of_nonneg hnon]
  exact add_le_add (Real.log_le_log (by positivity) (by linarith))
    (mul_le_mul_of_nonneg_left H (axisSquareEta_pos B).le)

theorem logCornerAxisCorrection_reflect (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 B : ℝ) :
    logCornerAxisCorrection S T left north r0 B∘cornerThetaReflect 0 =
      logCornerAxisCorrection S T left north r0 B := by
  funext z
  unfold Function.comp logCornerAxisCorrection
  rw [show logCornerB S T left north r0 (cornerThetaReflect 0 z) =
    logCornerB S T left north r0 z from congrFun (logCornerB_reflect_axis S T left north r0) z]

/-- The actual regular field identities, used across the regular edges. -/
theorem logCornerA_eq_reflected (S : Space) (T : GlobalTwist S) (left north : Bool) (r0 B : ℝ) :
    logCornerA S left north r0 = fun z =>
      logCornerW S T left north r0 (axisSquareEta B) z-logCornerSigma S left north r0 z+
        logCornerAxisCorrection S T left north r0 B z := by
  funext z
  rw [logCornerW_eq]
  unfold logCornerAxisCorrection
  ring

theorem logCornerP_eq_reflected (S : Space) (T : GlobalTwist S) (left north : Bool) (r0 : ℝ) :
    logCornerP S T left north r0 = fun z =>
      logCornerw S T left north r0 z-logCornerSigma S left north r0 z := by
  funext z
  rw [logCornerw_eq]
  ring

theorem logCornerA_reflect_axis (S : Space) (T : GlobalTwist S) (left north : Bool) (r0 : ℝ) :
    logCornerA S left north r0∘cornerThetaReflect 0=logCornerA S left north r0 := by
  have W := logCornerW_reflect_axis S T left north r0 (axisSquareEta 0)
  have hSigma := logCornerSigma_reflect_axis S left north r0
  have F := logCornerAxisCorrection_reflect S T left north r0 0
  rw [logCornerA_eq_reflected S T left north r0 0]
  funext z
  exact congrArg₂ (·+·) (congrArg₂ (·-·) (congrFun W z) (congrFun hSigma z)) (congrFun F z)

theorem logCornerP_reflect_horizon (S : Space) (T : GlobalTwist S) (left north : Bool) (r0 : ℝ) :
    logCornerP S T left north r0∘cornerThetaReflect (Real.pi/2)=logCornerP S T left north r0 := by
  rw [logCornerP_eq_reflected]
  funext z
  exact congrArg₂ (·-·) (congrFun (logCornerw_reflect_horizon S T left north r0) z)
    (congrFun (logCornerSigma_reflect_horizon S left north r0) z)

theorem logCornerA_reflected_smoothAt (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    {z : OrbitPlane} (ht : 0≤z.1) (hθ : z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)) :
    ContDiffAt ℝ ∞ (logCornerA S left north r0) z := by
  rw [logCornerA_eq_reflected S T left north r0 0]
  have hbs := (logCornerB_reflected_smoothAt S T left north hr hrx hry ht hθ).pow 2
  have hFs : ContDiffAt ℝ ∞ (logCornerAxisCorrection S T left north r0 0) z :=
    ((contDiffAt_const.add hbs).log (by positivity)).add (contDiffAt_const.mul hbs)
  exact ((logCornerW_reflected_smoothAt S T left north hr hrx hry _ ht hθ).sub
    (logCornerSigma_smooth_reflected S left north hr).contDiffAt).add hFs

theorem logCornerP_reflected_smoothAt (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    {z : OrbitPlane} (ht : 0≤z.1) (hθ : z.2∈Ioo 0 Real.pi) :
    ContDiffAt ℝ ∞ (logCornerP S T left north r0) z := by
  rw [logCornerP_eq_reflected]
  exact (logCornerw_reflected_smoothAt S T left north hr hrx hry ht hθ).sub
    (logCornerSigma_smooth_reflected S left north hr).contDiffAt

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
