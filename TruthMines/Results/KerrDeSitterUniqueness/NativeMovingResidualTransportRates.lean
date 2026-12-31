/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingResidualTransport
import Mathlib.Tactic

/-! # Transport of the off-shell residual derivative

The raw residuals are genuine joint smooth functions of the family
parameter and the unevaluated spatial point. When the background
residuals vanish throughout the open exterior, their spatial derivative
there is zero. The chain rule at the moving spatial point consequently
adds no spatial term to the raw fixed-point residual derivative.
No nearby family of exact solutions is required.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F : JointRegularFamily)

private def movingJointDir (μ₀ : ℝ) (i : Fin 2) (f : JointPoint → ℝ) (z : JointPoint) : ℝ :=
  fderiv ℝ f z (jointSpace (μ₀/F.scale z.1) i)

private theorem movingDirection_smooth (μ₀ : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun z : JointPoint => jointSpace (μ₀/F.scale z.1) i) := by
  fin_cases i
  · have E : (fun z : JointPoint => jointSpace (μ₀/F.scale z.1) 0) =
        fun z => ((0 : ℝ),(F.scale z.1 * μ₀⁻¹,0)) := by
      funext z
      simp [jointSpace, div_eq_mul_inv, mul_comm]
    change ContDiff ℝ ∞ (fun z : JointPoint => jointSpace (μ₀/F.scale z.1) 0)
    rw [E]
    exact contDiff_const.prodMk (((F.scale_smooth.comp contDiff_fst).mul contDiff_const).prodMk contDiff_const)
  · change ContDiff ℝ ∞ (fun _ : JointPoint => ((0 : ℝ),((0:ℝ),(1:ℝ))))
    exact contDiff_const

private theorem movingJointDir_smoothOn (μ₀ : ℝ) (i : Fin 2)
    {U : Set JointPoint} (ho : IsOpen U) {f : JointPoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (F.movingJointDir μ₀ i f) U :=
  fun z hz => (((hf.contDiffAt (ho.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).clm_apply
    ((F.movingDirection_smooth μ₀ i).contDiffAt)).contDiffWithinAt

private theorem movingJointDir_slice (μ₀ : ℝ) (i : Fin 2) {f : JointPoint → ℝ}
    {t : ℝ} {p : OrbitPlane} (hf : DifferentiableAt ℝ f (t,p)) :
    d (μ₀/F.scale t) i (fun q => f (t,q)) p =
      F.movingJointDir μ₀ i f (t,p) :=
  jointSlice_space_eq (μ₀/F.scale t) i hf

private theorem movingJointDir_local (μ₀ : ℝ) (i : Fin 2) {f : JointPoint → ℝ}
    {t : ℝ} {p : OrbitPlane} (hf : DifferentiableAt ℝ f (t,p))
    {g : OrbitPlane → ℝ} (he : g =ᶠ[𝓝 p] fun q => f (t,q)) :
    d (μ₀/F.scale t) i g p = F.movingJointDir μ₀ i f (t,p) :=
  (d_local_eq _ i he).trans (F.movingJointDir_slice μ₀ i hf)

private theorem spatial_slice_tendsto (t : ℝ) (p : OrbitPlane) :
    Tendsto (fun q : OrbitPlane => (t,q)) (𝓝 p) (𝓝 (t,p)) :=
  (continuous_const.prodMk continuous_id).continuousAt

private theorem movingJointDir_eventually (μ₀ : ℝ) (i : Fin 2)
    {U : Set JointPoint} (ho : IsOpen U) {f : JointPoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) :
    d (μ₀/F.scale t) i (fun q => f (t,q)) =ᶠ[𝓝 p]
      fun q => F.movingJointDir μ₀ i f (t,q) := by
  filter_upwards [(spatial_slice_tendsto t p).eventually (ho.mem_nhds hp)] with q hq
  exact F.movingJointDir_slice μ₀ i ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))

private def rawJointB (μ₀ Λ J : ℝ) (i : Fin 2) (z : JointPoint) : ℝ :=
  (1/2:ℝ) * Real.exp (-2*(F.rawTarget Λ J).p z) *
    F.movingJointDir μ₀ i (F.rawTarget Λ J).Y z

private theorem rawJointB_smoothOn (μ₀ Λ J : ℝ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (F.rawJointB μ₀ Λ J i) polarInterior := by
  unfold rawJointB
  exact (contDiffOn_const.mul (Real.contDiff_exp.contDiffOn.comp
    (contDiffOn_const.mul (F.rawP_smoothOn Λ J)) (mapsTo_univ _ _))).mul
    (F.movingJointDir_smoothOn μ₀ i polarInterior_open (F.rawTwist_smooth Λ J).contDiffOn)

private theorem rawJointB_eq (μ₀ Λ J : ℝ) (i : Fin 2) (t : ℝ) (p : OrbitPlane) :
    targetB (μ₀/F.scale t) ((F.rawTarget Λ J).slice t) i p =
      F.rawJointB μ₀ Λ J i (t,p) := by
  rw [targetB_eq]
  unfold rawJointB JointTarget.slice
  rw [F.movingJointDir_slice μ₀ i ((F.rawTwist_smooth Λ J).differentiable (by simp) (t,p))]

private def jointDivergence (μ₀ : ℝ) (W : Fin 2 → JointPoint → ℝ) (z : JointPoint) : ℝ :=
  ∑ i, F.movingJointDir μ₀ i (W i) z

private def jointLaplacian (μ₀ : ℝ) (f : JointPoint → ℝ) (z : JointPoint) : ℝ :=
  F.jointDivergence μ₀ (fun i => F.movingJointDir μ₀ i f) z

private theorem finTwo_smoothOn {U : Set JointPoint} {f : Fin 2 → JointPoint → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun z => ∑ i, f i z) U := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

private theorem jointDivergence_smoothOn (μ₀ : ℝ) {U : Set JointPoint} (ho : IsOpen U)
    {W : Fin 2 → JointPoint → ℝ} (hw : ∀ i, ContDiffOn ℝ ∞ (W i) U) :
    ContDiffOn ℝ ∞ (F.jointDivergence μ₀ W) U :=
  finTwo_smoothOn (fun i => F.movingJointDir_smoothOn μ₀ i ho (hw i))

private theorem jointLaplacian_smoothOn (μ₀ : ℝ) {U : Set JointPoint} (ho : IsOpen U)
    {f : JointPoint → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (F.jointLaplacian μ₀ f) U :=
  F.jointDivergence_smoothOn μ₀ ho (fun i => F.movingJointDir_smoothOn μ₀ i ho hf)

private theorem divergence_eq_joint (μ₀ : ℝ) {U : Set JointPoint} (ho : IsOpen U)
    {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U)
    {w : Fin 2 → OrbitPlane → ℝ} {W : Fin 2 → JointPoint → ℝ}
    (hw : ∀ i, ContDiffOn ℝ ∞ (W i) U)
    (he : ∀ i, w i =ᶠ[𝓝 p] fun q => W i (t,q)) :
    divergence (μ₀/F.scale t) w p = F.jointDivergence μ₀ W (t,p) := by
  unfold divergence jointDivergence
  apply Finset.sum_congr rfl
  intro i _
  exact F.movingJointDir_local μ₀ i (((hw i).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)) (he i)

private theorem laplacian_eq_joint (μ₀ : ℝ) {U : Set JointPoint} (ho : IsOpen U)
    {f : JointPoint → ℝ} (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) :
    laplacian (μ₀/F.scale t) (fun q => f (t,q)) p = F.jointLaplacian μ₀ f (t,p) := by
  unfold laplacian jointLaplacian
  exact F.divergence_eq_joint μ₀ ho hp
    (fun i => F.movingJointDir_smoothOn μ₀ i ho hf)
    (fun i => F.movingJointDir_eventually μ₀ i ho hf hp)

private def rawJointResidual (μ₀ Λ J : ℝ) (k : Fin 4) (z : JointPoint) : ℝ :=
  let A := F.rawTarget Λ J
  ![F.jointLaplacian μ₀ A.ρ z + 2*A.jointPot z*A.ρ z,
    F.jointDivergence μ₀ (fun i w => A.ρ w * F.movingJointDir μ₀ i A.p w) z +
      A.ρ z * (2*(∑ i, (F.rawJointB μ₀ Λ J i z)^2) + A.jointPot z),
    F.jointDivergence μ₀ (fun i w => A.ρ w * F.rawJointB μ₀ Λ J i w) z -
      2*A.ρ z*(∑ i, F.movingJointDir μ₀ i A.p z * F.rawJointB μ₀ Λ J i z),
    (F.jointLaplacian μ₀ A.q z + (∑ i, (F.movingJointDir μ₀ i A.p z)^2)) +
      ((∑ i, (F.rawJointB μ₀ Λ J i z)^2) + A.jointPot z)] k

private theorem rawJointResidual_smoothOn (μ₀ Λ J : ℝ) (k : Fin 4) :
    ContDiffOn ℝ ∞ (F.rawJointResidual μ₀ Λ J k) polarInterior := by
  let A := F.rawTarget Λ J
  let U := polarInterior
  have hρ : ContDiffOn ℝ ∞ A.ρ U := (F.rawRho_smooth Λ J).contDiffOn
  have hp : ContDiffOn ℝ ∞ A.p U := F.rawP_smoothOn Λ J
  have hq : ContDiffOn ℝ ∞ A.q U := F.rawQ_smoothOn Λ J
  have hL : ContDiffOn ℝ ∞ A.jointPot U := A.jointPot_smoothOn hp hq
  have hd (i : Fin 2) := F.movingJointDir_smoothOn μ₀ i polarInterior_open hp
  have hB (i : Fin 2) := F.rawJointB_smoothOn μ₀ Λ J i
  have hBS := finTwo_smoothOn (fun i => (hB i).pow 2)
  have hPS := finTwo_smoothOn (fun i => (hd i).pow 2)
  have hPB := finTwo_smoothOn (fun i => (hd i).mul (hB i))
  have hD := F.jointDivergence_smoothOn μ₀ polarInterior_open (fun i => hρ.mul (hd i))
  have hY := F.jointDivergence_smoothOn μ₀ polarInterior_open (fun i => hρ.mul (hB i))
  fin_cases k
  · exact (F.jointLaplacian_smoothOn μ₀ polarInterior_open hρ).add
      ((contDiffOn_const.mul hL).mul hρ)
  · exact hD.add (hρ.mul ((contDiffOn_const.mul hBS).add hL))
  · exact hY.sub ((contDiffOn_const.mul hρ).mul hPB)
  · exact ((F.jointLaplacian_smoothOn μ₀ polarInterior_open hq).add hPS).add (hBS.add hL)

private theorem rawResidual_eq_joint (μ₀ Λ J t : ℝ) {p : OrbitPlane}
    (hp : (t,p) ∈ polarInterior) (k : Fin 4) :
    F.rawResidual μ₀ Λ J k (t,p) = F.rawJointResidual μ₀ Λ J k (t,p) := by
  let A := F.rawTarget Λ J
  let μ := μ₀/F.scale t
  have hρ : ContDiffOn ℝ ∞ A.ρ polarInterior := (F.rawRho_smooth Λ J).contDiffOn
  have hP : ContDiffOn ℝ ∞ A.p polarInterior := F.rawP_smoothOn Λ J
  have hQ : ContDiffOn ℝ ∞ A.q polarInterior := F.rawQ_smoothOn Λ J
  have hd (i : Fin 2) : d μ (i) (A.slice t).p p = F.movingJointDir μ₀ i A.p (t,p) :=
    F.movingJointDir_slice μ₀ i ((hP.contDiffAt (polarInterior_open.mem_nhds hp)).differentiableAt (by simp))
  have hB (i : Fin 2) : targetB μ (A.slice t) i p = F.rawJointB μ₀ Λ J i (t,p) :=
    F.rawJointB_eq μ₀ Λ J i t p
  have hL := A.jointPot_eq t p
  have hlρ := F.laplacian_eq_joint μ₀ polarInterior_open hρ hp
  have hlQ := F.laplacian_eq_joint μ₀ polarInterior_open hQ hp
  have hD : targetDivergence μ (A.slice t) p =
    F.jointDivergence μ₀ (fun i w => A.ρ w * F.movingJointDir μ₀ i A.p w) (t,p) := by
    unfold targetDivergence
    apply F.divergence_eq_joint μ₀ polarInterior_open hp
    · intro i
      exact hρ.mul (F.movingJointDir_smoothOn μ₀ i polarInterior_open hP)
    · intro i
      filter_upwards [F.movingJointDir_eventually μ₀ i polarInterior_open hP hp] with q hq
      change A.ρ (t,q) * d μ i (fun r => A.p (t,r)) q = _
      rw [hq]
  have hY : (∑ i, d μ i (fun w => (A.slice t).ρ w * targetB μ (A.slice t) i w) p) =
    F.jointDivergence μ₀ (fun i w => A.ρ w * F.rawJointB μ₀ Λ J i w) (t,p) := by
    apply F.divergence_eq_joint μ₀ polarInterior_open hp
    · intro i
      exact hρ.mul (F.rawJointB_smoothOn μ₀ Λ J i)
    · intro i
      filter_upwards with q
      change A.ρ (t,q) * targetB μ (A.slice t) i q = _
      rw [F.rawJointB_eq μ₀ Λ J i t q]
  fin_cases k
  · change laplacian μ (A.slice t).ρ p + 2*targetPotential (A.slice t) p*(A.slice t).ρ p = _
    rw [hL]
    change laplacian μ (fun q => A.ρ (t,q)) p + _ = _
    rw [hlρ]
    rfl
  · change targetDivergence μ (A.slice t) p + (A.slice t).ρ p *
      (2*(∑ i, (targetB μ (A.slice t) i p)^2) + targetPotential (A.slice t) p) = _
    rw [hD,hL]
    simp_rw [hB]
    rfl
  · change (∑ i, d μ i (fun w => (A.slice t).ρ w * targetB μ (A.slice t) i w) p) -
      2*(A.slice t).ρ p*(∑ i, d μ i (A.slice t).p p * targetB μ (A.slice t) i p) = _
    rw [hY]
    simp_rw [hd,hB]
    rfl
  · change (laplacian μ (A.slice t).q p + (∑ i, (d μ i (A.slice t).p p)^2)) +
      ((∑ i, (targetB μ (A.slice t) i p)^2) + targetPotential (A.slice t) p) = _
    rw [hL]
    change (laplacian μ (fun q => A.q (t,q)) p + _) + _ = _
    rw [hlQ]
    simp_rw [hd,hB]
    rfl

/-- The actual joint raw residual has all derivatives at each interior
point, despite the parameter-dependent modulus. -/
theorem rawResidual_smoothAt (μ₀ Λ J : ℝ) (k : Fin 4) {t : ℝ} {p : OrbitPlane}
    (hp : p ∈ Exterior) : ContDiffAt ℝ ∞ (F.rawResidual μ₀ Λ J k) (t,p) := by
  have hz : (t,p) ∈ polarInterior := hp.2
  apply ((F.rawJointResidual_smoothOn μ₀ Λ J k).contDiffAt
    (polarInterior_open.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [polarInterior_open.mem_nhds hz] with z hz'
  rcases z with ⟨t,q⟩
  exact F.rawResidual_eq_joint μ₀ Λ J t hz' k

private theorem spatialDerivative_zero_of_vanishes {r : JointPoint → ℝ} {t : ℝ} {p : OrbitPlane}
    (hd : DifferentiableAt ℝ r (t,p)) (hzero : ∀ q ∈ Exterior, r (t,q) = 0)
    (hp : p ∈ Exterior) (v : OrbitPlane) : fderiv ℝ r (t,p) (0,v) = 0 := by
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  have E : (fun q => r (t,q)) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact hzero q hq
  have H : HasFDerivAt (fun q : OrbitPlane => r (t,q)) _ p :=
    hd.hasFDerivAt.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  have hF : fderiv ℝ (fun q => r (t,q)) p = 0 := by
    rw [E.fderiv_eq]
    simp
  have h := congrArg (fun L : OrbitPlane →L[ℝ] ℝ => L v) (H.fderiv.symm.trans hF)
  simpa using h

private theorem movingResidual_hasDerivAt (μ₀ Λ J : ℝ) (k : Fin 4)
    {t₀ : ℝ} {p : OrbitPlane} (hp : p ∈ Exterior) (hs : F.scale t₀ = 1)
    (hbase : ∀ q ∈ Exterior, TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t₀) q)
    (hraw : HasDerivAt (fun t => F.rawResidual μ₀ Λ J k (t,p)) 0 t₀) :
    HasDerivAt (fun t => F.rawResidual μ₀ Λ J k (F.movingCoordinate (t,p))) 0 t₀ := by
  let r := F.rawResidual μ₀ Λ J k
  have hd : DifferentiableAt ℝ r (t₀,p) :=
    (F.rawResidual_smoothAt μ₀ Λ J k hp).differentiableAt (by simp)
  have hzero : ∀ q ∈ Exterior, r (t₀,q) = 0 := by
    intro q hq
    change residualAt (μ₀/F.scale t₀) ((F.rawTarget Λ J).slice t₀) k q = 0
    rw [hs,div_one]
    exact residualAt_eq_zero μ₀ _ (hbase q hq) k
  have ht : fderiv ℝ r (t₀,p) (1,0) = 0 :=
    (jointSlice_time_rate hd).unique hraw
  let v : OrbitPlane := (deriv F.scale t₀ * p.1,0)
  have hv := spatialDerivative_zero_of_vanishes hd hzero hp v
  have hcurve : HasDerivAt (fun t => F.movingCoordinate (t,p)) (1,v) t₀ :=
    (hasDerivAt_id t₀).prodMk ((((F.scale_smooth.differentiable (by simp) t₀).hasDerivAt.mul_const p.1)).prodMk
      (hasDerivAt_const t₀ p.2))
  have hpoint : (t₀,p) = F.movingCoordinate (t₀,p) := by
    simp [movingCoordinate,hs]
  have H := hd.hasFDerivAt.comp_hasDerivAt_of_eq t₀ hcurve hpoint
  have hval : fderiv ℝ r (t₀,p) (1,v) = 0 := by
    rw [show ((1,v) : JointPoint) = (1,0)+(0,v) by ext <;> simp, map_add, ht,hv,add_zero]
  rw [hval] at H
  exact H

private theorem physicalResidual_hasDerivAt (μ₀ Λ J : ℝ) (k : Fin 4)
    {t₀ : ℝ} {p : OrbitPlane} (hp : p ∈ Exterior) (hs : F.scale t₀ = 1)
    (hbase : ∀ q ∈ Exterior, TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t₀) q)
    (hraw : HasDerivAt (fun t => F.rawResidual μ₀ Λ J k (t,p)) 0 t₀) :
    HasDerivAt (fun t => residualAt μ₀ ((F.physicalTarget Λ J).slice t) k p) 0 t₀ := by
  apply (F.movingResidual_hasDerivAt μ₀ Λ J k hp hs hbase hraw).congr_of_eventuallyEq
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  have hc : Continuous (fun t => spatialScale (F.scale t) p) := by
    simp_rw [spatialScale_apply]
    exact (F.scale_smooth.continuous.mul continuous_const).prodMk continuous_const
  have hz : spatialScale (F.scale t₀) p ∈ Exterior := by
    simpa [spatialScale_apply,hs] using hp
  filter_upwards [hc.continuousAt (ho.mem_nhds hz)] with t ht
  exact F.physicalResidual_eq_raw μ₀ Λ J t ht k

/-- A raw residual rate at fixed spatial coordinate gives the physical
kernel condition at the background. Only the background residuals
must vanish on the exterior; no nearby family is assumed on shell. -/
theorem physicalResidualRateZero_of_raw (μ₀ Λ J : ℝ)
    {t₀ : ℝ} {p : OrbitPlane} (hp : p ∈ Exterior) (hs : F.scale t₀ = 1)
    (hbase : ∀ q ∈ Exterior, TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t₀) q)
    (hraw : ∀ k : Fin 4, HasDerivAt (fun t => F.rawResidual μ₀ Λ J k (t,p)) 0 t₀) :
    (F.physicalTarget Λ J).TargetResidualRateZero μ₀ t₀ p := by
  unfold JointTarget.TargetResidualRateZero
  exact ⟨F.physicalResidual_hasDerivAt μ₀ Λ J 0 hp hs hbase (hraw 0),
    F.physicalResidual_hasDerivAt μ₀ Λ J 1 hp hs hbase (hraw 1),
    F.physicalResidual_hasDerivAt μ₀ Λ J 2 hp hs hbase (hraw 2),
    F.physicalResidual_hasDerivAt μ₀ Λ J 3 hp hs hbase (hraw 3)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
