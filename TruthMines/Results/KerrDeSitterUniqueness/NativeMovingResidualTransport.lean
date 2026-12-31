/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeJointRegularFamily
import Mathlib.Tactic

/-! # Off-shell moving-coordinate transport of the four target residuals

At fixed family parameter the physical map is the horizontal dilation
`(x,y) ↦ (scale(t) x,y)`. Its derivative sends the physical
`μ₀⁻¹ ∂x` exactly to the raw `(μ₀ / scale(t))⁻¹ ∂x`, and
fixes the angular direction. The residuals themselves (not just
their zero sets) therefore pull back without any on-shell assumption.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Pointwise residual of each of the four target equations, in the
order ρ, p, twist, q. -/
def residualAt (μ : ℝ) (A : TargetBackground) (k : Fin 4) (p : OrbitPlane) : ℝ :=
  ![laplacian μ A.ρ p + 2 * targetPotential A p * A.ρ p,
    targetDivergence μ A p + A.ρ p * (2 * (∑ i, (targetB μ A i p)^2) + targetPotential A p),
    (∑ i, d μ i (fun q => A.ρ q * targetB μ A i q) p) -
      2 * A.ρ p * (∑ i, d μ i A.p p * targetB μ A i p),
    (laplacian μ A.q p + (∑ i, (d μ i A.p p)^2)) +
      ((∑ i, (targetB μ A i p)^2) + targetPotential A p)] k

theorem residualAt_eq_zero (μ : ℝ) (A : TargetBackground) {p : OrbitPlane}
    (h : TargetEquationsAt μ A p) (k : Fin 4) : residualAt μ A k p = 0 := by
  fin_cases k
  · exact h.1
  · change targetDivergence μ A p + _ = 0
    linarith only [h.2.1]
  · exact sub_eq_zero.mpr h.2.2.1
  · change (laplacian μ A.q p + (∑ i, (d μ i A.p p)^2)) +
      ((∑ i, (targetB μ A i p)^2) + targetPotential A p) = 0
    have H := h.2.2.2
    simp only [Fin.sum_univ_two] at H ⊢
    linarith

/-- Horizontal dilation at a fixed parameter. -/
def spatialScale (s : ℝ) : OrbitPlane →L[ℝ] OrbitPlane :=
  (s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem spatialScale_apply (s : ℝ) (p : OrbitPlane) : spatialScale s p = (s*p.1,p.2) := by
  simp [spatialScale]

private def scaledTarget (s : ℝ) (A : TargetBackground) : TargetBackground where
  ρ := A.ρ ∘ spatialScale s
  p := A.p ∘ spatialScale s
  q := A.q ∘ spatialScale s
  Y := A.Y ∘ spatialScale s
  Λ := A.Λ

private theorem d_scale_pull (μ s : ℝ) (i : Fin 2) {f : OrbitPlane → ℝ}
    {p : OrbitPlane} (hf : DifferentiableAt ℝ f (spatialScale s p)) :
    d μ i (f ∘ spatialScale s) p = d (μ/s) i f (spatialScale s p) := by
  have H := hf.hasFDerivAt.comp p (spatialScale s).hasFDerivAt
  unfold d directional
  rw [H.fderiv]
  fin_cases i
  · simp only [ContinuousLinearMap.comp_apply, spatialScale_apply, Fin.isValue]
    congr 1
    exact Prod.ext (by simp [div_eq_mul_inv]) rfl
  · simp [spatialScale_apply]

private theorem d_scale_pull_eventually (μ s : ℝ) (i : Fin 2)
    {U : Set OrbitPlane} (ho : IsOpen U) {f : OrbitPlane → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {p : OrbitPlane} (hp : spatialScale s p ∈ U) :
    d μ i (f ∘ spatialScale s) =ᶠ[𝓝 p] d (μ/s) i f ∘ spatialScale s := by
  filter_upwards [(spatialScale s).continuous.continuousAt (ho.mem_nhds hp)] with q hq
  exact d_scale_pull μ s i ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))

private theorem divergence_scale_pull (μ s : ℝ)
    {G H : Fin 2 → OrbitPlane → ℝ} {p : OrbitPlane}
    (hs : ∀ i, ContDiffAt ℝ ∞ (H i) (spatialScale s p))
    (he : ∀ i, G i =ᶠ[𝓝 p] H i ∘ spatialScale s) :
    divergence μ G p = divergence (μ/s) H (spatialScale s p) := by
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  rw [d_local_eq μ i (he i)]
  exact d_scale_pull μ s i ((hs i).differentiableAt (by simp))

private theorem laplacian_scale_pull (μ s : ℝ)
    {U : Set OrbitPlane} (ho : IsOpen U) {f : OrbitPlane → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {p : OrbitPlane} (hp : spatialScale s p ∈ U) :
    laplacian μ (f ∘ spatialScale s) p = laplacian (μ/s) f (spatialScale s p) := by
  unfold laplacian
  exact divergence_scale_pull μ s
    (fun i => d_smoothAt (μ/s) i (hf.contDiffAt (ho.mem_nhds hp)))
    (fun i => d_scale_pull_eventually μ s i ho hf hp)

private theorem scaledTarget_potential (s : ℝ) (A : TargetBackground) (p : OrbitPlane) :
    targetPotential (scaledTarget s A) p = targetPotential A (spatialScale s p) := rfl

private theorem scaledTarget_B (μ s : ℝ) (A : TargetBackground) (i : Fin 2)
    {p : OrbitPlane} (hY : DifferentiableAt ℝ A.Y (spatialScale s p)) :
    targetB μ (scaledTarget s A) i p = targetB (μ/s) A i (spatialScale s p) := by
  unfold targetB scaledTarget
  rw [d_scale_pull μ s i hY]
  rfl

private theorem scaledTarget_B_eventually (μ s : ℝ) (A : TargetBackground) (i : Fin 2)
    {U : Set OrbitPlane} (ho : IsOpen U) (hY : ContDiffOn ℝ ∞ A.Y U)
    {p : OrbitPlane} (hp : spatialScale s p ∈ U) :
    targetB μ (scaledTarget s A) i =ᶠ[𝓝 p] targetB (μ/s) A i ∘ spatialScale s := by
  filter_upwards [(spatialScale s).continuous.continuousAt (ho.mem_nhds hp)] with q hq
  exact scaledTarget_B μ s A i ((hY.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))

private theorem residual_scale_pull (μ s : ℝ) (A : TargetBackground)
    {U : Set OrbitPlane} (ho : IsOpen U) (hρ : ContDiffOn ℝ ∞ A.ρ U)
    (hP : ContDiffOn ℝ ∞ A.p U) (hQ : ContDiffOn ℝ ∞ A.q U)
    (hY : ContDiffOn ℝ ∞ A.Y U) {p : OrbitPlane} (hp : spatialScale s p ∈ U) (k : Fin 4) :
    residualAt μ (scaledTarget s A) k p = residualAt (μ/s) A k (spatialScale s p) := by
  let q := spatialScale s p
  have hρ₀ := hρ.contDiffAt (ho.mem_nhds hp)
  have hp₀ := hP.contDiffAt (ho.mem_nhds hp)
  have hY₀ := hY.contDiffAt (ho.mem_nhds hp)
  have hL := scaledTarget_potential s A p
  have hB (i : Fin 2) := scaledTarget_B μ s A i (hY₀.differentiableAt (by simp))
  have hd (i : Fin 2) : d μ i (scaledTarget s A).p p = d (μ/s) i A.p q :=
    d_scale_pull μ s i (hp₀.differentiableAt (by simp))
  have hlρ : laplacian μ (scaledTarget s A).ρ p = laplacian (μ/s) A.ρ q :=
    laplacian_scale_pull μ s ho hρ hp
  have hlQ : laplacian μ (scaledTarget s A).q p = laplacian (μ/s) A.q q :=
    laplacian_scale_pull μ s ho hQ hp
  have hD : targetDivergence μ (scaledTarget s A) p = targetDivergence (μ/s) A q := by
    unfold targetDivergence
    apply divergence_scale_pull μ s
    · intro i
      exact hρ₀.mul (d_smoothAt (μ/s) i hp₀)
    · intro i
      filter_upwards [d_scale_pull_eventually μ s i ho hP hp] with w hw
      change A.ρ (spatialScale s w) * d μ i (A.p ∘ spatialScale s) w = _
      rw [hw]
      rfl
  have hYdiv : (∑ i, d μ i (fun w => (scaledTarget s A).ρ w *
      targetB μ (scaledTarget s A) i w) p) =
      ∑ i, d (μ/s) i (fun w => A.ρ w * targetB (μ/s) A i w) q := by
    apply divergence_scale_pull μ s
    · intro i
      exact hρ₀.mul (targetB_smoothAt (μ/s) A i hp₀ hY₀)
    · intro i
      filter_upwards [scaledTarget_B_eventually μ s A i ho hY hp] with w hw
      change A.ρ (spatialScale s w) * targetB μ (scaledTarget s A) i w = _
      rw [hw]
      rfl
  fin_cases k
  · change laplacian μ (scaledTarget s A).ρ p+2*targetPotential (scaledTarget s A) p*
      (scaledTarget s A).ρ p = _
    rw [hlρ,hL]
    rfl
  · change targetDivergence μ (scaledTarget s A) p + (scaledTarget s A).ρ p *
      (2 * (∑ i, (targetB μ (scaledTarget s A) i p)^2) + targetPotential (scaledTarget s A) p) = _
    rw [hD,hL]
    simp_rw [hB]
    rfl
  · change (∑ i, d μ i (fun w => (scaledTarget s A).ρ w *
        targetB μ (scaledTarget s A) i w) p) -
      2 * (scaledTarget s A).ρ p * (∑ i, d μ i (scaledTarget s A).p p *
        targetB μ (scaledTarget s A) i p) = _
    rw [hYdiv]
    simp_rw [hd,hB]
    rfl
  · change (laplacian μ (scaledTarget s A).q p +
      (∑ i, (d μ i (scaledTarget s A).p p)^2)) +
      ((∑ i, (targetB μ (scaledTarget s A) i p)^2) + targetPotential (scaledTarget s A) p) = _
    rw [hlQ,hL]
    simp_rw [hd,hB]
    rfl

namespace JointRegularFamily

variable (F : JointRegularFamily)

/-- The actual family before horizontal coordinate dilation. -/
def rawTarget (Λ J : ℝ) : JointTarget where
  ρ := fun z => Real.sin z.2.2 * (Real.sin z.2.1 * Real.exp (F.r z))
  p := fun z => Real.log (Real.sin z.2.2) + F.a z
  q := fun z => Real.log (Real.sin z.2.2) + F.a z + F.b z
  Y := fun z => referenceTwist J z.2 + Real.sin z.2.2 ^ 4 * F.W z
  Λ := Λ

theorem rawRho_smooth (Λ J : ℝ) : ContDiff ℝ ∞ (F.rawTarget Λ J).ρ :=
  (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).mul
    ((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (Real.contDiff_exp.comp F.r_smooth))

theorem rawTwist_smooth (Λ J : ℝ) : ContDiff ℝ ∞ (F.rawTarget Λ J).Y :=
  ((referenceTwist_smooth J).comp contDiff_snd).add
    (((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).pow 4).mul F.W_smooth)

theorem rawP_smoothOn (Λ J : ℝ) : ContDiffOn ℝ ∞ (F.rawTarget Λ J).p polarInterior := by
  apply ContDiffOn.add _ F.a_smooth.contDiffOn
  apply ContDiffOn.log (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  intro z hz
  exact (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'

theorem rawQ_smoothOn (Λ J : ℝ) : ContDiffOn ℝ ∞ (F.rawTarget Λ J).q polarInterior :=
  (F.rawP_smoothOn Λ J).add F.b_smooth.contDiffOn

private theorem physical_slice_eq (Λ J t : ℝ) :
    (F.physicalTarget Λ J).slice t = scaledTarget (F.scale t) ((F.rawTarget Λ J).slice t) := by
  unfold JointTarget.slice physicalTarget scaledTarget rawTarget
  congr 1

/-- Actual raw residual, at the moving value of the physical modulus. -/
def rawResidual (μ₀ Λ J : ℝ) (k : Fin 4) (z : JointPoint) : ℝ :=
  residualAt (μ₀ / F.scale z.1) ((F.rawTarget Λ J).slice z.1) k z.2

theorem physicalResidual_eq_raw (μ₀ Λ J t : ℝ) {p : OrbitPlane}
    (hp : spatialScale (F.scale t) p ∈ Exterior) (k : Fin 4) :
    residualAt μ₀ ((F.physicalTarget Λ J).slice t) k p =
      F.rawResidual μ₀ Λ J k (F.movingCoordinate (t,p)) := by
  rw [F.physical_slice_eq Λ J t]
  have ho : IsOpen (Ioo (0:ℝ) Real.pi ×ˢ Ioo (0:ℝ) Real.pi) := isOpen_Ioo.prod isOpen_Ioo
  let U : Set OrbitPlane := Exterior
  have hsρ : ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).ρ U :=
    ((F.rawRho_smooth Λ J).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hsY : ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).Y U :=
    ((F.rawTwist_smooth Λ J).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hsP : ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).p U := by
    apply (F.rawP_smoothOn Λ J).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    intro q hq
    exact hq.2
  have hsQ : ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).q U := by
    apply (F.rawQ_smoothOn Λ J).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    intro q hq
    exact hq.2
  rw [residual_scale_pull μ₀ (F.scale t) _ ho hsρ hsP hsQ hsY hp k]
  simp [rawResidual,movingCoordinate,spatialScale_apply]

end JointRegularFamily
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
