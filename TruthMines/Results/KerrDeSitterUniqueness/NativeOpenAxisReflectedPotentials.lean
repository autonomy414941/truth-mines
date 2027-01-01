/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalizedWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
import Mathlib.Tactic

/-! # Actual Euclidean reflection across an open rotation axis

The physical open-axis chart has the true translated longitudinal
coordinate and the true signed normal coordinate. Both native
potentials extend smoothly and evenly across the chosen regular
edge; the actual Euclidean Laplacian of the square potential is
nonpositive there. No statement about enlarged seams or limits is
made here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology BigOperators Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The true orthogonal normal reflection, fixing the first coordinate. -/
def polarAffineLinear (flip : Bool) : E₂→L[ℝ]E₂ :=
  if flip then ContinuousLinearMap.id ℝ E₂ -
    (2:ℝ) • ((EuclideanSpace.proj (1:Fin 2)).smulRight (stdBasis 1))
  else ContinuousLinearMap.id ℝ E₂

def polarAffine (a b : ℝ) (flip : Bool) (z : E₂) : E₂ :=
  microscopicEuclidean (a,b)+polarAffineLinear flip z

theorem polarAffine_coords (a b : ℝ) (flip : Bool) (z : E₂) :
    (polarAffine a b flip z) 0=a+z 0 ∧
    (polarAffine a b flip z) 1=b+(if flip then -z 1 else z 1) := by
  cases flip <;> constructor <;> simp [polarAffine,polarAffineLinear,microscopicEuclidean,stdBasis]
  ring

theorem polarAffine_smooth (a b : ℝ) (flip : Bool) : ContDiff ℝ ∞ (polarAffine a b flip) :=
  contDiff_const.add (polarAffineLinear flip).contDiff

private theorem polarAffine_deriv (a b : ℝ) (flip : Bool) (z : E₂) :
    HasFDerivAt (polarAffine a b flip) (polarAffineLinear flip) z := by
  have h := (hasFDerivAt_const (microscopicEuclidean (a,b)) z).add (polarAffineLinear flip).hasFDerivAt
  convert h using 1
  · funext w
    rfl
  · rw [zero_add]

private def polarSign (flip : Bool) (i : Fin 2) : ℝ := if flip ∧ i=1 then -1 else 1

private theorem polarAffine_basis (flip : Bool) (i : Fin 2) :
    polarAffineLinear flip (stdBasis i)=polarSign flip i • stdBasis i := by
  ext j
  cases flip <;> fin_cases i <;> fin_cases j <;>
    norm_num [polarAffineLinear,polarSign,stdBasis]

private theorem polarAffine_partial (a b : ℝ) (flip : Bool) {f : E₂→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (polarAffine a b flip z)) (i : Fin 2) :
    partialDeriv i (f∘polarAffine a b flip) z=
      polarSign flip i*partialDeriv i f (polarAffine a b flip z) := by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.comp z (polarAffine_deriv a b flip z)).fderiv,
    ContinuousLinearMap.comp_apply,polarAffine_basis,map_smul,smul_eq_mul]

theorem polarAffine_gradSq (a b : ℝ) (flip : Bool) {f : E₂→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (polarAffine a b flip z)) :
    gradSq (f∘polarAffine a b flip) z=gradSq f (polarAffine a b flip z) := by
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  rw [polarAffine_partial a b flip hf i]
  cases flip <;> fin_cases i <;> simp [polarSign]

theorem polarAffine_fderiv_norm (a b : ℝ) (flip : Bool) {f : E₂→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (polarAffine a b flip z)) :
    ‖fderiv ℝ (f∘polarAffine a b flip) z‖=‖fderiv ℝ f (polarAffine a b flip z)‖ := by
  have h := polarAffine_gradSq a b flip hf
  rw [← LocalDisk.gradientMagnitude_sq_eq_gradSq,← LocalDisk.gradientMagnitude_sq_eq_gradSq] at h
  change ‖fderiv ℝ (f∘polarAffine a b flip) z‖^2=‖fderiv ℝ f (polarAffine a b flip z)‖^2 at h
  have hh := congrArg Real.sqrt h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hh

theorem polarAffine_laplacian (a b : ℝ) (flip : Bool) {f : E₂→ℝ} {z : E₂}
    (hf : ContDiffAt ℝ ∞ f (polarAffine a b flip z)) :
    Δ (f∘polarAffine a b flip) z=Δ f (polarAffine a b flip z) := by
  let H := polarAffine a b flip
  have hs : ContDiffAt ℝ ∞ (f∘H) z := hf.comp z (polarAffine_smooth a b flip).contDiffAt
  rw [euclidean_laplacian_eq_partial_sum hs,euclidean_laplacian_eq_partial_sum hf]
  apply Finset.sum_congr rfl
  intro i _
  have hf1 : ContDiffAt ℝ 1 f (H z) := hf.of_le (by simp)
  have hh : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 f (H w) :=
    (polarAffine_smooth a b flip).continuous.continuousAt.tendsto.eventually (hf1.eventually (by simp))
  have he : partialDeriv i (f∘H) =ᶠ[𝓝 z] fun w=>polarSign flip i*partialDeriv i f (H w) := by
    filter_upwards [hh] with w hw
    exact polarAffine_partial a b flip (hw.differentiableAt (by simp)) i
  have hd : ContDiffAt ℝ ∞ (partialDeriv i f) (H z) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  change fderiv ℝ (partialDeriv i (f∘H)) z (stdBasis i)=_
  rw [he.fderiv_eq]
  have hj := ((hd.comp z (polarAffine_smooth a b flip).contDiffAt).differentiableAt
    (by simp)).hasFDerivAt.const_mul (polarSign flip i)
  change fderiv ℝ (fun w=>polarSign flip i*(partialDeriv i f∘H) w) z (stdBasis i)=_
  rw [hj.fderiv]
  change polarSign flip i*partialDeriv i (partialDeriv i f∘H) z=_
  rw [polarAffine_partial a b flip (hd.differentiableAt (by simp)) i]
  cases flip <;> fin_cases i <;> simp [polarSign,partialDeriv]

def polarAffineEquiv (a b : ℝ) (flip : Bool) : E₂≃ᵐ E₂ :=
  { toEquiv := {
      toFun := polarAffine a b flip
      invFun := polarAffine (-a) (if flip then b else -b) flip
      left_inv := by
        intro z
        ext i
        have h := polarAffine_coords a b flip z
        have h' := polarAffine_coords (-a) (if flip then b else -b) flip (polarAffine a b flip z)
        fin_cases i <;> cases flip <;> simp_all
      right_inv := by
        intro z
        ext i
        have h := polarAffine_coords (-a) (if flip then b else -b) flip z
        have h' := polarAffine_coords a b flip (polarAffine (-a) (if flip then b else -b) flip z)
        fin_cases i <;> cases flip <;> simp_all }
    measurable_toFun := (polarAffine_smooth a b flip).continuous.measurable
    measurable_invFun := (polarAffine_smooth _ _ flip).continuous.measurable }

theorem polarAffine_preserving (a b : ℝ) (flip : Bool) :
    MeasurePreserving (polarAffine a b flip) volume volume := by
  let f : ℝ→ℝ := fun x=>a+x
  let g : ℝ→ℝ := fun y=>b+(if flip then -y else y)
  have hf : MeasurePreserving f volume volume := measurePreserving_add_left volume a
  have hg : MeasurePreserving g volume volume := by
    cases flip
    · exact measurePreserving_add_left volume b
    · exact (measurePreserving_add_left volume b).comp (Measure.measurePreserving_neg volume)
  have hfg : MeasurePreserving (Prod.map f g) (volume:Measure OrbitPlane) volume := by
    rw [Measure.volume_eq_prod]
    exact hf.prod hg
  have H := microscopicMeasureEquiv_preserving.comp (hfg.comp euclideanPlane_measurePreserving)
  convert H using 1
  funext z
  have h := polarAffine_coords a b flip z
  ext i
  fin_cases i <;> simpa [microscopicMeasureEquiv_apply,microscopicEuclidean,euclideanPlane_apply,
    f,g,stdBasis] using (by first | exact h.1 | exact h.2)

theorem polarAffine_preimage_integral (a b : ℝ) (flip : Bool) (f : E₂→ℝ) (D : Set E₂) :
    (∫ z in polarAffine a b flip ⁻¹' D,f (polarAffine a b flip z))=∫ z in D,f z := by
  have he : MeasurableEmbedding (polarAffine a b flip) := (polarAffineEquiv a b flip).measurableEmbedding
  rw [← he.setIntegral_map f D,(polarAffine_preserving a b flip).map_eq]

/-- The same physical scalar Laplacian formula at any actual smooth
point, not just points strictly off the axes. -/
theorem physicalTargetScalar_laplacian_at (S : Space) {f : OrbitPlane→ℝ} {z : E₂}
    (hf : ContDiffAt ℝ ∞ f (physicalTargetPoint S z)) :
    Δ (physicalTargetScalar S f) z=conformalLaplacian S.μ f (physicalTargetPoint S z) := by
  have hs := hf.comp z (physicalTargetPoint_smooth S).contDiffAt
  change ContDiffAt ℝ ∞ (physicalTargetScalar S f) z at hs
  rw [euclidean_laplacian_eq_partial_sum hs,laplacian_eq_dsum S.μ hf]
  apply Finset.sum_congr rfl
  intro i _
  have hf1 : ContDiffAt ℝ 1 f (physicalTargetPoint S z) := hf.of_le (by simp)
  have hh : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 f (physicalTargetPoint S w) :=
    (physicalTargetPoint_smooth S).continuous.continuousAt.tendsto.eventually (hf1.eventually (by simp))
  have he : partialDeriv i (physicalTargetScalar S f) =ᶠ[𝓝 z]
      physicalTargetScalar S (d S.μ i f) := by
    filter_upwards [hh] with w hw
    exact physicalTargetScalar_partial S (hw.differentiableAt (by simp)) i
  change fderiv ℝ (partialDeriv i (physicalTargetScalar S f)) z (stdBasis i)=_
  rw [he.fderiv_eq]
  exact physicalTargetScalar_partial S ((d_smoothAt S.μ i hf).differentiableAt (by simp)) i

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeOpenAxisAffine (north : Bool) (a : ℝ) : E₂→E₂ :=
  polarAffine a (if north then 0 else Real.pi) (!north)

def nativeOpenAxisChart (S : Space) (north : Bool) (a : ℝ) : E₂→OrbitPlane :=
  physicalTargetPoint S ∘ nativeOpenAxisAffine north a

def nativeOpenAxisReflectedSigma (S : Space) (north : Bool) (a : ℝ) : E₂→ℝ :=
  S.a ∘ nativeOpenAxisChart S north a

def nativeOpenAxisReflectedW (S : Space) (T : GlobalTwist S) (north : Bool) (a B : ℝ) : E₂→ℝ :=
  nativeAxisSquarePotential S T north (axisSquareEta B) ∘ nativeOpenAxisChart S north a

def nativeOpenAxisChartDomain (S : Space) (a δ : ℝ) : Set E₂ :=
  {z | 0<a+z 0 ∧ a+z 0<S.μ*Real.pi ∧ |z 1|<δ}

theorem nativeOpenAxisChart_coords (S : Space) (north : Bool) (a : ℝ) (z : E₂) :
    nativeOpenAxisChart S north a z=((a+z 0)/S.μ,if north then z 1 else Real.pi-z 1) := by
  have h := polarAffine_coords a (if north then 0 else Real.pi) (!north) z
  change ((nativeOpenAxisAffine north a z) 0/S.μ,(nativeOpenAxisAffine north a z) 1)=_
  unfold nativeOpenAxisAffine
  rw [h.1,h.2]
  cases north <;> simp [sub_eq_add_neg]

theorem nativeOpenAxisChart_smooth (S : Space) (north : Bool) (a : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisChart S north a) :=
  (physicalTargetPoint_smooth S).comp (polarAffine_smooth _ _ _)

theorem nativeOpenAxisChartDomain_open (S : Space) (a δ : ℝ) :
    IsOpen (nativeOpenAxisChartDomain S a δ) := by
  have h0 : Continuous (fun z:E₂=>a+z 0) :=
    continuous_const.add (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous
  have h1 : Continuous (fun z:E₂=>|z 1|) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.abs
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    (isOpen_lt h1 continuous_const))

theorem nativeOpenAxisReflectedSigma_smooth (S : Space) (north : Bool) (a : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisReflectedSigma S north a) :=
  S.a_smooth.comp (nativeOpenAxisChart_smooth S north a)

private theorem axis_native_even (S : Space) (north : Bool) (a : ℝ)
    (f : OrbitPlane→ℝ) (hf : ∀ x y, f (x,-y)=f (x,y) ∧ f (x,2*Real.pi-y)=f (x,y)) :
    f∘nativeOpenAxisChart S north a∘polarAffine 0 0 true=f∘nativeOpenAxisChart S north a := by
  funext z
  have h := polarAffine_coords 0 0 true z
  simp only [zero_add,ite_true] at h
  simp only [Function.comp_apply,nativeOpenAxisChart_coords,h.1,h.2]
  cases north
  · simp only [Bool.false_eq_true,ite_false]
    rw [show Real.pi- -z 1=2*Real.pi-(Real.pi-z 1) by ring]
    exact (hf _ _).2
  · simp only [ite_true]
    exact (hf _ _).1

theorem nativeOpenAxisReflectedSigma_even (S : Space) (north : Bool) (a : ℝ) :
    nativeOpenAxisReflectedSigma S north a∘polarAffine 0 0 true=nativeOpenAxisReflectedSigma S north a :=
  axis_native_even S north a S.a (fun x y=>(S.a_reflected x y).2.2)

theorem nativeOpenAxisReflectedW_even (S : Space) (T : GlobalTwist S) (north : Bool) (a B : ℝ) :
    nativeOpenAxisReflectedW S T north a B∘polarAffine 0 0 true=nativeOpenAxisReflectedW S T north a B :=
  axis_native_even S north a _ (nativeAxisSquarePotential_even S T north (axisSquareEta B))

private theorem nativeOpenAxisChartDomain_reflected (S : Space) (a δ : ℝ) {z : E₂}
    (hz : z∈nativeOpenAxisChartDomain S a δ) :
    polarAffine 0 0 true z∈nativeOpenAxisChartDomain S a δ := by
  have h := polarAffine_coords 0 0 true z
  simp only [zero_add,ite_true] at h
  change 0<a+(polarAffine 0 0 true z) 0 ∧
    a+(polarAffine 0 0 true z) 0<S.μ*Real.pi ∧ |(polarAffine 0 0 true z) 1|<δ
  rw [h.1,h.2,abs_neg]
  exact hz

private theorem nativeOpenAxisChart_potential_smoothAt (S : Space) (T : GlobalTwist S)
    (north : Bool) (a B : ℝ) {z : E₂}
    (hz : z∈nativeOpenAxisChartDomain S a Real.pi) :
    ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north (axisSquareEta B))
      (nativeOpenAxisChart S north a z) := by
  let p := nativeOpenAxisChart S north a z
  have hx : p.1∈Ioo (0:ℝ) Real.pi := by
    rw [show p.1=(a+z 0)/S.μ by rw [show p=nativeOpenAxisChart S north a z from rfl,nativeOpenAxisChart_coords]]
    exact ⟨div_pos hz.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hz.2.1])⟩
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (z 1)) (le_refl Real.pi) hz.2.2
  rw [Real.cos_pi,Real.cos_abs] at hc
  have hden : 1+relativeAxisSign north*Real.cos p.2≠0 := by
    rw [show p.2=(if north then z 1 else Real.pi-z 1) by rw [show p=nativeOpenAxisChart S north a z from rfl,nativeOpenAxisChart_coords]]
    cases north <;> simp [relativeAxisSign,Real.cos_pi_sub] <;> linarith
  have hu : 0<S.U p := mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S p)
  have hs := nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S p).ne' hden
  have ha : ContDiffAt ℝ ∞ (nativeAxisBasePotential S) p :=
    S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log hu.ne')
  exact (ha.sub ((contDiffAt_const.add (hs.pow 2)).log (by positivity))).sub
    (contDiffAt_const.mul (hs.pow 2))

theorem nativeOpenAxisReflectedW_smoothAt (S : Space) (T : GlobalTwist S) (north : Bool)
    (a B : ℝ) {z : E₂} (hz : z∈nativeOpenAxisChartDomain S a Real.pi) :
    ContDiffAt ℝ ∞ (nativeOpenAxisReflectedW S T north a B) z :=
  (nativeOpenAxisChart_potential_smoothAt S T north a B hz).comp z
    (nativeOpenAxisChart_smooth S north a).contDiffAt

theorem nativeOpenAxisReflected_sigma_gradient (S : Space) (north : Bool) (a : ℝ) (z : E₂) :
    ‖fderiv ℝ (nativeOpenAxisReflectedSigma S north a) z‖=
      nativeOpenAxisGradient S (nativeOpenAxisChart S north a z) := by
  let f := physicalTargetScalar S S.a
  have hf : ContDiff ℝ ∞ f := S.a_smooth.comp (physicalTargetPoint_smooth S)
  change ‖fderiv ℝ (f∘nativeOpenAxisAffine north a) z‖=
    nativeOpenAxisGradient S (physicalTargetPoint S (nativeOpenAxisAffine north a z))
  rw [nativeOpenAxisGradient_eq_physical_fderiv]
  unfold nativeOpenAxisAffine
  exact polarAffine_fderiv_norm a _ _ (hf.contDiffAt.differentiableAt (by simp))

theorem nativeOpenAxisReflected_W_laplacian (S : Space) (T : GlobalTwist S) (north : Bool)
    (a B : ℝ) {z : E₂} (hz : z∈nativeOpenAxisChartDomain S a Real.pi) :
    -Δ (nativeOpenAxisReflectedW S T north a B) z=
      nativeOpenAxisSquareDensity S T north B (nativeOpenAxisChart S north a z) := by
  let f := nativeAxisSquarePotential S T north (axisSquareEta B)
  have hf : ContDiffAt ℝ ∞ f (physicalTargetPoint S (nativeOpenAxisAffine north a z)) :=
    nativeOpenAxisChart_potential_smoothAt S T north a B hz
  have hP : ContDiffAt ℝ ∞ (physicalTargetScalar S f) (nativeOpenAxisAffine north a z) :=
    hf.comp (nativeOpenAxisAffine north a z) (physicalTargetPoint_smooth S).contDiffAt
  change -Δ (physicalTargetScalar S f∘nativeOpenAxisAffine north a) z=_
  unfold nativeOpenAxisAffine at hP hf ⊢
  rw [polarAffine_laplacian _ _ _ hP,physicalTargetScalar_laplacian_at S hf]
  rfl

theorem nativeOpenAxisReflected_gradient_even (S : Space) (north : Bool) (a : ℝ) (z : E₂) :
    ‖fderiv ℝ (nativeOpenAxisReflectedSigma S north a) (polarAffine 0 0 true z)‖ =
      ‖fderiv ℝ (nativeOpenAxisReflectedSigma S north a) z‖ := by
  have hf : ContDiffAt ℝ ∞ (nativeOpenAxisReflectedSigma S north a) (polarAffine 0 0 true z) :=
    (nativeOpenAxisReflectedSigma_smooth S north a).contDiffAt
  rw [← polarAffine_fderiv_norm 0 0 true (z:=z)
    (hf.differentiableAt (by simp)),nativeOpenAxisReflectedSigma_even]

theorem nativeOpenAxisReflected_laplacian_even (S : Space) (T : GlobalTwist S) (north : Bool)
    (a B : ℝ) {z : E₂} (hz : z∈nativeOpenAxisChartDomain S a Real.pi) :
    Δ (nativeOpenAxisReflectedW S T north a B) (polarAffine 0 0 true z) =
      Δ (nativeOpenAxisReflectedW S T north a B) z := by
  have hf := nativeOpenAxisReflectedW_smoothAt S T north a B
    (nativeOpenAxisChartDomain_reflected S a Real.pi hz)
  rw [← polarAffine_laplacian 0 0 true hf,nativeOpenAxisReflectedW_even]

private theorem nativeOpenAxisReflectedW_nonpos_positive (S : Space) (T : GlobalTwist S)
    (north : Bool) (a : ℝ) {δ B : ℝ} (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀ z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B)
    {z : E₂} (hz : z∈nativeOpenAxisChartDomain S a δ) (hy : 0<z 1) :
    Δ (nativeOpenAxisReflectedW S T north a B) z≤0 := by
  let p := nativeOpenAxisChart S north a z
  have hx : p.1∈Ioo (0:ℝ) Real.pi := by
    rw [show p.1=(a+z 0)/S.μ by rw [show p=nativeOpenAxisChart S north a z from rfl,nativeOpenAxisChart_coords]]
    exact ⟨div_pos hz.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hz.2.1])⟩
  have hy' : z 1<δ := (le_abs_self _).trans_lt hz.2.2
  have hep : p∈Exterior := by
    refine ⟨hx,?_⟩
    rw [show p.2=(if north then z 1 else Real.pi-z 1) by rw [show p=nativeOpenAxisChart S north a z from rfl,nativeOpenAxisChart_coords]]
    cases north <;> simp <;> constructor <;> linarith
  have hp : p∈relativeAxisCollar north δ := by
    refine ⟨Ioo_subset_Icc_self hx,?_⟩
    rw [show p.2=(if north then z 1 else Real.pi-z 1) by rw [show p=nativeOpenAxisChart S north a z from rfl,nativeOpenAxisChart_coords]]
    cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] <;> constructor <;> linarith
  have hco := nativeAxisSquare_coercive S T north hB hep (htwist p hp)
  have hq : 0≤2*targetPotential (actualTargetBackground S T) p := by
    unfold targetPotential
    exact mul_nonneg (by norm_num) (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
  have hE : 0≤2*targetPotential (actualTargetBackground S T) p+
      (∑ i : Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑ i : Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)+
      (∑ i : Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2) := by positivity
  have hn : 0≤nativeOpenAxisSquareDensity S T north B p :=
    (mul_nonneg (div_nonneg (axisSquareEta_pos B).le (by norm_num)) hE).trans hco.1
  rw [← nativeOpenAxisReflected_W_laplacian S T north a B ⟨hz.1,hz.2.1,hz.2.2.trans hδπ⟩] at hn
  linarith

private theorem nativeOpenAxisReflected_laplacian_continuousAt (S : Space) (T : GlobalTwist S)
    (north : Bool) (a B : ℝ) {z : E₂} (hz : z∈nativeOpenAxisChartDomain S a Real.pi) :
    ContinuousAt (Laplacian.laplacian (nativeOpenAxisReflectedW S T north a B)) z := by
  let W := nativeOpenAxisReflectedW S T north a B
  have hE : Laplacian.laplacian W =ᶠ[𝓝 z]
      fun w=>partialDeriv 0 (partialDeriv 0 W) w+partialDeriv 1 (partialDeriv 1 W) w := by
    filter_upwards [(nativeOpenAxisChartDomain_open S a Real.pi).mem_nhds hz] with w hw
    simpa only [Fin.sum_univ_two] using
      euclidean_laplacian_eq_partial_sum (nativeOpenAxisReflectedW_smoothAt S T north a B hw)
  have h := nativeOpenAxisReflectedW_smoothAt S T north a B hz
  have hder (i : Fin 2) {f : E₂→ℝ} (hf : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ (partialDeriv i f) z :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact ((hder 0 (hder 0 h)).continuousAt.add (hder 1 (hder 1 h)).continuousAt).congr hE.symm

/-- The actual signed normal chart is superharmonic throughout the
regular reflected open-axis strip, including its central edge.
The edge follows by continuity from the true positive-side equation. -/
theorem nativeOpenAxisReflectedW_superharmonic (S : Space) (T : GlobalTwist S) (north : Bool)
    (a : ℝ) {δ B : ℝ} (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀ z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B)
    {z : E₂} (hz : z∈nativeOpenAxisChartDomain S a δ) :
    Δ (nativeOpenAxisReflectedW S T north a B) z≤0 := by
  by_cases hy : 0<z 1
  · exact nativeOpenAxisReflectedW_nonpos_positive S T north a hδπ hB htwist hz hy
  by_cases hn : z 1<0
  · have hz' := nativeOpenAxisChartDomain_reflected S a δ hz
    have hp : 0<(polarAffine 0 0 true z) 1 := by
      rw [(polarAffine_coords 0 0 true z).2]
      simpa using neg_pos.mpr hn
    have H := nativeOpenAxisReflectedW_nonpos_positive S T north a hδπ hB htwist hz' hp
    rwa [nativeOpenAxisReflected_laplacian_even S T north a B ⟨hz.1,hz.2.1,hz.2.2.trans hδπ⟩] at H
  have hzero : z 1=0 := le_antisymm (le_of_not_gt hy) (le_of_not_gt hn)
  let W := nativeOpenAxisReflectedW S T north a B
  let q (t : ℝ) := z+t•stdBasis 1
  have hq : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have hq0 : q 0=z := by simp [q]
  have ht : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 z) := by
    rw [← hq0]
    exact hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc := nativeOpenAxisReflected_laplacian_continuousAt S T north a B
    ⟨hz.1,hz.2.1,hz.2.2.trans hδπ⟩
  apply le_of_tendsto (hc.tendsto.comp ht)
  filter_upwards [ht.eventually ((nativeOpenAxisChartDomain_open S a δ).mem_nhds hz),
    (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with t hqt htpos
  have hpos : 0<(q t) 1 := by simpa [q,stdBasis,hzero] using htpos
  exact nativeOpenAxisReflectedW_nonpos_positive S T north a hδπ hB htwist hqt hpos

/-- The positive half of an actual translated axis window is exactly
the affine preimage of the previously used physical rectangle. -/
theorem nativeOpenAxisHalfWindow_preimage (S : Space) (north : Bool) (c δ a b : ℝ) :
    nativeOpenAxisAffine north c ⁻¹'
      (physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ a b)=
      euclideanPlane ⁻¹' (Icc (a-c) (b-c) ×ˢ Icc 0 δ) := by
  ext z
  change nativeOpenAxisChart S north c z∈nativeOpenAxisWindow S north δ a b ↔
    (a-c≤z 0 ∧ z 0≤b-c) ∧ (0≤z 1 ∧ z 1≤δ)
  rw [nativeOpenAxisChart_coords]
  change (a/S.μ≤(c+z 0)/S.μ ∧ (c+z 0)/S.μ≤b/S.μ) ∧
    (if north then z 1 else Real.pi-z 1)∈
      Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ) ↔ _
  rw [div_le_div_iff_of_pos_right S.μ_pos,div_le_div_iff_of_pos_right S.μ_pos]
  cases north
  · change (a≤c+z 0 ∧ c+z 0≤b) ∧ (Real.pi-δ≤Real.pi-z 1 ∧ Real.pi-z 1≤Real.pi) ↔ _
    constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  · change (a≤c+z 0 ∧ c+z 0≤b) ∧ (0≤z 1 ∧ z 1≤δ) ↔ _
    constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h3⟩

/-- Exact normalization for the actual positive half-chart, now stated
in terms of its genuine Euclidean derivative norm and negative
Laplacian. The affine change preserves both integrals and integrability. -/
theorem nativeOpenAxis_reflected_halfWindow_bound (S : Space) (T : GlobalTwist S)
    (north : Bool) (c : ℝ) {r0 δ B d : ℝ}
    (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2) (hry : r0≤Real.pi/2)
    (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d)
    (htwist : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {a b : ℝ} (ha : d≤a) (hab : a≤b) (hb : b≤S.μ*Real.pi-d) :
    let M := nativePolarNormalization S T r0 δ B d
    let Q := euclideanPlane ⁻¹' (Icc (a-c) (b-c) ×ˢ Icc 0 δ)
    let G := fun z=>‖fderiv ℝ (nativeOpenAxisReflectedSigma S north c) z‖
    let H := fun z=> -Δ (nativeOpenAxisReflectedW S T north c B) z
    0<M ∧ IntegrableOn G Q volume ∧ IntegrableOn H Q volume ∧
    (∫ z in Q,G z)+(∫ z in Q,H z)≤((⌈b-a⌉₊:ℝ)+1)*M := by
  let K := nativeOpenAxisWindow S north δ a b
  let P := physicalTargetPoint S ⁻¹' K
  let Q := euclideanPlane ⁻¹' (Icc (a-c) (b-c) ×ˢ Icc 0 δ)
  let F := nativeOpenAxisAffine north c
  let G := fun z:E₂=>‖fderiv ℝ (nativeOpenAxisReflectedSigma S north c) z‖
  let H := fun z:E₂=> -Δ (nativeOpenAxisReflectedW S T north c B) z
  have hpre : F ⁻¹' P=Q := nativeOpenAxisHalfWindow_preimage S north c δ a b
  have hQ : MeasurableSet Q :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage euclideanPlane.continuous.measurable
  have hmp : MeasurePreserving F volume volume := polarAffine_preserving _ _ _
  have he : MeasurableEmbedding F := (polarAffineEquiv _ _ _).measurableEmbedding
  have hdom (z : E₂) (hz : z∈Q) : z∈nativeOpenAxisChartDomain S c Real.pi := by
    change (a-c≤z 0 ∧ z 0≤b-c) ∧ (0≤z 1 ∧ z 1≤δ) at hz
    exact ⟨by linarith [hz.1.1],by linarith [hz.1.2],by rw [abs_of_nonneg hz.2.1]; exact hz.2.2.trans_lt hδπ⟩
  obtain ⟨hM,hIG,hIH,_,_,hsum,_⟩ := nativeOpenAxis_normalization_window_bound S T north
    hr hrx hry hrδ hδ hδπ hB hd htwist ha hab hb
  let G' := fun z:E₂=>nativeOpenAxisGradient S (physicalTargetPoint S z)
  let H' := fun z:E₂=>nativeOpenAxisSquareDensity S T north B (physicalTargetPoint S z)
  have hG : EqOn (G'∘F) G Q := fun z _=>(nativeOpenAxisReflected_sigma_gradient S north c z).symm
  have hH : EqOn (H'∘F) H Q := fun z hz=>(nativeOpenAxisReflected_W_laplacian S T north c B (hdom z hz)).symm
  have hIGQ : IntegrableOn (G'∘F) Q volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage he).mpr hIG
  have hIHQ : IntegrableOn (H'∘F) Q volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage he).mpr hIH
  have hGe : (∫ z in Q,G z)=∫ z in P,G' z := by
    rw [← setIntegral_congr_fun hQ hG,← hpre]
    exact polarAffine_preimage_integral _ _ _ G' P
  have hHe : (∫ z in Q,H z)=∫ z in P,H' z := by
    rw [← setIntegral_congr_fun hQ hH,← hpre]
    exact polarAffine_preimage_integral _ _ _ H' P
  refine ⟨hM,hIGQ.congr_fun hG hQ,hIHQ.congr_fun hH hQ,?_⟩
  change (∫ z in Q,G z)+(∫ z in Q,H z)≤_
  rw [hGe,hHe]
  exact hsum

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
