/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceMeasure5
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public noncomputable section

open Filter Finset Function Matrix Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeContDiff_of_tsupport4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hu : IsOpen U) {f : Vec4→E} {n : ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hs : tsupport f⊆U) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈U
  · exact hf.contDiffAt (hu.mem_nhds hx)
  · have hn : x∉tsupport f := fun h=>hx (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

lemma nativeContinuous_of_tsupport4 {E : Type*} [NormedAddCommGroup E]
    {U : Set Vec4} (hu : IsOpen U) {f : Vec4→E}
    (hf : ContinuousOn f U) (hs : tsupport f⊆U) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x∈U
  · exact hf.continuousAt (hu.mem_nhds hx)
  · exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hs h)))

lemma nativeTsupport_of_zero_off4 {E F : Type*} [Zero E] [Zero F]
    {f : Vec4→E} {g : Vec4→F}
    (h : ∀ x∉tsupport f,g x=0) : tsupport g⊆tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  exact hx (h x hn)

lemma nativeCompactSupport_of_tsupport4 {E F : Type*} [Zero E] [Zero F]
    {f : Vec4→E} {g : Vec4→F} (hf : HasCompactSupport f) (h : tsupport g⊆tsupport f) :
    HasCompactSupport g :=
  hf.of_isClosed_subset isClosed_closure h

def nativeEulerDerivative4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : CompactT2HorizonShell3) (f : Vec4→E) (x : Vec4) : E :=
  fderiv ℝ f x (nativeEulerRadial4 S x)

lemma nativeEulerDerivative_zero_off4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : CompactT2HorizonShell3) {f : Vec4→E} {x : Vec4} (hx : x∉tsupport f) :
    nativeEulerDerivative4 S f x=0 := by
  unfold nativeEulerDerivative4
  rw [fderiv_of_notMem_tsupport ℝ hx,_root_.zero_apply]

lemma nativeEulerDerivative_continuousOn4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : CompactT2HorizonShell3) {f : Vec4→E} (hf : ContDiffOn ℝ 1 f (nativeSignedShell4 S)) :
    ContinuousOn (nativeEulerDerivative4 S f) (nativeSignedShell4 S) := by
  have h : ContDiffOn ℝ 0 (fderiv ℝ f) (nativeSignedShell4 S) := hf.fderiv_of_isOpen (nativeSignedShell_open4 S) (by simp)
  exact h.continuousOn.clm_apply
    ((S.smooth_r.smul S.contDiffOn_gradR4).continuousOn.mono fun _ h=>h.1)

/-- Local product rule for the genuine divergence-free Euler radial
field, with the positive logarithmic reference density. -/
lemma nativeLogDensity_radial_flux4 (S : CompactT2HorizonShell3) {p : Vec4→ℝ} {x : Vec4}
    (hx : x∈nativeSignedShell4 S) (hp : DifferentiableAt ℝ p x) :
    nativeDivergence4 (fun z=>nativeLogDensity4 S z • (p z • nativeEulerRadial4 S z)) x=
      nativeLogDensity4 S x*nativeEulerDerivative4 S p x := by
  have hD : ContDiffOn ℝ ∞ (nativeEulerRadial4 S) S.U_shell := S.smooth_r.smul S.contDiffOn_gradR4
  have hμ := ((nativeLogDensity_smooth4 S).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp)
  have hZ : DifferentiableAt ℝ (fun z=>nativeLogDensity4 S z • nativeEulerRadial4 S z) x :=
    hμ.smul ((hD.contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp))
  have he : (fun z=>nativeLogDensity4 S z • (p z • nativeEulerRadial4 S z))=
      fun z=>p z • (nativeLogDensity4 S z • nativeEulerRadial4 S z) := by
    funext z
    rw [smul_smul,smul_smul,mul_comm]
  rw [he,nativeDivergence_density_mul4 hp (fun i=> (proj4CLM i).differentiableAt.comp x hZ),
    nativeLogDensity_radial_div_zero4 S hx,mul_zero,add_zero,map_smul,smul_eq_mul]
  rfl

/-- Integrated transport estimate on the actual punctured shell,
using compact support strictly inside it. This is the multidimensional
version of the nonincreasing logarithmic-rate identity, without a
coordinate-axis boundary or an unproved adjoint-domain assertion. -/
theorem nativeEulerTransport_energy4
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : CompactT2HorizonShell3) (v : Vec4→E) (lam : Vec4→ℝ)
    (hv : ContDiffOn ℝ 1 v (nativeSignedShell4 S))
    (hl : ContDiffOn ℝ 1 lam (nativeSignedShell4 S))
    (hc : HasCompactSupport v) (hs : tsupport v⊆nativeSignedShell4 S)
    (hd : ∀ x∈nativeSignedShell4 S,nativeEulerDerivative4 S lam x≤0) :
    (∫ x,nativeLogDensity4 S x*(lam x)^2*‖v x‖^2)≤
      ∫ x,nativeLogDensity4 S x*‖nativeEulerDerivative4 S v x+lam x • v x‖^2 := by
  let U:=nativeSignedShell4 S
  let D := @nativeEulerDerivative4 E _ _ S
  let Dlam := @nativeEulerDerivative4 ℝ _ _ S
  let μ:=nativeLogDensity4 S
  let p:=fun x=>lam x*⟪v x,v x⟫_ℝ
  let F:=fun x=>p x • nativeEulerRadial4 S x
  let L:=fun x=>μ x*(lam x)^2*‖v x‖^2
  let R:=fun x=>μ x*‖D v x+lam x • v x‖^2
  let flux:=fun x=>nativeDivergence4 (fun z=>μ z • F z) x
  have hu:=nativeSignedShell_open4 S
  have hμ:=nativeLogDensity_smooth4 S
  have hD : ContDiffOn ℝ 1 (nativeEulerRadial4 S) U :=
    ((S.smooth_r.smul S.contDiffOn_gradR4).of_le (by simp : (1:ℕ∞)≤∞)).mono fun _ h=>h.1
  have hp : ContDiffOn ℝ 1 p U := hl.mul (hv.inner ℝ hv)
  have hF : ContDiffOn ℝ 1 F U := hp.smul hD
  have hFs : tsupport F⊆tsupport v := nativeTsupport_of_zero_off4 fun x hx=>by
    simp [F,p,image_eq_zero_of_notMem_tsupport hx]
  have hFc : HasCompactSupport F := nativeCompactSupport_of_tsupport4 hc hFs
  have hflux0 : ∫ x,flux x=0 := nativeLogDensity_integrated_flux4 S F hF hFc (hFs.trans hs)
  have hfluxDiff : ContDiff ℝ 1 (fun z=>μ z • F z) :=
    nativeContDiff_of_tsupport4 hu ((hμ.of_le (by simp : (1:ℕ∞)≤∞)).smul hF)
      ((tsupport_smul_subset_right μ F).trans (hFs.trans hs))
  have hfluxC : Continuous flux := by
    unfold flux nativeDivergence4
    apply continuous_finsetSum
    intro i _
    have h : ContDiff ℝ 0 (fderiv ℝ (fun z=>(μ z • F z) i)) :=
      ((proj4CLM i).contDiff.comp hfluxDiff).fderiv_right (by simp)
    exact h.continuous.clm_apply continuous_const
  have hfluxSup : tsupport flux⊆tsupport v := nativeTsupport_of_zero_off4 fun x hx=>by
    unfold flux nativeDivergence4
    apply Finset.sum_eq_zero
    intro i _
    have hnt : x∉tsupport (fun z=>(μ z • F z) i) := by
      intro h
      exact hx ((nativeTsupport_of_zero_off4 (f:=v) (g:=fun z=>(μ z • F z) i) fun z hz=>by
        have hfz := image_eq_zero_of_notMem_tsupport (fun hp=>hz (hFs hp))
        rw [hfz,smul_zero]; rfl) h)
    rw [fderiv_of_notMem_tsupport ℝ hnt,_root_.zero_apply]
  have hLc : Continuous L := nativeContinuous_of_tsupport4 hu
    ((hμ.continuousOn.mul (hl.continuousOn.pow 2)).mul (hv.continuousOn.norm.pow 2))
    ((nativeTsupport_of_zero_off4 (f:=v) (g:=L) fun x hx=>by simp [L,image_eq_zero_of_notMem_tsupport hx]).trans hs)
  have hRc : Continuous R := nativeContinuous_of_tsupport4 hu
    (hμ.continuousOn.mul (((nativeEulerDerivative_continuousOn4 S hv).add
      (hl.continuousOn.smul hv.continuousOn)).norm.pow 2))
    ((nativeTsupport_of_zero_off4 (f:=v) (g:=R) fun x hx=>by
      simp [R,D,nativeEulerDerivative_zero_off4 S hx,image_eq_zero_of_notMem_tsupport hx]).trans hs)
  have hLi : Integrable L := hLc.integrable_of_hasCompactSupport
    (nativeCompactSupport_of_tsupport4 hc (nativeTsupport_of_zero_off4 fun x hx=>by simp [L,image_eq_zero_of_notMem_tsupport hx]))
  have hRi : Integrable R := hRc.integrable_of_hasCompactSupport
    (nativeCompactSupport_of_tsupport4 hc (nativeTsupport_of_zero_off4 fun x hx=>by
      simp [R,D,nativeEulerDerivative_zero_off4 S hx,image_eq_zero_of_notMem_tsupport hx]))
  have hfi : Integrable flux := hfluxC.integrable_of_hasCompactSupport (nativeCompactSupport_of_tsupport4 hc hfluxSup)
  have hpoint (x : Vec4) : L x≤R x-flux x := by
    by_cases hx : x∈U
    · have hpx := (hp.contDiffAt (hu.mem_nhds hx)).differentiableAt (by norm_num)
      have hvx := (hv.contDiffAt (hu.mem_nhds hx)).differentiableAt (by norm_num)
      have hlx := (hl.contDiffAt (hu.mem_nhds hx)).differentiableAt (by norm_num)
      have he : flux x=μ x*(Dlam lam x*⟪v x,v x⟫_ℝ+2*lam x*⟪v x,D v x⟫_ℝ) := by
        unfold flux F
        rw [nativeLogDensity_radial_flux4 S hx hpx]
        congr 1
        unfold D Dlam p nativeEulerDerivative4
        have h := (hlx.hasFDerivAt.fun_mul (hvx.hasFDerivAt.inner ℝ hvx.hasFDerivAt)).fderiv
        rw [h]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply]
        rw [real_inner_comm ((fderiv ℝ v x) (nativeEulerRadial4 S x)) (v x)]
        ring
      have hP : 0≤μ x := (nativeLogDensity_pos4 S hx).le
      rw [he]
      unfold L R
      rw [←real_inner_self_eq_norm_sq (v x),←real_inner_self_eq_norm_sq (D v x+lam x • v x)]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      rw [real_inner_comm (D v x) (v x)]
      have h₁ : 0≤μ x*⟪D v x,D v x⟫_ℝ := mul_nonneg hP real_inner_self_nonneg
      have h₂ : μ x*(Dlam lam x*⟪v x,v x⟫_ℝ)≤0 := mul_nonpos_of_nonneg_of_nonpos hP
        (mul_nonpos_of_nonpos_of_nonneg (hd x hx) real_inner_self_nonneg)
      nlinarith only [h₁,h₂]
    · have hnt : x∉tsupport v := fun h=>hx (hs h)
      have hv0 := image_eq_zero_of_notMem_tsupport hnt
      have hflux := image_eq_zero_of_notMem_tsupport (fun h=>hnt (hfluxSup h))
      simp [L,R,D,nativeEulerDerivative_zero_off4 S hnt,hv0,hflux]
  have hI := integral_mono hLi (hRi.sub hfi) hpoint
  change (∫ x,L x)≤∫ x,R x-flux x at hI
  rw [integral_sub hRi hfi,hflux0,sub_zero] at hI
  exact hI

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
