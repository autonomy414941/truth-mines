/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
public import TruthMines.Core.Analysis.CompactTests
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Interior density cutoff estimate on the actual logarithmic cylinder

Use compact tests for the flux phi² grad(log R), which are globally
C¹ because their support is a compact subset of the true open
interior. The estimate is (2.2) with the physical flat cylinder
derivatives; no singular boundary integration is involved.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem compact_local_product {Ω:Set OrbitPlane}(hΩ:IsOpen Ω)
    {φ g:OrbitPlane→ℝ}{k:ℕ∞ω}(hφ:ContDiff ℝ k φ)(hsub:tsupport φ⊆Ω)
    (hg:ContDiffOn ℝ k g Ω):
    ContDiff ℝ k (fun z=>φ z*g z):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z∈Ω
  · exact hφ.contDiffAt.mul (hg.contDiffAt (hΩ.mem_nhds hz))
  · have H:φ=ᶠ[𝓝 z] (fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hz (hsub h))
    have E:(fun w=>φ w*g w)=ᶠ[𝓝 z](fun _=>0):=H.mono fun w hw=>by change φ w*g w=0;rw [hw];simp
    exact contDiffAt_const.congr_of_eventuallyEq E

private theorem compact_pow2 {φ:OrbitPlane→ℝ}(hc:HasCompactSupport φ):
    HasCompactSupport (fun w=>φ w^2):=by
  simp only [pow_two]
  exact hc.mul_right (f':=φ)

private theorem compact_pow2_sub {φ:OrbitPlane→ℝ}{Ω:Set OrbitPlane}(hsub:tsupport φ⊆Ω):
    tsupport (fun w=>φ w^2)⊆Ω:=by
  simp only [pow_two]
  exact tsupport_mul_subset_left.trans hsub

private theorem orbD_locally_smooth {f:OrbitPlane→ℝ}{Ω:Set OrbitPlane}
    (hΩ:IsOpen Ω)(hf:ContDiffOn ℝ ∞ f Ω)(i:Fin 2):
    ContDiffOn ℝ ∞ (orbD i f) Ω:=by
  intro z hz
  exact (((hf.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem flat_dot_eq (f g:OrbitPlane→ℝ)(z:OrbitPlane):
    conformalDot 1 f g z=orbD 0 f z*orbD 0 g z+orbD 1 f z*orbD 1 g z:=by
  change (1:ℝ)⁻¹^2*(orbD 0 f z*orbD 0 g z)+orbD 1 f z*orbD 1 g z=_
  norm_num

/-- Standard interior logarithmic-density Caccioppoli test, with
actual compactly supported fluxes and whole-plane integrals. -/
theorem logDensity_cutoff_energy {Ω:Set OrbitPlane}(hΩ:IsOpen Ω)
    {f Q φ:OrbitPlane→ℝ}(hf:ContDiffOn ℝ ∞ f Ω)(hQ:ContinuousOn Q Ω)
    (hEq:∀z∈Ω,-conformalLaplacian 1 f z=Q z+conformalDot 1 f f z)
    (hφ:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ)(hsub:tsupport φ⊆Ω):
    (∫z,φ z^2*(Q z+1/2*conformalDot 1 f f z))≤2*(∫z,conformalDot 1 φ φ z):=by
  let F:=fun i:Fin 2=>fun z=>φ z^2*orbD i f z
  let L:=fun z=>φ z^2*(Q z+1/2*conformalDot 1 f f z)
  let E:=fun z=>conformalDot 1 φ φ z
  have φ2:HasCompactSupport (fun z=>φ z^2):=compact_pow2 hc
  have φ2sub:tsupport (fun z=>φ z^2)⊆Ω:=compact_pow2_sub hsub
  have Ftest(i:Fin 2):IsC1TestOn Ω (F i):=by
    have C:ContDiff ℝ ∞ (F i):=compact_local_product hΩ (hφ.pow 2) φ2sub (orbD_locally_smooth hΩ hf i)
    exact ⟨C.of_le (by simp),φ2.mul_right,tsupport_mul_subset_left.trans φ2sub⟩
  have Fint(i:Fin 2):Integrable (orbD i (F i)) volume:=(Ftest i).integrable_fderiv (planarBasis i)
  have Fzero(i:Fin 2):(∫z,orbD i (F i) z)=0:=by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Ftest i).integral_fderiv_eq_zero (μ:=(volume:Measure ℝ).prod volume) (planarBasis i)
  have hφtest:IsC1TestOn Ω φ:=⟨hφ.of_le (by simp),hc,hsub⟩
  have EI:Integrable E volume:=by
    have I(i:Fin 2):Integrable (fun z=>(orbD i φ z)^2) volume:=
      hφtest.integrable_fderiv_sq (planarBasis i)
    have E':E=fun z=>(orbD 0 φ z)^2+(orbD 1 φ z)^2:=by funext z;rw [show E z=conformalDot 1 φ φ z by rfl,flat_dot_eq];ring
    rw [E']
    exact (I 0).add (I 1)
  have LI:Integrable L volume:=by
    have H:ContinuousOn (fun z=>Q z+1/2*conformalDot 1 f f z) Ω:=by
      have F'(i:Fin 2):ContinuousOn (orbD i f) Ω:=(orbD_locally_smooth hΩ hf i).continuousOn
      have E':(fun z=>conformalDot 1 f f z)=fun z=>(orbD 0 f z)^2+(orbD 1 f z)^2:=by
        funext z
        rw [flat_dot_eq]
        ring
      change ContinuousOn (fun z=>Q z+1/2*(fun w=>conformalDot 1 f f w) z) Ω
      rw [E']
      exact hQ.add (continuousOn_const.mul (((F' 0).pow 2).add ((F' 1).pow 2)))
    have C:ContDiff ℝ 0 L:=compact_local_product hΩ ((hφ.pow 2).of_le (by simp)) φ2sub (contDiffOn_zero.mpr H)
    exact C.continuous.integrable_of_hasCompactSupport φ2.mul_right
  have lePoint(z:OrbitPlane):L z≤2*E z-(orbD 0 (F 0) z+orbD 1 (F 1) z):=by
    by_cases hz:z∈Ω
    · have fs:=hf.contDiffAt (hΩ.mem_nhds hz)
      have D(i:Fin 2):orbD i (F i) z=2*φ z*orbD i φ z*orbD i f z+φ z^2*orbD i (orbD i f) z:=by
        have fd:ContDiffAt ℝ ∞ (orbD i f) z:=(orbD_locally_smooth hΩ hf i).contDiffAt (hΩ.mem_nhds hz)
        have hφd:=hφ.differentiable (by simp) z
        have S:orbD i (fun w=>φ w^2) z=2*φ z*orbD i φ z:=by
          simp only [pow_two]
          rw [corner_orbD_mul hφd hφd]
          ring
        change orbD i (fun w=>φ w^2*orbD i f w) z=_
        rw [corner_orbD_mul ((hφ.pow 2).differentiable (by simp) z) (fd.differentiableAt (by simp)),S]
      have H:=hEq z hz
      change -((1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) z+orbD 1 (orbD 1 f) z)=_ at H
      rw [flat_dot_eq] at H
      norm_num at H
      have HH:=congrArg (fun k:ℝ=>φ z^2*k) H
      change φ z^2*(Q z+1/2*conformalDot 1 f f z)≤2*conformalDot 1 φ φ z-
        (orbD 0 (F 0) z+orbD 1 (F 1) z)
      rw [D 0,D 1,flat_dot_eq,flat_dot_eq]
      nlinarith only [HH,sq_nonneg (2*orbD 0 φ z-φ z*orbD 0 f z),
        sq_nonneg (2*orbD 1 φ z-φ z*orbD 1 f z)]
    · have h0:φ=ᶠ[𝓝 z](fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hz (hsub h))
      have H(i:Fin 2):F i=ᶠ[𝓝 z](fun _=>0):=h0.mono fun w hw=>by change φ w^2*orbD i f w=0;rw [hw];ring
      have D(i:Fin 2):orbD i (F i) z=0:=by rw [corner_orbD_germ (H i) i];simp [orbD]
      unfold L E
      rw [show φ z=0 from h0.self_of_nhds,D 0,D 1,flat_dot_eq φ φ z]
      nlinarith only [sq_nonneg (orbD 0 φ z),sq_nonneg (orbD 1 φ z)]
  have H:=integral_mono LI ((EI.const_mul 2).sub ((Fint 0).add (Fint 1))) lePoint
  change (∫z,L z)≤∫z,2*E z-(orbD 0 (F 0) z+orbD 1 (F 1) z) at H
  have If:Integrable (fun z=>2*E z) volume:=EI.const_mul 2
  have Ig:Integrable (fun z=>orbD 0 (F 0) z+orbD 1 (F 1) z) volume:=(Fint 0).add (Fint 1)
  rw [integral_sub If Ig,integral_const_mul,
    integral_add (Fint 0) (Fint 1),Fzero 0,Fzero 1,add_zero,sub_zero] at H
  exact H

theorem logCorner_cutoff_energy (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){φ:OrbitPlane→ℝ}(hφ:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ)
    (hsub:tsupport φ⊆(logCornerMap S.μ left north r0)⁻¹' Exterior):
    let R:=logCornerR S T left north r0
    let Q:=logCornerQ S left north r0
    let f:=fun w=>Real.log (R w)
    (∫z,φ z^2*(Q z+1/2*conformalDot 1 f f z))≤2*(∫z,conformalDot 1 φ φ z):=by
  let Ω:=(logCornerMap S.μ left north r0)⁻¹' Exterior
  let R:=logCornerR S T left north r0
  let Q:=logCornerQ S left north r0
  let f:=fun w=>Real.log (R w)
  have ho:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).preimage
    (logCornerMap_smooth S.μ left north r0).continuous
  have hf:ContDiffOn ℝ ∞ f Ω:=(logCornerR_smooth S T left north r0).contDiffOn.log
    (fun z hz=>(logCornerR_pos S T left north r0 hz).ne')
  have hσ:ContDiff ℝ ∞ (logCornerSigma S left north r0):=
    (S.a_smooth.comp (logCornerMap_smooth S.μ left north r0)).add (logCorner_logRadius_smooth hr)
  have hQ:ContinuousOn Q Ω:=
    (contDiff_const.mul ((contDiff_const.mul hσ).exp) : ContDiff ℝ ∞ Q).continuous.continuousOn
  exact logDensity_cutoff_energy ho hf hQ
    (fun z hz=>(logCorner_density_equations S T left north r0 hr hz).2) hφ hc hsub

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
