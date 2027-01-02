/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTransverseHessian
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTransverseHessian
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticClosedLine
import Mathlib.Tactic.Ring

/-! # Conservation of the transverse tilt

BY3 §3.1 Step 2, Check 8a. The quotient of the transverse lapse
gradient by the lapse agrees on the positive-lapse region with a
smooth expression in the positive cubic-root scale. The true
undivided identity and metric compatibility prove its conservation,
including at the horizon. No global orientation is chosen.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- The actual nonnegative tilt, with no lapse denominator. -/
def staticTilt (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) (p : M) : ℝ :=
  let r := staticWeylScale S hgap
  let P := staticTransverseProjection S p (nu p) (riemannianGrad S.g r p)
  S.g.form p P P / (r p)^2

theorem staticTilt_nonneg (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) (p : M) :
    0 ≤ staticTilt S hgap nu p := by
  let P := staticTransverseProjection S p (nu p) (riemannianGrad S.g (staticWeylScale S hgap) p)
  change 0 ≤ S.g.form p P P / (staticWeylScale S hgap p)^2
  apply div_nonneg _ (sq_nonneg _)
  by_cases h : P = 0
  · simp [h]
  · exact (S.riemannian p P h).le

theorem staticTilt_eq_zero_iff (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) (p : M) :
    staticTilt S hgap nu p = 0 ↔
      staticTransverseProjection S p (nu p) (riemannianGrad S.g (staticWeylScale S hgap) p) = 0 := by
  let P := staticTransverseProjection S p (nu p) (riemannianGrad S.g (staticWeylScale S hgap) p)
  change S.g.form p P P / (staticWeylScale S hgap p)^2 = 0 ↔ P = 0
  constructor
  · intro h
    by_contra hne
    exact (div_pos (S.riemannian p P hne) (pow_pos (staticWeylScale_pos S hgap p) 2)).ne' h
  · intro h
    simp [h]

theorem staticTilt_sign (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu eta : Fld) (p : M)
    (h : eta p = nu p ∨ eta p = -nu p) :
    staticTilt S hgap eta p = staticTilt S hgap nu p := by
  unfold staticTilt staticTransverseProjection
  rcases h with h|h
  · rw [h]
  · simp only [h,map_neg,neg_apply,neg_smul,smul_neg,neg_neg]

theorem staticTilt_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (staticTilt S hgap nu) U := by
  let r := staticWeylScale S hgap
  let B := riemannianGrad S.g r
  let P : Fld := fun p => staticTransverseProjection S p (nu p) (B p)
  have hB : ContMDiffOn I3 I3.tangent ∞ (T% B) U :=
    staticGrad_smoothOn S.g hU r ((staticWeylScale_smooth S hgap).contMDiffOn)
  have hP := staticTransverseProjection_smoothOn S hU nu B hn hB
  intro p hp
  have hP' := (hP p hp).contMDiffAt (hU.mem_nhds hp)
  have hG : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField P P) p :=
    (Bundle.contMDiffAt_section p).mp ((S.g.smooth_form p).clm_bundle_apply₂ hP' hP')
  have hr := staticWeylScale_smooth S hgap p
  have hh := hG.mul ((hr.pow 2).inv₀ (pow_ne_zero _ (staticWeylScale_pos S hgap p).ne'))
  have heq : staticTilt S hgap nu = S.g.pairField P P * (fun q => ((staticWeylScale S hgap q)^2)⁻¹) := by
    funext q
    change S.g.form q (P q) (P q)/(r q)^2 = S.g.form q (P q) (P q)*((r q)^2)⁻¹
    rw [div_eq_mul_inv]
  rw [heq]
  exact hh.contMDiffWithinAt

section Conservation
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The transverse gradient product equation holds without dividing
by the lapse. -/
theorem staticTilt_projected_product (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q)=1 ∧
      ∀ v, staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p ∈ U) :
    let r := staticWeylScale S hgap
    S.V p • staticTransverseProjection S p (nu p) (riemannianGrad S.g r p) =
      -(r p) • staticTransverseProjection S p (nu p) (riemannianGrad S.g S.V p) := by
  let r := staticWeylScale S hgap
  let F := S.V*r
  let B := riemannianGrad S.g S.V
  let R := riemannianGrad S.g r
  have hF (u : TangentSpace I3 p) := staticRepeated_unitLine_lapse_scale S hgap hU nu hn he hp u
  have H (u : TangentSpace I3 p) : mvfderiv I3 F p u =
      S.V p*S.g.form p (R p) u + r p*S.g.form p (B p) u := by
    unfold F
    rw [mvfderiv_mul ((S.V_smooth p).mdifferentiableAt (by simp))
      ((staticWeylScale_smooth S hgap p).mdifferentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change S.V p*mvfderiv I3 r p u+r p*mvfderiv I3 S.V p u =
      S.V p*S.g.form p (riemannianGrad S.g r p) u+r p*S.g.form p (riemannianGrad S.g S.V p) u
    rw [riemannianGrad_pair,riemannianGrad_pair]
  apply S.g.eq_of_form_eq
  intro u
  change S.g.form p (S.V p • (R p-S.g.form p (nu p) (R p) • nu p)) u =
    S.g.form p (-(r p) • (B p-S.g.form p (nu p) (B p) • nu p)) u
  simp only [map_smul,smul_apply,smul_eq_mul,map_sub,sub_apply]
  rw [S.g.symmetric p (nu p) (R p),S.g.symmetric p (nu p) (B p)]
  have h := hF u
  change mvfderiv I3 F p u = mvfderiv I3 F p (nu p)*S.g.form p (nu p) u at h
  rw [H,H] at h
  linarith

/-- The original lapse tilt is the actual smooth tilt multiplied by
the square of the lapse. This equality holds even at V=0. -/
theorem staticTilt_weighted (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q)=1 ∧
      ∀ v, staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p ∈ U) :
    let B := riemannianGrad S.g S.V p
    (S.V p)^2*staticTilt S hgap nu p = S.g.form p B B-(S.g.form p B (nu p))^2 := by
  let r := staticWeylScale S hgap
  let B := riemannianGrad S.g S.V p
  let A := staticTransverseProjection S p (nu p) B
  let P := staticTransverseProjection S p (nu p) (riemannianGrad S.g r p)
  have h := staticTilt_projected_product S hgap hU nu hn he hp
  change S.V p • P = -(r p) • A at h
  have hh := congrArg (fun u => S.g.form p u u) h
  simp only [map_smul,smul_apply,smul_eq_mul] at hh
  have hA : S.g.form p A A = S.g.form p B B-(S.g.form p B (nu p))^2 := by
    unfold A staticTransverseProjection
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
    rw [S.g.symmetric p (nu p) B,(he p hp).1]
    ring
  change (S.V p)^2*(S.g.form p P P/(r p)^2) = _
  rw [← hA]
  have hr : r p ≠ 0 := (staticWeylScale_pos S hgap p).ne'
  field_simp [hr]
  nlinarith

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem staticTop_lapse_hessian (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (nu : TangentSpace I3 p)
    (he : ∀ v, staticWeyl3 S p nu v=staticWeylLargest S hgap p*S.g.form p nu v) :
    S.cov (riemannianGrad S.g S.V) p nu =
      (-S.V p*(staticWeylLargest S hgap p+S.Λ/3)) • nu := by
  apply S.g.eq_of_form_eq
  intro v
  have h := S.static_ricci p nu v
  change S.V p*S.ricci p nu v = _ at h
  have hh := he v
  change (2*S.Λ/3)*S.g.form p nu v-S.ricci p nu v = _ at hh
  rw [map_smul,smul_apply,smul_eq_mul]
  linear_combination -h-S.V p*hh

/-- Actual conservation of the smooth tilt along the local eigenline. -/
theorem staticTilt_conserved (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q)=1 ∧
      ∀ v, staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p ∈ U) :
    mvfderiv I3 (staticTilt S hgap nu) p (nu p) = 0 := by
  let G := staticTilt S hgap nu
  have hg := staticTilt_smoothOn S hgap hU nu hn
  let J := fun q => mvfderiv I3 G q (nu q)
  have hJ : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ J p := staticScalarRate_smoothAt G nu
    ((hg p hp).contMDiffAt (hU.mem_nhds hp)) ((hn p hp).contMDiffAt (hU.mem_nhds hp))
  apply eq_at_of_dense_interior hU hp hJ.continuousAt continuousAt_const
  intro q hq
  let r := staticWeylScale S hgap
  let B := riemannianGrad S.g S.V
  let c := S.g.pairField B nu
  let N := S.g.pairField B B
  let H := N-c*c
  let s := -S.V q*(staticWeylLargest S hgap q+S.Λ/3)
  have hν := ((hn q hq.1).contMDiffAt (hU.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have hB := (S.gradV_smooth q).mdifferentiableAt (by simp)
  have hc := S.g.pairField_mdifferentiableAt B nu q hB hν
  have hN := S.g.pairField_mdifferentiableAt B B q hB hB
  have hV := (S.V_smooth q).mdifferentiableAt (by simp)
  have hG := ((hg q hq.1).contMDiffAt (hU.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have ht := staticTop_lapse_hessian S hgap q (nu q) (he q hq.1).2
  change S.cov B q (nu q) = s • nu q at ht
  have hNrate : mvfderiv I3 N q (nu q) = 2*s*c q := by
    have h := S.cov_compatible q B B hB hB (nu q)
    change mvfderiv I3 N q (nu q) = S.g.form q (S.cov B q (nu q)) (B q) +
      S.g.form q (S.cov B q (nu q)) (B q) at h
    rw [ht] at h
    simp only [map_smul,smul_apply,smul_eq_mul] at h
    change _ = 2*s*S.g.form q (B q) (nu q)
    rw [h,S.g.symmetric q (nu q) (B q)]
    ring
  have hcrate : mvfderiv I3 c q (nu q) = s+S.g.form q (B q) (S.cov nu q (nu q)) := by
    have h := S.cov_compatible q B nu hB hν (nu q)
    change mvfderiv I3 c q (nu q) = S.g.form q (S.cov B q (nu q)) (nu q) +
      S.g.form q (S.cov nu q (nu q)) (B q) at h
    rw [ht] at h
    simp only [map_smul,smul_apply,smul_eq_mul,(he q hq.1).1,mul_one] at h
    rw [S.g.symmetric q (B q) (S.cov nu q (nu q))]
    exact h
  have hacc := staticRepeated_unitLine_covariant S hgap hU nu hn he hq.1 (nu q)
  change S.cov nu q (nu q) = (S.g.form q (nu q) (nu q)/r q) • riemannianGrad S.g r q -
    (mvfderiv I3 r q (nu q)/r q) • nu q at hacc
  rw [(he q hq.1).1,← riemannianGrad_pair, S.g.symmetric q (riemannianGrad S.g r q) (nu q)] at hacc
  have hacc' : S.cov nu q (nu q) = (r q)⁻¹ •
      staticTransverseProjection S q (nu q) (riemannianGrad S.g r q) := by
    rw [hacc,staticTransverseProjection,smul_sub,smul_smul,one_div,div_eq_mul_inv,mul_comm (r q)⁻¹]
  have hpgrad := staticTilt_projected_product S hgap hU nu hn he hq.1
  have haccV : S.V q • S.cov nu q (nu q) =
      -staticTransverseProjection S q (nu q) (B q) := by
    rw [hacc',smul_comm,hpgrad,smul_smul,inv_mul_eq_div,neg_div]
    change -(r q / r q) • staticTransverseProjection S q (nu q) (B q) = _
    rw [div_self (staticWeylScale_pos S hgap q).ne',neg_one_smul]
  have hprod : S.V q*S.g.form q (B q) (S.cov nu q (nu q)) = -H q := by
    have h := congrArg (fun x => S.g.form q (B q) x) haccV
    simp only [map_smul,smul_eq_mul,map_neg] at h
    unfold H N c
    change _ = -(S.g.form q (B q) (B q) -
      S.g.form q (B q) (nu q)*S.g.form q (B q) (nu q))
    rw [h,staticTransverseProjection,map_sub,map_smul,S.g.symmetric q (nu q) (B q)]
    simp only [smul_eq_mul]
  have hHrate : S.V q * mvfderiv I3 H q (nu q) = 2*c q*H q := by
    unfold H
    rw [mvfderiv_sub hN (hc.mul hc),mvfderiv_mul hc hc]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    change S.V q*(mvfderiv I3 N q (nu q)-(c q*mvfderiv I3 c q (nu q)+
      c q*mvfderiv I3 c q (nu q)))=2*c q*H q
    rw [hNrate,hcrate]
    linear_combination -2*c q*hprod
  have hId : S.V*S.V*G =ᶠ[𝓝 q] H := by
    filter_upwards [hU.mem_nhds hq.1] with v hv
    have h := staticTilt_weighted S hgap hU nu hn he hv
    change S.V v*S.V v*G v = H v
    change (S.V v)^2*G v = S.g.form v (B v) (B v)-(S.g.form v (B v) (nu v))^2 at h
    change S.V v*S.V v*G v = S.g.form v (B v) (B v) -
      S.g.form v (B v) (nu v)*S.g.form v (B v) (nu v)
    simpa only [pow_two] using h
  have hder := congrArg (fun L => L (nu q)) (hId.mfderiv_eq (I := I3) (I' := 𝓘(ℝ,ℝ)))
  change mvfderiv I3 (S.V*S.V*G) q (nu q) = mvfderiv I3 H q (nu q) at hder
  rw [mvfderiv_mul (hV.mul hV) hG,mvfderiv_mul hV hV] at hder
  simp only [add_apply,smul_apply,smul_eq_mul] at hder
  rw [← staticGrad_pair S] at hder
  change S.V q*S.V q*J q + G q*(S.V q*c q+S.V q*c q) =
    mvfderiv I3 H q (nu q) at hder
  have hW := hId.eq_of_nhds
  change S.V q*S.V q*G q=H q at hW
  have hz : (S.V q)^3*J q=0 := by
    linear_combination S.V q*hder + hHrate - 2*c q*hW
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (S.V_pos_interior q hq.2).ne')

end Conservation
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
