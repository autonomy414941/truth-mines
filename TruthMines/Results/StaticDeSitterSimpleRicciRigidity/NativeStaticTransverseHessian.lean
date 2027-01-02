/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticConformalSmooth
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticClosedLine
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Tactic.Ring

/-! # Transverse Hessian and ambient curvature of the repeated spectrum

The static Hessian equation and the local conformal-line identities imply
the transverse pure-trace Hessian of the reciprocal scale. The
cross-multiplied form extends to the genuine horizon by continuity,
without dividing by the zero lapse. These are ambient statements;
no induced boundary metric or topology is presumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

def staticReciprocalScale (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : M → ℝ :=
  fun p => (staticWeylScale S hgap p)⁻¹

theorem staticReciprocalScale_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (staticReciprocalScale S hgap) := by
  intro p
  exact (staticWeylScale_smooth S hgap p).inv₀ (staticWeylScale_pos S hgap p).ne'

theorem staticWeylScale_cube (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    (staticWeylScale S hgap p)^3 = staticWeylLargest S hgap p := by
  unfold staticWeylScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (staticWeylLargest_pos S hgap p).le]
  norm_num

/-- Genuine static horizon Hessian vanishes as an ambient operator. -/
theorem staticBoundary_grad_cov_zero (S : CompactOrientedStaticDeSitterTriple M)
    {p : M} (hp : p ∈ I3.boundary M) (u : TangentSpace I3 p) :
    S.cov (riemannianGrad S.g S.V) p u = 0 := by
  apply S.g.eq_of_form_eq
  intro v
  have h := S.static_ricci p u v
  rw [S.V_zero_boundary p hp] at h
  simpa using h.symm

section Repeated
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The actual transverse Ricci form on the orthogonal complement
of any unit section of the simple greatest Weyl eigenline. -/
theorem staticRepeated_transverse_ricci (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (nu u v : TangentSpace I3 p)
    (hn : S.g.form p nu nu = 1)
    (he : ∀ z, staticWeyl3 S p nu z = staticWeylLargest S hgap p * S.g.form p nu z)
    (hu : S.g.form p nu u = 0) :
    S.ricci p u v = (2*S.Λ/3 + staticWeylLargest S hgap p/2)*S.g.form p u v := by
  have hm : p ∈ staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap := by
    rw [staticWeylRepeatedOpenSet_eq_univ S hgap,union_univ]
    trivial
  obtain ⟨U,hU,hp,F,hF⟩ := staticWeyl_exists_regular_frame S hgap hm
  let a := staticWeylLargest S hgap p
  have h0 : F.ell 0 p = a := (hF p hp 0).trans (staticWeylValues_zero S hgap p)
  obtain ⟨h1,h2⟩ := F.repeated_lower hgap hF hp
  have he0 : ∀ z, staticWeyl3 S p (F.e 0 p) z = a*S.g.form p (F.e 0 p) z := by
    intro z
    rw [F.eigen p hp 0 z,h0]
  have hz : S.g.form p u (F.e 0 p) = 0 := by
    rw [S.g.symmetric]
    rcases staticWeyl_unit_sections_sign S hgap p nu (F.e 0 p) hn
      (by simpa using F.orthonormal p hp 0 0) he he0 with h|h
    · rw [h,hu]
    · rw [h,map_neg,neg_apply,hu,neg_zero]
  have hw : staticWeyl3 S p u v = -(a/2)*S.g.form p u v := by
    calc
      _ = staticWeyl3 S p (∑ i, S.g.form p u (F.e i p) • F.e i p) v :=
        congrArg (fun t => staticWeyl3 S p t v) (F.sum_frame p hp u).symm
      _ = -(a/2)*S.g.form p u v := by
        simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,F.eigen p hp]
        rw [F.frame_pair_sum hp u v,Fin.sum_univ_three,Fin.sum_univ_three,hz,h1,h2,h0]
        rw [S.g.symmetric p (F.e 1 p) v,S.g.symmetric p (F.e 2 p) v]
        ring
  change 2*S.Λ/3*S.g.form p u v-S.ricci p u v = _ at hw
  linarith

theorem staticRepeated_transverse_sectional (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (nu u v : TangentSpace I3 p)
    (hn : S.g.form p nu nu = 1)
    (he : ∀ z, staticWeyl3 S p nu z = staticWeylLargest S hgap p * S.g.form p nu z)
    (hu : S.g.form p nu u = 0) (hv : S.g.form p nu v = 0)
    (huu : S.g.form p u u = 1) (hvv : S.g.form p v v = 1)
    (huv : S.g.form p u v = 0) :
    S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p u v v) u =
      S.Λ/3 + (staticWeylScale S hgap p)^3 := by
  rw [staticSchouten, staticWeylScale_cube, S.g.symmetric p v u,huu,hvv,huv,
    staticRepeated_transverse_ricci S hgap p nu u u hn he hu,
    staticRepeated_transverse_ricci S hgap p nu v v hn he hv, huu,hvv]
  ring

private theorem staticScaledLapse_grad (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) :
    riemannianGrad S.g (S.V*staticWeylScale S hgap) p =
      mvfderiv I3 (S.V*staticWeylScale S hgap) p (nu p) • nu p := by
  apply S.g.eq_of_form_eq
  intro u
  rw [riemannianGrad_pair,map_smul,smul_apply,smul_eq_mul]
  exact staticRepeated_unitLine_lapse_scale S hgap hU nu hn he hp u

/-- The undivided transverse Hessian relation. Its right side is
a scalar multiple of the genuine metric; here the lapse may vanish. -/
theorem staticRepeated_transverse_hessian_weighted (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (u v : TangentSpace I3 p)
    (hu : S.g.form p (nu p) u = 0) (hv : S.g.form p (nu p) v = 0) :
    let r := staticWeylScale S hgap
    let w := staticReciprocalScale S hgap
    let F := S.V*r
    let K := mvfderiv I3 F p (nu p)
    F p * S.g.form p (S.cov (riemannianGrad S.g w) p u) v =
      (S.V p*(staticWeylLargest S hgap p/2-S.Λ/3) +
        w p*K*(mvfderiv I3 r p (nu p)/r p))*S.g.form p u v := by
  let r := staticWeylScale S hgap
  let w := staticReciprocalScale S hgap
  let F := S.V*r
  let K := fun q => mvfderiv I3 F q (nu q)
  let G := riemannianGrad S.g w
  have hsF : ContMDiff I3 𝓘(ℝ,ℝ) ∞ F := S.V_smooth.mul (staticWeylScale_smooth S hgap)
  have hsw : ContMDiff I3 𝓘(ℝ,ℝ) ∞ w := staticReciprocalScale_smooth S hgap
  have hν := (hn p hp).contMDiffAt (hU.mem_nhds hp)
  have hsK := staticScalarRate_smoothAt F nu (hsF p) hν
  have hsG := staticGrad_smoothAt S.g w (hsw p)
  have hFw : F*w = S.V := by
    funext q
    change S.V q*r q*(r q)⁻¹ = S.V q
    rw [mul_assoc,mul_inv_cancel₀ (staticWeylScale_pos S hgap q).ne',mul_one]
  have hgrad : riemannianGrad S.g S.V =ᶠ[𝓝 p] (w*K) • nu + F • G := by
    filter_upwards [hU.mem_nhds hp] with q hq
    apply S.g.eq_of_form_eq
    intro t
    have hh := staticScaledLapse_grad S hgap hU nu hn he hq
    have hm := congrArg (fun L => L t) (mvfderiv_mul ((hsF q).mdifferentiableAt (by simp))
      ((hsw q).mdifferentiableAt (by simp)))
    rw [hFw] at hm
    simp only [add_apply,smul_apply,smul_eq_mul] at hm
    rw [riemannianGrad_pair]
    change _ = S.g.form q ((w q*K q) • nu q + F q • G q) t
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    rw [riemannianGrad_pair]
    have hF := congrArg (fun x => S.g.form q x t) hh
    rw [riemannianGrad_pair] at hF
    simp only [map_smul,smul_apply,smul_eq_mul] at hF
    change mvfderiv I3 F q t = K q * S.g.form q (nu q) t at hF
    rw [hF] at hm
    linarith
  have hm₁ := ((hsw p).mul hsK).smul_section hν
  have hm₂ := (hsF p).smul_section hsG
  have hcov := S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq
    ((S.gradV_smooth p).mdifferentiableAt (by simp))
    ((hm₁.add_section hm₂).mdifferentiableAt (by simp)) Filter.univ_mem hgrad
  have hcov' := congrArg (fun L => L u) hcov
  rw [S.cov.isCovariantDerivativeOnUniv.add (hm₁.mdifferentiableAt (by simp))
    (hm₂.mdifferentiableAt (by simp)), add_apply,
    S.cov.isCovariantDerivativeOnUniv.leibniz (hν.mdifferentiableAt (by simp))
      (((hsw p).mul hsK).mdifferentiableAt (by simp)),
    S.cov.isCovariantDerivativeOnUniv.leibniz (hsG.mdifferentiableAt (by simp))
      ((hsF p).mdifferentiableAt (by simp))] at hcov'
  have h := congrArg (fun t => S.g.form p t v) hcov'
  change S.g.form p (S.cov (riemannianGrad S.g S.V) p u) v =
    S.g.form p (((w p*K p) • S.cov nu p u + mvfderiv I3 (w*K) p u • nu p) +
      (F p • S.cov G p u + mvfderiv I3 F p u • G p)) v at h
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul] at h
  have hF0 := staticRepeated_unitLine_lapse_scale S hgap hU nu hn he hp u
  change mvfderiv I3 F p u = K p*S.g.form p (nu p) u at hF0
  rw [hu,mul_zero] at hF0
  have hnu := staticRepeated_unitLine_covariant S hgap hU nu hn he hp u
  change S.cov nu p u = (S.g.form p (nu p) u / r p) • riemannianGrad S.g r p -
      (mvfderiv I3 r p (nu p) / r p) • u at hnu
  rw [hu,zero_div,zero_smul,zero_sub] at hnu
  rw [hnu,hF0,hv] at h
  simp only [map_neg,neg_apply,map_smul,smul_apply,smul_eq_mul,mul_zero,add_zero] at h
  have hstat := S.static_ricci p u v
  change S.V p*S.ricci p u v = _ at hstat
  rw [staticRepeated_transverse_ricci S hgap p (nu p) u v (he p hp).1 (he p hp).2 hu] at hstat
  change F p*S.g.form p (S.cov G p u) v = _
  linarith

/-- Projection onto the actual orthogonal two-plane of a local unit
eigenline, without a preferred orientation of that line. -/
def staticTransverseProjection (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (nu u : TangentSpace I3 p) : TangentSpace I3 p :=
  u - S.g.form p nu u • nu

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticTransverseProjection_orthogonal (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (nu u : TangentSpace I3 p) (hn : S.g.form p nu nu = 1) :
    S.g.form p nu (staticTransverseProjection S p nu u) = 0 := by
  simp [staticTransverseProjection,hn]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem staticTransverseProjection_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) (nu X : Fld)
    (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U) :
    ContMDiffOn I3 I3.tangent ∞ (T% (fun q => staticTransverseProjection S q (nu q) (X q))) U := by
  have hg : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField nu X) U := by
    intro q hq
    exact ((Bundle.contMDiffAt_section q).mp
      ((S.g.smooth_form q).clm_bundle_apply₂
        ((hn q hq).contMDiffAt (hU.mem_nhds hq))
        ((hX q hq).contMDiffAt (hU.mem_nhds hq)))).contMDiffWithinAt
  exact hX.sub_section (hg.smul_section hn)

private theorem staticRepeated_transverse_hessian_cross_of_fields
    (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    (X Y Z T : Fld) (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) U)
    (hT : ContMDiffOn I3 I3.tangent ∞ (T% T) U)
    (hoX : ∀ q ∈ U, S.g.form q (nu q) (X q) = 0)
    (hoY : ∀ q ∈ U, S.g.form q (nu q) (Y q) = 0)
    (hoZ : ∀ q ∈ U, S.g.form q (nu q) (Z q) = 0)
    (hoT : ∀ q ∈ U, S.g.form q (nu q) (T q) = 0)
    {p : M} (hp : p ∈ U) :
    let w := staticReciprocalScale S hgap
    S.g.form p (S.cov (riemannianGrad S.g w) p (X p)) (Y p) *
      S.g.form p (Z p) (T p) =
    S.g.form p (S.cov (riemannianGrad S.g w) p (Z p)) (T p) *
      S.g.form p (X p) (Y p) := by
  let w := staticReciprocalScale S hgap
  let G := riemannianGrad S.g w
  have hG : ContMDiffOn I3 I3.tangent ∞ (T% G) U := by
    intro q hq
    exact (staticGrad_smoothAt S.g w (staticReciprocalScale_smooth S hgap q)).contMDiffWithinAt
  let Hxy := S.g.pairField (along S.cov X G) Y
  let Hzt := S.g.pairField (along S.cov Z G) T
  let gxy := S.g.pairField X Y
  let gzt := S.g.pairField Z T
  have hpair (A B : Fld) (hA : ContMDiffOn I3 I3.tangent ∞ (T% A) U)
      (hB : ContMDiffOn I3 I3.tangent ∞ (T% B) U) :
      ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField A B) p :=
    (Bundle.contMDiffAt_section p).mp ((S.g.smooth_form p).clm_bundle_apply₂
      ((hA p hp).contMDiffAt (hU.mem_nhds hp)) ((hB p hp).contMDiffAt (hU.mem_nhds hp)))
  have hxy := hpair _ _ (CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU X G hX hG) hY
  have hzt := hpair _ _ (CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU Z G hZ hG) hT
  have hEq (q : M) (hq : q ∈ U ∩ I3.interior M) : Hxy q*gzt q = Hzt q*gxy q := by
    have h₁ := staticRepeated_transverse_hessian_weighted S hgap hU nu hn he hq.1
      (X q) (Y q) (hoX q hq.1) (hoY q hq.1)
    have h₂ := staticRepeated_transverse_hessian_weighted S hgap hU nu hn he hq.1
      (Z q) (T q) (hoZ q hq.1) (hoT q hq.1)
    let F := S.V*staticWeylScale S hgap
    let C := S.V q*(staticWeylLargest S hgap q/2-S.Λ/3) +
      w q*mvfderiv I3 F q (nu q)*(mvfderiv I3 (staticWeylScale S hgap) q (nu q)/
      staticWeylScale S hgap q)
    change F q*Hxy q = C*gxy q at h₁
    change F q*Hzt q = C*gzt q at h₂
    have hpos : 0 < F q := mul_pos (S.V_pos_interior q hq.2) (staticWeylScale_pos S hgap q)
    apply (mul_left_cancel₀ hpos.ne')
    calc
      F q*(Hxy q*gzt q) = (F q*Hxy q)*gzt q := by ring
      _ = (F q*Hzt q)*gxy q := by rw [h₁,h₂]; ring
      _ = F q*(Hzt q*gxy q) := by ring
  exact eq_at_of_dense_interior hU hp (hxy.mul (hpair Z T hZ hT)).continuousAt
    (hzt.mul (hpair X Y hX hY)).continuousAt hEq

/-- The literal reciprocal-scale Hessian on the transverse plane is
pure trace, including at the actual horizons. The cross-multiplied
identity is independent of a choice of transverse frame. -/
theorem staticRepeated_transverse_hessian_cross (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (u v z t : TangentSpace I3 p)
    (hu : S.g.form p (nu p) u = 0) (hv : S.g.form p (nu p) v = 0)
    (hz : S.g.form p (nu p) z = 0) (ht : S.g.form p (nu p) t = 0) :
    let w := staticReciprocalScale S hgap
    S.g.form p (S.cov (riemannianGrad S.g w) p u) v * S.g.form p z t =
    S.g.form p (S.cov (riemannianGrad S.g w) p z) t * S.g.form p u v := by
  let X : Fld := extend Euc3 u
  let Y : Fld := extend Euc3 v
  let Z : Fld := extend Euc3 z
  let T : Fld := extend Euc3 t
  have hUev : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  obtain ⟨A,hA,hAo,hpa⟩ := mem_nhds_iff.mp
    (hUev.and ((static_extend_eventually_smooth u).and
      ((static_extend_eventually_smooth v).and ((static_extend_eventually_smooth z).and
        (static_extend_eventually_smooth t)))))
  have hAU : A ⊆ U := fun q hq => (hA hq).1
  have hX : ContMDiffOn I3 I3.tangent ∞ (T% X) A := fun q hq => (hA hq).2.1.contMDiffWithinAt
  have hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) A := fun q hq => (hA hq).2.2.1.contMDiffWithinAt
  have hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) A := fun q hq => (hA hq).2.2.2.1.contMDiffWithinAt
  have hT : ContMDiffOn I3 I3.tangent ∞ (T% T) A := fun q hq => (hA hq).2.2.2.2.contMDiffWithinAt
  let P (W : Fld) : Fld := fun q => staticTransverseProjection S q (nu q) (W q)
  have hP (W : Fld) (hW : ContMDiffOn I3 I3.tangent ∞ (T% W) A) :
      ContMDiffOn I3 I3.tangent ∞ (T% (P W)) A :=
    staticTransverseProjection_smoothOn S hAo nu W (hn.mono hAU) hW
  have hO (W : Fld) (q : M) (hq : q ∈ A) :
      S.g.form q (nu q) (P W q) = 0 :=
    staticTransverseProjection_orthogonal S q _ _ (he q (hAU hq)).1
  have hh := staticRepeated_transverse_hessian_cross_of_fields S hgap hAo nu (hn.mono hAU)
    (fun q hq => he q (hAU hq)) (P X) (P Y) (P Z) (P T)
    (hP X hX) (hP Y hY) (hP Z hZ) (hP T hT) (hO X) (hO Y) (hO Z) (hO T) hpa
  have hPX : P X p = u := by simp [P,staticTransverseProjection,X,extend_apply_self,hu]
  have hPY : P Y p = v := by simp [P,staticTransverseProjection,Y,extend_apply_self,hv]
  have hPZ : P Z p = z := by simp [P,staticTransverseProjection,Z,extend_apply_self,hz]
  have hPT : P T p = t := by simp [P,staticTransverseProjection,T,extend_apply_self,ht]
  simpa only [hPX,hPY,hPZ,hPT] using hh


/-- At every point of the closed shell the actual Hessian of the
reciprocal scale is a single scalar multiple of the ambient metric
when restricted to the transverse two-plane. -/
theorem staticRepeated_transverse_hessian_pureTrace (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) :
    ∃ c : ℝ, ∀ u v : TangentSpace I3 p, S.g.form p (nu p) u = 0 →
      S.g.form p (nu p) v = 0 →
      S.g.form p (S.cov (riemannianGrad S.g (staticReciprocalScale S hgap)) p u) v =
        c*S.g.form p u v := by
  have hm : p ∈ staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap := by
    rw [staticWeylRepeatedOpenSet_eq_univ S hgap,union_univ]
    trivial
  obtain ⟨A,_,hpa,F,hF⟩ := staticWeyl_exists_regular_frame S hgap hm
  have he0 : ∀ z, staticWeyl3 S p (F.e 0 p) z =
      staticWeylLargest S hgap p*S.g.form p (F.e 0 p) z := by
    intro z
    rw [F.eigen p hpa, hF p hpa 0,staticWeylValues_zero]
  have hh0 : S.g.form p (F.e 0 p) (F.e 0 p) = 1 := by
    simpa using F.orthonormal p hpa 0 0
  have hh1 : S.g.form p (F.e 1 p) (F.e 1 p) = 1 := by
    simpa using F.orthonormal p hpa 1 1
  have hx : S.g.form p (nu p) (F.e 1 p) = 0 := by
    rcases staticWeyl_unit_sections_sign S hgap p (F.e 0 p) (nu p) hh0
      (he p hp).1 he0 (he p hp).2 with hs|hs
    · rw [hs,F.orthonormal p hpa]
      simp
    · rw [hs,map_neg,neg_apply,F.orthonormal p hpa]
      simp
  refine ⟨S.g.form p (S.cov (riemannianGrad S.g (staticReciprocalScale S hgap))
    p (F.e 1 p)) (F.e 1 p), ?_⟩
  intro u v hu hv
  have h := staticRepeated_transverse_hessian_cross S hgap hU nu hn he hp u v
    (F.e 1 p) (F.e 1 p) hu hv hx hx
  simpa only [hh1,mul_one] using h

end Repeated
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
