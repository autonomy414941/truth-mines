/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparisonFields
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinNariaiSubsolution
import Mathlib.Tactic

/-! Connect the true harmonic Nariai subsolution to the regular
weighted divergence inequality, using the literal axial norm and
twist of the physical exterior. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Real Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S:Space)(T:GlobalTwist S)(C:ℝ)(v:OrbitPlane→ℝ)
local notation "Yh" => nariaiComparisonY T.J v
local notation "Uh" => nariaiComparisonU S.Λ C v
local notation "Kh" => nariaiComparisonK S.μ S.Λ C v
local notation "Z" => fieldZ S C v
local notation "K" => fieldK S C v
local notation "B" => fieldB S T Yh

theorem comparison_u_value (hc:0<C){p:OrbitPlane}(hp:p∈Exterior)(hs:0<sin (v p))(hz:0<Z p):
    Uh p=srcU S p+log (Z p):=by
  have E:=fieldZ_height S C v hc hp
  have q:=congrArg log E
  have vp:=V_pos S hp
  rw [log_mul hz.ne' (pow_ne_zero _ vp.ne'),log_pow,
    log_mul (div_ne_zero hc.ne' S.Λ_pos.ne') (pow_ne_zero _ hs.ne'),log_pow] at q
  unfold nariaiComparisonU srcU
  linarith

theorem source_U_smoothAt {p:OrbitPlane}(hp:p∈Exterior):ContDiffAt ℝ ∞ (srcU S) p:=
  contDiffAt_const.mul ((V_smooth S).contDiffAt.log (V_pos S hp).ne')
theorem source_K_smoothAt {p:OrbitPlane}(hp:p∈Exterior):ContDiffAt ℝ ∞ (srcK S) p:=
  S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log (V_pos S hp).ne')

private theorem DaddAt {F G:OrbitPlane→ℝ}{p:OrbitPlane}
    (hF:DifferentiableAt ℝ F p)(hG:DifferentiableAt ℝ G p)(i:OrbitSlot):
    orbD i (fun q=>F q+G q) p=orbD i F p+orbD i G p:=by
  change fderiv ℝ (F+G) p (planarBasis i)=_
  rw [(hF.hasFDerivAt.add hG.hasFDerivAt).fderiv]
  rfl
private theorem DlogAt {F:OrbitPlane→ℝ}{p:OrbitPlane}
    (hF:DifferentiableAt ℝ F p)(h0:F p≠0)(i:OrbitSlot):
    orbD i (fun q=>log (F q)) p=orbD i F p/F p:=by
  change fderiv ℝ (fun q=>log (F q)) p (planarBasis i)=_
  rw [(hF.hasFDerivAt.log h0).fderiv]
  simp [orbD,div_eq_mul_inv,mul_comm]
private theorem DsmoothAt {F:OrbitPlane→ℝ}{p:OrbitPlane}(hF:ContDiffAt ℝ ∞ F p)(i:OrbitSlot):
    ContDiffAt ℝ ∞ (orbD i F) p:=
  (hF.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem source_U_rate {p:OrbitPlane}(hp:p∈Exterior)(i:OrbitSlot):orbD i (srcU S) p=uRate S i p:=by
  have D:=((V_smooth S).differentiable (by simp) p).hasFDerivAt.log (V_pos S hp).ne'
  have E:HasFDerivAt (srcU S) _ p:=D.const_mul 2
  unfold orbD uRate
  rw [E.fderiv]
  simp [div_eq_mul_inv]
  ring

theorem comparison_u_rate (hc:0<C)(hv:ContDiff ℝ ∞ v)
    (hQzero:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    (hSin:∀p∈Exterior,0<sin (v p))(hZ:∀p∈Exterior,0<Z p)
    {p:OrbitPlane}(hp:p∈Exterior)(i:OrbitSlot):
    orbD i Uh p=compU S Z i p:=by
  have E:Uh=ᶠ[𝓝 p] fun q=>srcU S q+log (Z q):=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    exact comparison_u_value S C v hc hq (hSin q hq) (hZ q hq)
  have zs:=fieldZ_smooth S C v hv hQzero
  have zD:=zs.differentiable (by simp) p
  have U:=source_U_smoothAt S hp
  have F:orbD i Uh p=orbD i (fun q=>srcU S q+log (Z q)) p:=
    congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis i)) E.fderiv_eq
  rw [F,DaddAt (U.differentiableAt (by simp)) (zD.log (hZ p hp).ne'),
    DlogAt zD (hZ p hp).ne',source_U_rate S hp]
  rfl

theorem comparison_y_rate (_hc:0<C)(hB:ContDiff ℝ ∞ B)
    {p:OrbitPlane}(hp:p∈Exterior)(i:OrbitSlot):
    orbD i Yh p/(Z p*(S.V p)^2)=compJ S T Z B i p:=by
  have E:Yh=ᶠ[𝓝 p] fun q=>T.Y q+B q*(S.V q)^2:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    exact (fieldB_twist S T Yh hq).symm
  have F:orbD i Yh p=orbD i (fun q=>T.Y q+B q*(S.V q)^2) p:=
    congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis i)) E.fderiv_eq
  rw [F,orbD_add T.smooth (hB.mul ((V_smooth S).pow 2)),orbD_mul hB ((V_smooth S).pow 2),
    orbD_pow (V_smooth S) 2]
  unfold compJ uRate jRate
  by_cases hz:Z p=0
  · simp [hz]
  field_simp [hz,(V_pos S hp).ne']
  ring

theorem gradSq_eq_conformalDot (p:OrbitPlane):
    latGradSq S v p=conformalDot S.μ v v p:=by
  change S.μ⁻¹^2*(orbD 0 v p)^2+(orbD 1 v p)^2=
    S.μ⁻¹^2*(orbD 0 v p*orbD 0 v p)+orbD 1 v p*orbD 1 v p
  ring

theorem comparison_k_value (hc:0<C){p:OrbitPlane}(hp:p∈Exterior)(hs:0<sin (v p)):
    Kh p=srcK S p+K p:=by
  have E:=fieldK_value S C v hc hp.2 hs
  rw [gradSq_eq_conformalDot S v] at E
  change K p+srcK S p=Kh p at E
  linarith

theorem comparison_lap (hc:0<C)(hv:ContDiff ℝ ∞ v)
    (hQzero:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    (hSin:∀p∈Exterior,0<sin (v p))
    (hQ:∀p∈Exterior,0<latSinQuot v p)(hG:∀p∈Exterior,0<latGradSq S v p)
    {p:OrbitPlane}(hp:p∈Exterior):
    conformalLaplacian S.μ Kh p=conformalLaplacian S.μ (srcK S) p+conformalLaplacian S.μ K p:=by
  have D(i:OrbitSlot):orbD i Kh=ᶠ[𝓝 p] fun q=>orbD i (srcK S) q+orbD i K q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    have E:Kh=ᶠ[𝓝 q] fun r=>srcK S r+K r:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq] with r hr
      exact comparison_k_value S C v hc hr (hSin r hr)
    have e:orbD i Kh q=orbD i (fun r=>srcK S r+K r) q:=
      congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis i)) E.fderiv_eq
    rw [e,DaddAt ((source_K_smoothAt S hq).differentiableAt (by simp))
      ((fieldK_smoothAt S C v hc hv hQzero (hQ q hq) (hG q hq)).differentiableAt (by simp))]
  have h(i:OrbitSlot):orbD i (orbD i Kh) p=orbD i (orbD i (srcK S)) p+orbD i (orbD i K) p:=by
    have e:orbD i (orbD i Kh) p=orbD i (fun q=>orbD i (srcK S) q+orbD i K q) p:=
      congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis i)) (D i).fderiv_eq
    rw [e,DaddAt ((DsmoothAt (source_K_smoothAt S hp) i).differentiableAt (by simp))
      ((DsmoothAt (fieldK_smoothAt S C v hc hv hQzero (hQ p hp) (hG p hp)) i).differentiableAt (by simp))]
  change S.μ⁻¹^2*orbD 0 (orbD 0 Kh) p+orbD 1 (orbD 1 Kh) p=
    (S.μ⁻¹^2*orbD 0 (orbD 0 (srcK S)) p+orbD 1 (orbD 1 (srcK S)) p)+
    (S.μ⁻¹^2*orbD 0 (orbD 0 K) p+orbD 1 (orbD 1 K) p)
  rw [h 0,h 1];ring

theorem comparison_subsolution_div (hc:0<C)
    (hC:C+9*S.Λ^2*T.J^2/C^2≤1)(hv:ContDiff ℝ ∞ v)
    (harm:∀ q∈Exterior,conformalLaplacian S.μ v q=0)
    (hQzero:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    (hSin:∀p∈Exterior,0<sin (v p))
    (hQ:∀p∈Exterior,0<latSinQuot v p)(hG:∀p∈Exterior,0<latGradSq S v p)
    (hB:ContDiff ℝ ∞ B) {p:OrbitPlane}(hp:p∈Exterior):
    S.μ⁻¹^2*orbD 0 (flux S K Z B 0) p+orbD 1 (flux S K Z B 1) p≤0:=by
  have zs:=fieldZ_smooth S C v hv hQzero
  have zp(q:OrbitPlane)(hq:q∈Exterior):0<Z q:=fieldZ_pos S C v hc (hQ q hq)
  have uh:=comparison_u_value S C v hc hp (hSin p hp) (zp p hp)
  have kh:=comparison_k_value S C v hc hp (hSin p hp)
  have l:=comparison_lap S C v hc hv hQzero hSin hQ hG hp
  have Us(i:OrbitSlot):orbD i Uh p=compU S Z i p:=comparison_u_rate S C v hc hv hQzero hSin zp hp i
  have Ys(i:OrbitSlot):orbD i Yh p/(Z p*(S.V p)^2)=compJ S T Z B i p:=
    comparison_y_rate S T C v hc hB hp i
  have G:0<conformalDot S.μ v v p:=by rw [←gradSq_eq_conformalDot S v];exact hG p hp
  have E:routhianConstraintC S.μ S.Λ Kh Uh Yh p≤0:=
    (reparametrized_nariai_routhian_subsolution_identity S.μ_pos.ne' S.Λ_pos hc T.J
      (isOpen_Ioo.prod isOpen_Ioo) hp ((hv.of_le (by simp)).contDiffOn) harm (hSin p hp) G).2.1 hC
  have Vp:=V_pos S hp
  have ze:exp (Uh p)=Z p*(S.V p)^2:=by
    rw [uh,exp_add,exp_log (zp p hp)]
    unfold srcU
    rw [show 2*log (S.V p)=log ((S.V p)^2) by rw [log_pow];norm_num,exp_log (sq_pos_of_pos Vp)]
    ring
  have qe:exp (-(2*Uh p))*conformalDot S.μ Yh Yh p=
      S.μ⁻¹^2*(compJ S T Z B 0 p)^2+(compJ S T Z B 1 p)^2:=by
    rw [exp_neg,show 2*Uh p=Uh p+Uh p by ring,exp_add,ze]
    rw [←pow_two]
    change ((Z p*(S.V p)^2)^2)⁻¹*(S.μ⁻¹^2*(orbD 0 Yh p*orbD 0 Yh p)+orbD 1 Yh p*orbD 1 Yh p)=_
    rw [←Ys 0,←Ys 1]
    field_simp [(zp p hp).ne',Vp.ne']
  have ue:conformalDot S.μ Uh Uh p=S.μ⁻¹^2*(compU S Z 0 p)^2+(compU S Z 1 p)^2:=by
    change S.μ⁻¹^2*(orbD 0 Uh p*orbD 0 Uh p)+orbD 1 Uh p*orbD 1 Uh p=_
    rw [Us 0,Us 1];ring
  have pe:exp (2*Kh p-Uh p)=exp (2*S.a p)*(exp (2*K p)/Z p):=by
    rw [kh,uh]
    unfold srcK srcU
    have e:2*(S.a p+log (S.V p)+K p)-(2*log (S.V p)+log (Z p))=
      2*S.a p+2*K p-log (Z p):=by ring
    rw [e,exp_sub,exp_add,exp_log (zp p hp)]
    ring
  unfold routhianConstraintC at E
  rw [l,qe,ue,pe] at E
  have R: conformalLaplacian S.μ (srcK S) p+S.Λ*exp (2*S.a p)+
      (1/4)*(S.μ⁻¹^2*((uRate S 0 p)^2+(jRate S T 0 p)^2)+
        (uRate S 1 p)^2+(jRate S T 1 p)^2)=0:=by
    have h:=(actual_routhian S T p hp).1
    change conformalLaplacian S.μ (srcK S) p+S.Λ*exp (2*S.a p)+
      (S.μ⁻¹^2*(orbD 0 S.V p*orbD 0 S.V p)+orbD 1 S.V p*orbD 1 S.V p)/(S.V p)^2+
      (S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p)+orbD 1 T.Y p*orbD 1 T.Y p)/(4*S.V p^4)=0 at h
    unfold uRate jRate
    linear_combination (norm:=(field_simp [Vp.ne'];ring)) h
  apply weighted_comparison_div S T K Z B hp (fieldK_smoothAt S C v hc hv hQzero (hQ p hp) (hG p hp))
    zs.contDiffAt hB.contDiffAt (zp p hp)
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
