module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointSupportJets
import Mathlib.Tactic

/-! # The exact endpoint energy-support trace.

The two unit endpoint variations are respectively the actual moving
tangent and normal, scaled linearly along the chosen geodesic.
Their first variation and Hessian trace are obtained from genuine
integral jets. In particular the radial drift can subsequently be
bounded by the actual Einstein warping equation. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
local notation "Plane" => (ℝ × ℝ)

private theorem endpointWeights_tangent {μ:ℝ}(hm:μ≠0){F:Fields}{p T:Plane}
    (unit:areaMetric μ F p T T=1)(e:ℝ):
    endpointWeights μ F p T (p+e•T)=(e,0) := by
  have H:=normal_frame hm unit
  unfold endpointWeights
  rw [show p+e•T-p=e•T by abel]
  have sym:areaMetric μ F p (rotateTangent μ T) T=0:=by
    have h:=H.2;unfold areaMetric at h ⊢
    linear_combination h
  unfold areaMetric at unit sym ⊢
  apply Prod.ext
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination e*unit
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination e*sym

private theorem endpointWeights_normal {μ:ℝ}(hm:μ≠0){F:Fields}{p T:Plane}
    (unit:areaMetric μ F p T T=1)(e:ℝ):
    endpointWeights μ F p T (p+e•rotateTangent μ T)=(0,e) := by
  have H:=normal_frame hm unit
  unfold endpointWeights
  rw [show p+e•rotateTangent μ T-p=e•rotateTangent μ T by abel]
  obtain ⟨un,orth⟩:=H
  unfold areaMetric at un orth ⊢
  apply Prod.ext
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination e*orth
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination e*un

theorem directional_line_jets {f:Plane→ℝ}{p v:Plane}(h:ContDiffAt ℝ 2 f p):
    deriv (fun e:ℝ=>f (p+e•v)) 0=directional v f p ∧
    deriv (deriv (fun e:ℝ=>f (p+e•v))) 0=directional v (directional v f) p := by
  let L:=fun e:ℝ=>p+e•v
  have dL(e:ℝ):HasDerivAt L v e:=by
    convert (hasDerivAt_const e p).add ((hasDerivAt_id e).smul_const v) using 1
    · rfl
    · simp
  have L0:L 0=p:=by simp [L]
  have H0:ContDiffAt ℝ 2 f (L 0):=by rw [L0];exact h
  have A:=((H0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (dL 0)).deriv
  have F:deriv (fun e=>f (L e))=ᶠ[𝓝 (0:ℝ)] fun e=>directional v f (L e):=by
    filter_upwards [(dL 0).continuousAt.tendsto.eventually ((H0.of_le (by norm_num:(1:ℕ∞ω)≤2)).eventually (by norm_num))]
      with e he
    exact (he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt e (dL e) |>.deriv
  have B:=((directional_contDiffAt (n:=1) v H0).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (dL 0)
  refine ⟨?_,?_⟩
  · change deriv (fun e=>f (L e)) 0=(fderiv ℝ f (L 0)) v at A
    rw [L0] at A
    exact A
  · rw [F.deriv_eq]
    have B' := B.deriv
    change deriv (fun e=>directional v f (L e)) 0=(fderiv ℝ (directional v f) (L 0)) v at B'
    rw [L0] at B'
    exact B'

theorem endpoint_support_trace {μ:ℝ}(hm:μ≠0){F:Fields}{O:Set Plane}
    (Oo:IsOpen O)(hk:ContDiffOn ℝ ∞ F.k O)
    {q:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J){r:ℝ}(hr:0<r)(inc:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(img:MapsTo q (Icc 0 r) O)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Icc 0 r,HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t):
    let U:=endpointEnergySupport μ F q (deriv q) r
    let T:=deriv q r
    ContDiffAt ℝ 2 U (q r) ∧
    directional T U (q r)=2*r∧directional (rotateTangent μ T) U (q r)=0∧
    areaLap μ F U (q r)=4-(2/r)*(∫t in (0:ℝ)..r,t^2*gaussianCurvature μ F (q t)) ∧
    conformalDot μ U U (q r)/areaScale F (q r)=4*r^2 := by
  let U:=endpointEnergySupport μ F q (deriv q) r
  let T:=deriv q
  let N:=fun t=>rotateTangent μ (T t)
  let v₁:=fun t:ℝ=>(t/r)•T t
  let v₂:=fun t:ℝ=>(t/r)•N t
  have Ts:ContDiffOn ℝ ∞ T J:=qs.deriv_of_isOpen Jo (by simp)
  have Ns:ContDiffOn ℝ ∞ N J:=(Ts.snd.neg.div_const μ).prodMk (contDiffOn_const.mul Ts.fst)
  have v₁s:ContDiffOn ℝ ∞ v₁ J:=(contDiffOn_id.div_const r).smul Ts
  have v₂s:ContDiffOn ℝ ∞ v₂ J:=(contDiffOn_id.div_const r).smul Ns
  have pUnit:=unit r ⟨hr.le,le_rfl⟩
  have Us:ContDiffAt ℝ 2 U (q r):=endpoint_support_smooth Oo hk Jo hr.le inc qs img
  let E(v:ℝ→Plane)(e:ℝ):ℝ:=∫t in (0:ℝ)..r,affineAreaEnergy μ F (q t) (T t) (v t) (deriv v t) e
  have U1:(fun e:ℝ=>U (q r+e•T r))=fun e=>r*E v₁ e:=by
    funext e;unfold U endpointEnergySupport E
    congr 1;apply intervalIntegral.integral_congr;intro t ht
    rw [uIcc_of_le hr.le] at ht
    have eV:(endpointVariation μ F q T r (q r+e•T r))=fun t=>q t+e•v₁ t:=by
      funext s
      unfold endpointVariation
      rw [endpointWeights_tangent hm pUnit e]
      simp only [one_smul,zero_smul,add_zero,v₁]
      rw [smul_smul,smul_smul,mul_comm]
    have d:HasDerivAt (fun t=>q t+e•v₁ t) (T t+e•deriv v₁ t) t:=
      (((qs.contDiffAt (Jo.mem_nhds (inc ht))).differentiableAt (by simp)).hasDerivAt).add
        (((v₁s.contDiffAt (Jo.mem_nhds (inc ht))).differentiableAt (by simp)).hasDerivAt.const_smul e)
    rw [eV]
    dsimp only
    rw [d.deriv]
    rfl
  have U2:(fun e:ℝ=>U (q r+e•N r))=fun e=>r*E v₂ e:=by
    funext e;unfold U endpointEnergySupport E
    congr 1;apply intervalIntegral.integral_congr;intro t ht
    rw [uIcc_of_le hr.le] at ht
    have eV:(endpointVariation μ F q T r (q r+e•N r))=fun t=>q t+e•v₂ t:=by
      funext s
      unfold endpointVariation
      rw [endpointWeights_normal hm pUnit e]
      simp only [one_smul,zero_smul,zero_add,v₂,N]
      rw [smul_smul,smul_smul,mul_comm]
    have d:HasDerivAt (fun t=>q t+e•v₂ t) (T t+e•deriv v₂ t) t:=
      (((qs.contDiffAt (Jo.mem_nhds (inc ht))).differentiableAt (by simp)).hasDerivAt).add
        (((v₂s.contDiffAt (Jo.mem_nhds (inc ht))).differentiableAt (by simp)).hasDerivAt.const_smul e)
    rw [eV]
    dsimp only
    rw [d.deriv]
    rfl
  let e₁:=fun t=>affineAreaEnergy μ F (q t) (T t) (v₁ t) (deriv v₁ t)
  let e₂:=fun t=>affineAreaEnergy μ F (q t) (T t) (v₂ t) (deriv v₂ t)
  have jet(t:ℝ)(ht:t∈Icc 0 r):
      deriv (e₁ t) 0=2/r∧deriv (e₂ t) 0=0∧
      deriv (deriv (e₁ t)) 0+deriv (deriv (e₂ t)) 0=
        4*(1/r)^2-2*(t/r)^2*gaussianCurvature μ F (q t):=by
    let A:=directional (T t) F.k (q t)
    let B:=directional (N t) F.k (q t)
    have dT:HasDerivAt T ((-A)•T t+B•N t) t:=by
      rw [←conformal_acceleration_frame hm F.k (q t) (T t)]
      exact acc t ht
    have dN:=normal_frame_along_derivative hm dT
    have dv:HasDerivAt (fun t:ℝ=>t/r) (1/r) t:=(hasDerivAt_id t).div_const r
    have v1d:deriv v₁ t=((1/r)-(t/r)*A)•T t+((t/r)*B)•N t:=by
      have V:HasDerivAt v₁ _ t:=dv.smul dT
      rw [V.deriv]
      module
    have v2d:deriv v₂ t=(-(t/r)*B)•T t+((1/r)-(t/r)*A)•N t:=by
      have V:HasDerivAt v₂ _ t:=dv.smul dN
      rw [V.deriv]
      change _ = _
      module
    have R:=endpoint_variation_trace hm (unit t ht) ((hk.contDiffAt (Oo.mem_nhds (img ht))).of_le (by simp)) (t/r) (1/r)
    dsimp only at R
    unfold e₁ e₂
    rw [v1d,v2d]
    exact ⟨R.1.trans (by ring),R.2.1,R.2.2⟩
  have L1:=actual_affine_energy_line_jet (μ:=μ) Oo hk Jo hr.le inc qs v₁s img
  have L2:=actual_affine_energy_line_jet (μ:=μ) Oo hk Jo hr.le inc qs v₂s img
  have D1:HasDerivAt (E v₁) (∫t in (0:ℝ)..r,deriv (e₁ t) 0) 0:=L1.1
  have D2:HasDerivAt (E v₂) (∫t in (0:ℝ)..r,deriv (e₂ t) 0) 0:=L2.1
  have A:=directional_line_jets (v:=T r) Us
  have B:=directional_line_jets (v:=N r) Us
  rw [U1] at A
  rw [U2] at B
  have d1:directional (T r) U (q r)=2*r:=by
    rw [←A.1,(D1.const_mul r).deriv]
    rw [intervalIntegral.integral_congr (fun t ht=>(jet t (uIcc_of_le hr.le ▸ ht)).1),intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    field_simp [hr.ne']
  have d2:directional (N r) U (q r)=0:=by
    rw [←B.1,(D2.const_mul r).deriv]
    rw [intervalIntegral.integral_congr (fun t ht=>(jet t (uIcc_of_le hr.le ▸ ht)).2.1),intervalIntegral.integral_zero,mul_zero]
  have D1':HasDerivAt (deriv (E v₁)) (∫t in (0:ℝ)..r,deriv (deriv (e₁ t)) 0) 0:=L1.2
  have D2':HasDerivAt (deriv (E v₂)) (∫t in (0:ℝ)..r,deriv (deriv (e₂ t)) 0) 0:=L2.2
  have dd1:deriv (deriv (fun e=>r*E v₁ e)) 0=r*∫t in (0:ℝ)..r,deriv (deriv (e₁ t)) 0:=by
    rw [deriv_const_mul_field',(D1'.const_mul r).deriv]
  have dd2:deriv (deriv (fun e=>r*E v₂ e)) 0=r*∫t in (0:ℝ)..r,deriv (deriv (e₂ t)) 0:=by
    rw [deriv_const_mul_field',(D2'.const_mul r).deriv]
  have JC(i:Fin 2):ContinuousOn (fun t=>deriv (deriv ((if i=0 then e₁ else e₂) t)) 0) (Icc 0 r):=by
    let v:=if i=0 then v₁ else v₂
    have vs:ContDiffOn ℝ ∞ v J:=by dsimp [v];split;exact v₁s;exact v₂s
    let P:=fun z:ℝ×ℝ=>q z.2+z.1•v z.2
    let V:=fun z:ℝ×ℝ=>T z.2+z.1•deriv v z.2
    let W:=((univ:Set ℝ)×ˢJ)∩P⁻¹'O
    have X:ContDiffOn ℝ ∞ P ((univ:Set ℝ)×ˢJ):=(qs.comp contDiffOn_snd (fun z hz=>hz.2)).add (contDiffOn_fst.smul (vs.comp contDiffOn_snd (fun z hz=>hz.2)))
    have Y:ContDiffOn ℝ ∞ V ((univ:Set ℝ)×ˢJ):=(Ts.comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul ((vs.deriv_of_isOpen Jo (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)))
    have Wo:IsOpen W:=X.continuousOn.isOpen_inter_preimage (isOpen_univ.prod Jo) Oo
    let G:=fun z=>areaMetric μ F (P z) (V z) (V z)
    have Gs:ContDiffOn ℝ ∞ G W:=by
      have k:=hk.comp (X.mono (show W⊆_ from inter_subset_left)) (fun z hz=>hz.2)
      have vc:=Y.mono (show W⊆_ from inter_subset_left)
      unfold G areaMetric areaScale
      exact ((contDiffOn_const.mul k).exp).mul (((contDiffOn_const.mul vc.fst).mul vc.fst).add (vc.snd.mul vc.snd))
    have G2:ContinuousOn (directional (1,0) (directional (1,0) G)) W:=by
      intro z hz
      exact ((directional_contDiffAt (n:=1) _ (directional_contDiffAt (n:=2) _
        ((Gs.contDiffAt (Wo.mem_nhds hz)).of_le (by simp)))).continuousAt).continuousWithinAt
    have M:MapsTo (fun t:ℝ=>(0,t)) (Icc 0 r) W:=fun t ht=>⟨⟨mem_univ _,inc ht⟩,by change q t+0•v t∈O;simp [img ht]⟩
    refine (G2.comp (continuous_const.prodMk continuous_id).continuousOn M).congr ?_
    intro t ht
    have H:=directional_line_jets (v:=(1,0)) (Gs.contDiffAt (Wo.mem_nhds (M ht)) |>.of_le (by simp))
    have e:(fun x:ℝ=>G ((0,t)+x•(1,0)))=(if i=0 then e₁ else e₂) t:=by
      funext x;dsimp [G,P,V,v]
      split <;> simp only [mul_zero,add_zero,mul_one,zero_add,e₁,e₂,affineAreaEnergy]
    rw [e] at H
    exact H.2
  refine ⟨Us,d1,d2,?_,?_⟩
  · rw [←direction2_metric_trace hm pUnit Us,←A.2,←B.2,dd1,dd2,←mul_add]
    have ac:ContinuousOn (fun t=>deriv (deriv (e₁ t)) 0) (Icc 0 r):=by simpa using JC 0
    have bc:ContinuousOn (fun t=>deriv (deriv (e₂ t)) 0) (Icc 0 r):=by simpa using JC 1
    rw [←intervalIntegral.integral_add (ac.intervalIntegrable_of_Icc hr.le) (bc.intervalIntegrable_of_Icc hr.le)]
    rw [intervalIntegral.integral_congr (fun t ht=>(jet t (uIcc_of_le hr.le ▸ ht)).2.2)]
    have gC:ContinuousOn (fun t=>t^2*gaussianCurvature μ F (q t)) (Icc 0 r):=
      (continuous_id.continuousOn.pow 2).mul (fun t ht=>
        ((gaussian_curvature_continuousAt (hk.contDiffAt (Oo.mem_nhds (img ht)))).comp
          (qs.contDiffAt (Jo.mem_nhds (inc ht))).continuousAt).continuousWithinAt)
    have E:(fun t:ℝ=>4*(1/r)^2-2*(t/r)^2*gaussianCurvature μ F (q t))=
        fun t=>4/r^2-(2/r^2)*(t^2*gaussianCurvature μ F (q t)):=by funext t;ring
    rw [E,intervalIntegral.integral_sub (continuousOn_const.intervalIntegrable_of_Icc hr.le)
      ((gC.const_mul _).intervalIntegrable_of_Icc hr.le),intervalIntegral.integral_const,intervalIntegral.integral_const_mul]
    simp only [sub_zero,smul_eq_mul]
    field_simp [hr.ne']
  · rw [←direction_metric_dot hm pUnit U U,d1,d2]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
