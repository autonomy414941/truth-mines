/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianParametricTarget
public import TruthMines.Results.KerrDeSitterUniqueness.RouthianCovariantVariation
import Mathlib.Tactic

/-! # Actual linearization with a real parameter

The family of physical target equations is differentiated in a
fixed physical conformal coordinate near each interior point.
Every first or second spatial derivative commutes with the
parameter by the preceding joint jet calculus. The four resulting
equations are exactly the direct and covariant systems already
used in the bulk-square calculation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem parameter_weightedDivergence_rate (μ:ℝ){U:Set JointPoint}(ho:IsOpen U)
    {ρ:JointPoint→ℝ}{W:Fin 2→JointPoint→ℝ}(rs:ContDiffOn ℝ ∞ ρ U)
    (ws:∀i,ContDiffOn ℝ ∞ (W i) U){t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U):
    HasDerivAt (fun s=>∑i,d μ i (fun q=>ρ (s,q)*W i (s,q)) p)
      (∑i,d μ i (fun q=>parameterRate ρ t q*W i (t,q)+ρ (t,q)*parameterRate (W i) t q) p) t:=by
  have H:=parameter_divergence_rate μ ho (f:=fun i z=>ρ z*W i z) (fun i=>rs.mul (ws i)) hp
  have hq:Tendsto (fun q:OrbitPlane=>(t,q)) (𝓝 p) (𝓝 (t,p)):=
    (continuous_const.prodMk continuous_id).continuousAt
  have E:(∑i,d μ i (fun q=>parameterRate ρ t q*W i (t,q)+ρ (t,q)*parameterRate (W i) t q) p)=
      ∑i,d μ i (parameterRate (fun z=>ρ z*W i z) t) p:=by
    apply Finset.sum_congr rfl
    intro i _
    apply d_local_eq μ i
    filter_upwards [hq.eventually (ho.mem_nhds hp)] with q hqmem
    exact (jointProduct_rate ((rs.contDiffAt (ho.mem_nhds hqmem)).differentiableAt (by simp))
      (((ws i).contDiffAt (ho.mem_nhds hqmem)).differentiableAt (by simp))).symm
  rw [E]
  exact H

theorem hasDerivAt_finTwo_squares {f:Fin 2→ℝ→ℝ}{v:Fin 2→ℝ}{t:ℝ}
    (H:∀i,HasDerivAt (f i) (v i) t):
    HasDerivAt (fun s=>∑i,(f i s)^2) (2*(∑i,f i t*v i)) t:=by
  simp only [Fin.sum_univ_two]
  convert ((H 0).pow 2).add ((H 1).pow 2) using 1
  norm_num
  ring

theorem hasDerivAt_finTwo_products {f g:Fin 2→ℝ→ℝ}{v w:Fin 2→ℝ}{t:ℝ}
    (H:∀i,HasDerivAt (f i) (v i) t)(K:∀i,HasDerivAt (g i) (w i) t):
    HasDerivAt (fun s=>∑i,f i s*g i s) (∑i,(v i*g i t+f i t*w i)) t:=by
  simp only [Fin.sum_univ_two]
  exact ((H 0).mul (K 0)).add ((H 1).mul (K 1))

namespace JointTarget

variable (F:JointTarget)(μ:ℝ){U:Set JointPoint}(ho:IsOpen U)
    (rs:ContDiffOn ℝ ∞ F.ρ U)(ps:ContDiffOn ℝ ∞ F.p U)
    (qs:ContDiffOn ℝ ∞ F.q U)(Ys:ContDiffOn ℝ ∞ F.Y U)

/-- Actual residual derivatives vanish at the family parameter.
This is the differential kernel condition, and does not assume
that the whole nearby family already solves the equations. -/
def TargetResidualRateZero (t:ℝ)(p:OrbitPlane):Prop:=
  HasDerivAt (fun z=>laplacian μ (F.slice z).ρ p+2*targetPotential (F.slice z) p*(F.slice z).ρ p) 0 t ∧
  HasDerivAt (fun z=>targetDivergence μ (F.slice z) p+
    (F.slice z).ρ p*(2*(∑i,(targetB μ (F.slice z) i p)^2)+targetPotential (F.slice z) p)) 0 t ∧
  HasDerivAt (fun z=>(∑i,d μ i (fun q=>(F.slice z).ρ q*targetB μ (F.slice z) i q) p)-
    2*(F.slice z).ρ p*(∑i,d μ i (F.slice z).p p*targetB μ (F.slice z) i p)) 0 t ∧
  HasDerivAt (fun z=>(laplacian μ (F.slice z).q p+(∑i,(d μ i (F.slice z).p p)^2))+
    ((∑i,(targetB μ (F.slice z) i p)^2)+targetPotential (F.slice z) p)) 0 t

theorem residualRates_of_eventually_equations {t:ℝ}{p:OrbitPlane}
    (he:∀ᶠ z in 𝓝 t,TargetEquationsAt μ (F.slice z) p):
    F.TargetResidualRateZero μ t p:=by
  unfold TargetResidualRateZero
  refine ⟨?_,?_,?_,?_⟩ <;> apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq <;>
    filter_upwards [he] with z hz
  · exact hz.1
  · linarith only [hz.2.1]
  · exact sub_eq_zero.mpr hz.2.2.1
  · have H:=hz.2.2.2
    simp only [Fin.sum_univ_two] at H ⊢
    linarith

include ho rs ps qs Ys

theorem parameterDirectEquations {t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U)
    (he:F.TargetResidualRateZero μ t p):
    DirectEquationsAt μ (F.slice t) (F.P t) (F.Z t) (F.s t) (F.v t) p:=by
  let A:=F.slice t
  let P:=F.P t
  let Z:=F.Z t
  let s:=F.s t
  let v:=F.v t
  let B:=targetB μ A
  let L:=targetPotential A
  let DB:=BVariation μ A P Z
  have ht:Tendsto (fun x:ℝ=>(x,p)) (𝓝 t) (𝓝 (t,p)):=
    (continuous_id.prodMk continuous_const).continuousAt
  have hq:Tendsto (fun q:OrbitPlane=>(t,q)) (𝓝 p) (𝓝 (t,p)):=
    (continuous_const.prodMk continuous_id).continuousAt
  have rt:HasDerivAt (fun z=>(F.slice z).ρ p) (v p) t:=
    jointSlice_time_rate ((rs.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
  have lt:HasDerivAt (fun z=>targetPotential (F.slice z) p) (2*L p*(s p-P p)) t:=by
    change HasDerivAt (fun z=>targetPotential (F.slice z) p) (2*targetPotential (F.slice t) p*(F.s t p-F.P t p)) t
    simp_rw [F.jointPot_eq]
    exact F.parameter_potential_rate ((ps.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
      ((qs.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
  have pt(i:Fin 2):HasDerivAt (fun z=>d μ i (F.slice z).p p) (d μ i P p) t:=
    parameter_space_rate μ i ho ps hp
  have Bt(i:Fin 2):HasDerivAt (fun z=>targetB μ (F.slice z) i p) (DB i p) t:=
    (F.parameter_B_rate μ i ho ps Ys hp).congr_of_eventuallyEq (by
      filter_upwards [ht.eventually (ho.mem_nhds hp)] with z hz
      exact F.jointB_eq μ i ((Ys.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)))
  have BS:HasDerivAt (fun z=>∑i,(targetB μ (F.slice z) i p)^2)
      (2*(∑i,B i p*DB i p)) t:=hasDerivAt_finTwo_squares Bt
  have PS:HasDerivAt (fun z=>∑i,(d μ i (F.slice z).p p)^2)
      (2*(∑i,d μ i A.p p*d μ i P p)) t:=hasDerivAt_finTwo_squares pt
  have PB:HasDerivAt (fun z=>∑i,d μ i (F.slice z).p p*targetB μ (F.slice z) i p)
      (∑i,(d μ i P p*B i p+d μ i A.p p*DB i p)) t:=hasDerivAt_finTwo_products pt Bt
  have pD:HasDerivAt (fun z=>targetDivergence μ (F.slice z) p)
      (∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) p) t:=by
    let W:=fun i=>jointDir (jointSpace μ i) F.p
    have Ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) U:=jointDir_smoothOn _ ho ps
    have H:=parameter_weightedDivergence_rate μ ho rs Ws hp
    have E:(∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) p)=
      ∑i,d μ i (fun q=>parameterRate F.ρ t q*W i (t,q)+F.ρ (t,q)*parameterRate (W i) t q) p:=by
      apply Finset.sum_congr rfl
      intro i _
      apply d_local_eq μ i
      filter_upwards [hq.eventually (ho.mem_nhds hp)] with q hmem
      have H1:d μ i A.p q=W i (t,q):=jointSlice_space_eq μ i
        ((ps.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp))
      have H2:parameterRate (W i) t q=d μ i P q:=parameterRate_jointSpace μ i ho ps hmem
      rw [H1,H2]
      rfl
    rw [E]
    apply H.congr_of_eventuallyEq
    filter_upwards [ht.eventually (ho.mem_nhds hp)] with z hz
    unfold targetDivergence
    apply Finset.sum_congr rfl
    intro i _
    apply d_local_eq μ i
    have hqz:Tendsto (fun q:OrbitPlane=>(z,q)) (𝓝 p) (𝓝 (z,p)):=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hqz.eventually (ho.mem_nhds hz)] with q hmem
    have H1:d μ i (F.slice z).p q=W i (z,q):=jointSlice_space_eq μ i
        ((ps.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp))
    rw [H1]
    rfl
  have YD:HasDerivAt (fun z=>∑i,d μ i (fun q=>(F.slice z).ρ q*targetB μ (F.slice z) i q) p)
      (∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p) t:=by
    have WS(i:Fin 2):ContDiffOn ℝ ∞ (F.jointB μ i) U:=F.jointB_smoothOn μ i ho ps Ys
    have H:=parameter_weightedDivergence_rate μ ho rs WS hp
    have E:(∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p)=
        ∑i,d μ i (fun q=>parameterRate F.ρ t q*F.jointB μ i (t,q)+F.ρ (t,q)*parameterRate (F.jointB μ i) t q) p:=by
      apply Finset.sum_congr rfl
      intro i _
      apply d_local_eq μ i
      filter_upwards [hq.eventually (ho.mem_nhds hp)] with q hmem
      have H1:B i q=F.jointB μ i (t,q):=F.jointB_eq μ i
        ((Ys.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp))
      have H2:parameterRate (F.jointB μ i) t q=DB i q:=F.parameterRate_jointB μ i ho ps Ys hmem
      rw [H1,H2]
      rfl
    rw [E]
    apply H.congr_of_eventuallyEq
    filter_upwards [ht.eventually (ho.mem_nhds hp)] with z hz
    apply Finset.sum_congr rfl
    intro i _
    apply d_local_eq μ i
    have hqz:Tendsto (fun q:OrbitPlane=>(z,q)) (𝓝 p) (𝓝 (z,p)):=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hqz.eventually (ho.mem_nhds hz)] with q hmem
    rw [F.jointB_eq μ i ((Ys.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp))]
    rfl
  have Hρ:= (parameter_laplacian_rate μ ho rs hp).add ((lt.const_mul 2).mul rt)
  have Dρ:=Hρ.unique he.1
  have Hp:=pD.add (rt.mul ((BS.const_mul 2).add lt))
  have Dp:=Hp.unique he.2.1
  have HY:=(YD.sub ((rt.const_mul 2).mul PB))
  have DY:=HY.unique he.2.2.1
  have HQ:=((parameter_laplacian_rate μ ho qs hp).add PS).add (BS.add lt)
  have DQ:=HQ.unique he.2.2.2
  change DirectEquationsAt μ A P Z s v p
  unfold DirectEquationsAt
  refine ⟨?_,?_,?_,?_⟩
  · change laplacian μ v p+2*L p*v p+4*L p*A.ρ p*(s p-P p)=0
    change laplacian μ v p+((2*(2*L p*(s p-P p)))*A.ρ p+2*L p*v p)=0 at Dρ
    linarith only [Dρ]
  · change (∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) p)+
      v p*(2*(∑i,(B i p)^2)+L p)+A.ρ p*(4*(∑i,B i p*DB i p)+2*L p*(s p-P p))=0
    change (∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) p)+
      (v p*(2*(∑i,(B i p)^2)+L p)+A.ρ p*(2*(2*(∑i,B i p*DB i p))+2*L p*(s p-P p)))=0 at Dp
    linarith only [Dp]
  · change (∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p)=
      2*v p*(∑i,d μ i A.p p*B i p)+2*A.ρ p*(∑i,d μ i P p*B i p)+
        2*A.ρ p*(∑i,d μ i A.p p*DB i p)
    change (∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p)-
      (2*v p*(∑i,d μ i A.p p*B i p)+2*A.ρ p*(∑i,(d μ i P p*B i p+d μ i A.p p*DB i p)))=0 at DY
    simp only [Fin.sum_univ_two] at DY ⊢
    linarith only [DY]
  · change laplacian μ s p+2*(∑i:Fin 2,(d μ i A.p p*d μ i P p+B i p*DB i p))+
      2*L p*(s p-P p)=0
    change (laplacian μ s p+2*(∑i,d μ i A.p p*d μ i P p))+
      (2*(∑i,B i p*DB i p)+2*L p*(s p-P p))=0 at DQ
    simp only [Fin.sum_univ_two] at DQ ⊢
    linarith only [DQ]

theorem parameterCovariantEquations {t:ℝ}{p:OrbitPlane}(hp:(t,p)∈U)
    (hρ:0<F.ρ (t,p))
    (hbase:TargetEquationsAt μ (F.slice t) p)
    (he:F.TargetResidualRateZero μ t p):
    EquationsAt μ (variationFields (F.slice t) (F.P t) (F.Z t) (F.s t) (F.v t)) p:=by
  have r0:=rs.contDiffAt (ho.mem_nhds hp)
  have p0:=ps.contDiffAt (ho.mem_nhds hp)
  have y0:=Ys.contDiffAt (ho.mem_nhds hp)
  have P0:ContDiffAt ℝ ∞ (F.P t) p:=parameterRate_smoothAt p0
  have Z0:ContDiffAt ℝ ∞ (F.Z t) p:=by
    unfold Z
    exact (contDiffAt_const.mul (Real.contDiff_exp.comp_contDiffAt p
      (contDiffAt_const.mul (jointSlice_space_smooth p0)))).mul (parameterRate_smoothAt y0)
  exact direct_to_covariant μ (F.slice t) hρ (jointSlice_space_smooth r0)
    (jointSlice_space_smooth p0) (jointSlice_space_smooth y0) P0 Z0 (parameterRate_smoothAt r0) hbase
    (F.parameterDirectEquations μ ho rs ps qs Ys hp he)

end JointTarget

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
