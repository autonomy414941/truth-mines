/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetBackground
import Mathlib.Tactic

/-! # The actual longitudinal translation variation

Differentiating the true target equations in the physical
longitudinal direction yields the four unconjugated scalar
linearized equations. In particular the twist variation is
the derivative of the original weighted one-form, not an
independent vector field. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)

theorem d_smoothOn (i:Fin 2){U:Set OrbitPlane}(ho:IsOpen U)
    {f:OrbitPlane→ℝ}(hf:ContDiffOn ℝ ∞ f U):ContDiffOn ℝ ∞ (d μ i f) U:=
  fun _ hz=>(d_smoothAt μ i (hf.contDiffAt (ho.mem_nhds hz))).contDiffWithinAt

theorem d_finSum (i:Fin 2){f:Fin 2→OrbitPlane→ℝ}{z:OrbitPlane}
    (h:∀j,DifferentiableAt ℝ (f j) z):
    d μ i (fun q=>∑j,f j q) z=∑j,d μ i (f j) z:=by
  simp only [Fin.sum_univ_two]
  exact d_sumTwo μ i (h 0) (h 1)

private theorem d_divergence_commute {U:Set OrbitPlane}(ho:IsOpen U)
    {f:Fin 2→OrbitPlane→ℝ}(fs:∀i,ContDiffOn ℝ ∞ (f i) U)
    {z:OrbitPlane}(hz:z∈U):
    d μ 0 (fun q=>∑i,d μ i (f i) q) z=∑i,d μ i (d μ 0 (f i)) z:=by
  have S(i:Fin 2):ContDiffAt ℝ ∞ (f i) z:=(fs i).contDiffAt (ho.mem_nhds hz)
  rw [d_finSum μ 0 (fun i=>(d_smoothAt μ i (S i)).differentiableAt (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact d_commute μ 0 i (S i)

theorem d_laplacian_translation {U:Set OrbitPlane}(ho:IsOpen U){f:OrbitPlane→ℝ}
    (fs:ContDiffOn ℝ ∞ f U){z:OrbitPlane}(hz:z∈U):
    d μ 0 (laplacian μ f) z=laplacian μ (d μ 0 f) z:=by
  unfold laplacian divergence
  rw [d_divergence_commute μ ho (fun i=>d_smoothOn μ i ho fs) hz]
  apply Finset.sum_congr rfl
  intro i _
  apply d_local_eq μ i
  filter_upwards [ho.mem_nhds hz] with q hq
  exact d_commute μ 0 i (fs.contDiffAt (ho.mem_nhds hq))

theorem d_weightedDivergence_translation {U:Set OrbitPlane}(ho:IsOpen U)
    {ρ:OrbitPlane→ℝ}{w:Fin 2→OrbitPlane→ℝ}(rs:ContDiffOn ℝ ∞ ρ U)
    (ws:∀i,ContDiffOn ℝ ∞ (w i) U){z:OrbitPlane}(hz:z∈U):
    d μ 0 (fun q=>∑i,d μ i (fun p=>ρ p*w i p) q) z=
      ∑i,d μ i (fun p=>d μ 0 ρ p*w i p+ρ p*d μ 0 (w i) p) z:=by
  rw [d_divergence_commute μ ho (fun i=>rs.mul (ws i)) hz]
  apply Finset.sum_congr rfl
  intro i _
  apply d_local_eq μ i
  filter_upwards [ho.mem_nhds hz] with q hq
  exact d_product μ 0 ((rs.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))
    (((ws i).contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))

theorem d_product_sum (j:Fin 2){f g:Fin 2→OrbitPlane→ℝ}{z:OrbitPlane}
    (fs:∀i,DifferentiableAt ℝ (f i) z)(gs:∀i,DifferentiableAt ℝ (g i) z):
    d μ j (fun q=>∑i,f i q*g i q) z=
      ∑i,(d μ j (f i) z*g i z+f i z*d μ j (g i) z):=by
  have D(i:Fin 2):DifferentiableAt ℝ (fun q=>f i q*g i q) z:=(fs i).mul (gs i)
  rw [d_finSum μ j D]
  apply Finset.sum_congr rfl
  intro i _
  exact d_product μ j (fs i) (gs i)

theorem d_square_sum (j:Fin 2){f:Fin 2→OrbitPlane→ℝ}{z:OrbitPlane}
    (fs:∀i,DifferentiableAt ℝ (f i) z):
    d μ j (fun q=>∑i,(f i q)^2) z=2*(∑i,f i z*d μ j (f i) z):=by
  have E:(fun q=>∑i,(f i q)^2)=fun q=>∑i,f i q*f i q:=by funext q; simp only [pow_two]
  rw [E,d_product_sum μ j fs fs]
  simp only [Fin.sum_univ_two]
  ring

variable (A:TargetBackground)

def variationFields (P Z s v:OrbitPlane→ℝ):Fields where
  ρ:=A.ρ
  p:=A.p
  Y:=A.Y
  Λpot:=targetPotential A
  P:=P
  Z:=Z
  s:=s
  v:=v

def BVariation (P Z:OrbitPlane→ℝ)(i:Fin 2)(z:OrbitPlane):ℝ:=
  d μ i Z z+2*d μ i A.p z*Z z-2*targetB μ A i z*P z

def DirectEquationsAt (P Z s v:OrbitPlane→ℝ)(z:OrbitPlane):Prop:=
    laplacian μ v z+2*targetPotential A z*v z+
      4*targetPotential A z*A.ρ z*(s z-P z)=0 ∧
    (∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) z)+
      v z*(2*(∑i,(targetB μ A i z)^2)+targetPotential A z)+
      A.ρ z*(4*(∑i,targetB μ A i z*BVariation μ A P Z i z)+
        2*targetPotential A z*(s z-P z))=0 ∧
    (∑i,d μ i (fun q=>v q*targetB μ A i q+A.ρ q*BVariation μ A P Z i q) z)=
      2*v z*(∑i,d μ i A.p z*targetB μ A i z)+
      2*A.ρ z*(∑i,d μ i P z*targetB μ A i z)+
      2*A.ρ z*(∑i,d μ i A.p z*BVariation μ A P Z i z) ∧
    laplacian μ s z+2*(∑i,
      (d μ i A.p z*d μ i P z+targetB μ A i z*BVariation μ A P Z i z))+
      2*targetPotential A z*(s z-P z)=0

def translationFields:Fields:=
  variationFields A (d μ 0 A.p) (targetB μ A 0) (d μ 0 A.q) (d μ 0 A.ρ)

theorem translation_BVariation (i:Fin 2){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    d μ 0 (targetB μ A i) z=BVariation μ A (d μ 0 A.p) (targetB μ A 0) i z:=by
  have H:=targetB_curl μ A 0 i ps Ys
  unfold BVariation
  linarith only [H]

theorem translation_directEquations {U:Set OrbitPlane}(ho:IsOpen U)
    (ρs:ContDiffOn ℝ ∞ A.ρ U)(ps:ContDiffOn ℝ ∞ A.p U)
    (qs:ContDiffOn ℝ ∞ A.q U)(Ys:ContDiffOn ℝ ∞ A.Y U)
    (he:∀q∈U,TargetEquationsAt μ A q){z:OrbitPlane}(hz:z∈U):
    DirectEquationsAt μ A (d μ 0 A.p) (targetB μ A 0) (d μ 0 A.q) (d μ 0 A.ρ) z:=by
  let P:=d μ 0 A.p
  let Z:=targetB μ A 0
  let s:=d μ 0 A.q
  let v:=d μ 0 A.ρ
  let L:=targetPotential A
  let B:=targetB μ A
  let DB:=BVariation μ A P Z
  have rs:=ρs.contDiffAt (ho.mem_nhds hz)
  have p0:=ps.contDiffAt (ho.mem_nhds hz)
  have q0:=qs.contDiffAt (ho.mem_nhds hz)
  have y0:=Ys.contDiffAt (ho.mem_nhds hz)
  have Ls:ContDiffAt ℝ ∞ L z:=targetPotential_smoothAt A p0 q0
  have Bs(i:Fin 2):ContDiffAt ℝ ∞ (B i) z:=targetB_smoothAt μ A i p0 y0
  have bS(i:Fin 2):ContDiffOn ℝ ∞ (B i) U:=fun q hq=>
    (targetB_smoothAt μ A i (ps.contDiffAt (ho.mem_nhds hq))
      (Ys.contDiffAt (ho.mem_nhds hq))).contDiffWithinAt
  have piS(i:Fin 2):ContDiffAt ℝ ∞ (d μ i A.p) z:=d_smoothAt μ i p0
  have Bd(i:Fin 2):DifferentiableAt ℝ (B i) z:=(Bs i).differentiableAt (by simp)
  have pid(i:Fin 2):DifferentiableAt ℝ (d μ i A.p) z:=(piS i).differentiableAt (by simp)
  have rd:=rs.differentiableAt (by simp)
  have ld:=Ls.differentiableAt (by simp)
  have l0:d μ 0 L z=2*L z*(s z-P z):=targetPotential_rate μ A 0 p0 q0
  have B0(i:Fin 2):d μ 0 (B i) z=DB i z:=translation_BVariation μ A i p0 y0
  have pD(i:Fin 2):d μ 0 (d μ i A.p) z=d μ i P z:=d_commute μ 0 i p0
  have N:ContDiffAt ℝ ∞ (fun q=>∑i,(B i q)^2) z:=by
    simp only [Fin.sum_univ_two]
    exact ((Bs 0).pow 2).add ((Bs 1).pow 2)
  have M:ContDiffAt ℝ ∞ (fun q=>∑i,(d μ i A.p q)^2) z:=by
    simp only [Fin.sum_univ_two]
    exact ((piS 0).pow 2).add ((piS 1).pow 2)
  have T:ContDiffAt ℝ ∞ (fun q=>∑i,d μ i A.p q*B i q) z:=by
    simp only [Fin.sum_univ_two]
    exact ((piS 0).mul (Bs 0)).add ((piS 1).mul (Bs 1))
  have hρ:(laplacian μ A.ρ)=ᶠ[𝓝 z] fun q=> -(2*L q*A.ρ q):=by
    filter_upwards [ho.mem_nhds hz] with q hq
    have H:laplacian μ A.ρ q+2*L q*A.ρ q=0:=(he q hq).1
    linarith
  have Dρ:=d_local_eq μ 0 hρ
  rw [d_laplacian_translation μ ho ρs hz] at Dρ
  have Rhsρ:(fun q=> -(2*L q*A.ρ q))=fun q=> -2*(L q*A.ρ q):=by funext q;ring
  have lrD:DifferentiableAt ℝ (fun q=>L q*A.ρ q) z:=ld.mul rd
  rw [Rhsρ,d_scale μ 0 (-2) lrD,d_product μ 0 ld rd,l0] at Dρ
  have hp:(fun q=>targetDivergence μ A q)=ᶠ[𝓝 z]
      fun q=> -A.ρ q*(2*(∑i,(B i q)^2)+L q):=by
    filter_upwards [ho.mem_nhds hz] with q hq using (he q hq).2.1
  have Dp:=d_local_eq μ 0 hp
  unfold targetDivergence at Dp
  rw [d_weightedDivergence_translation μ ho ρs (fun i=>d_smoothOn μ i ho ps) hz] at Dp
  have pFlux(i:Fin 2):
      d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ 0 (d μ i A.p) q) z=
      d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) z:=by
    apply d_local_eq μ i
    filter_upwards [ho.mem_nhds hz] with q hq
    rw [d_commute μ 0 i (ps.contDiffAt (ho.mem_nhds hq))]
  have PF:(∑i,d μ i (fun q=>d μ 0 A.ρ q*d μ i A.p q+A.ρ q*d μ 0 (d μ i A.p) q) z)=
      ∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) z:=
    Finset.sum_congr rfl (fun i _=>pFlux i)
  rw [PF] at Dp
  have RhsP:(fun q=> -A.ρ q*(2*(∑i,(B i q)^2)+L q))=
      fun q=> -1*(A.ρ q*(2*(∑i,(B i q)^2)+L q)):=by funext q;ring
  have Nd:DifferentiableAt ℝ (fun q=>∑i,(B i q)^2) z:=N.differentiableAt (by simp)
  have N2:DifferentiableAt ℝ (fun q=>2*(∑i,(B i q)^2)) z:=
    (differentiableAt_const (c:=(2:ℝ))).mul Nd
  have NL:DifferentiableAt ℝ (fun q=>2*(∑i,(B i q)^2)+L q) z:=N2.add ld
  have rNL:DifferentiableAt ℝ (fun q=>A.ρ q*(2*(∑i,(B i q)^2)+L q)) z:=rd.mul NL
  rw [RhsP,d_scale μ 0 (-1) rNL,d_product μ 0 rd NL,
    d_sumTwo μ 0 N2 ld,d_scale μ 0 2 Nd,d_square_sum μ 0 Bd,l0] at Dp
  simp only [B0] at Dp
  have hY:(fun q=>∑i,d μ i (fun p=>A.ρ p*B i p) q)=ᶠ[𝓝 z]
      fun q=>2*A.ρ q*(∑i,d μ i A.p q*B i q):=by
    filter_upwards [ho.mem_nhds hz] with q hq using (he q hq).2.2.1
  have DY:=d_local_eq μ 0 hY
  rw [d_weightedDivergence_translation μ ho ρs bS hz] at DY
  have YFlux(i:Fin 2):
      d μ i (fun q=>v q*B i q+A.ρ q*d μ 0 (B i) q) z=
      d μ i (fun q=>v q*B i q+A.ρ q*DB i q) z:=by
    apply d_local_eq μ i
    filter_upwards [ho.mem_nhds hz] with q hq
    rw [translation_BVariation μ A i (ps.contDiffAt (ho.mem_nhds hq))
      (Ys.contDiffAt (ho.mem_nhds hq))]
  have YF:(∑i,d μ i (fun q=>d μ 0 A.ρ q*B i q+A.ρ q*d μ 0 (B i) q) z)=
      ∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) z:=
    Finset.sum_congr rfl (fun i _=>YFlux i)
  rw [YF] at DY
  have RhsY:(fun q=>2*A.ρ q*(∑i,d μ i A.p q*B i q))=
      fun q=>2*(A.ρ q*(∑i,d μ i A.p q*B i q)):=by funext q;ring
  have Td:DifferentiableAt ℝ (fun q=>∑i,d μ i A.p q*B i q) z:=T.differentiableAt (by simp)
  have rT:DifferentiableAt ℝ (fun q=>A.ρ q*(∑i,d μ i A.p q*B i q)) z:=rd.mul Td
  rw [RhsY,d_scale μ 0 2 rT,d_product μ 0 rd Td,d_product_sum μ 0 pid Bd] at DY
  simp only [B0,pD] at DY
  have hq:(laplacian μ A.q)=ᶠ[𝓝 z]
      fun q=> -(∑i:Fin 2,((d μ i A.p q)^2+(B i q)^2))-L q:=by
    filter_upwards [ho.mem_nhds hz] with q hq using (he q hq).2.2.2
  have Dq:=d_local_eq μ 0 hq
  have RhsQ:(fun q=> -(∑i:Fin 2,((d μ i A.p q)^2+(B i q)^2))-L q)=
      fun q=> -1*((∑i,(d μ i A.p q)^2)+(∑i,(B i q)^2))-L q:=by
    funext q
    simp only [Fin.sum_univ_two]
    ring
  have Md:DifferentiableAt ℝ (fun q=>∑i,(d μ i A.p q)^2) z:=M.differentiableAt (by simp)
  have MN:DifferentiableAt ℝ (fun q=>(∑i,(d μ i A.p q)^2)+(∑i,(B i q)^2)) z:=Md.add Nd
  have negMN:DifferentiableAt ℝ (fun q=> -1*((∑i,(d μ i A.p q)^2)+(∑i,(B i q)^2))) z:=
    (differentiableAt_const (c:=(-1:ℝ))).mul MN
  rw [d_laplacian_translation μ ho qs hz,RhsQ,d_difference μ 0 negMN ld,
    d_scale μ 0 (-1) MN,d_sumTwo μ 0 Md Nd,
    d_square_sum μ 0 pid,d_square_sum μ 0 Bd,l0] at Dq
  simp only [B0,pD] at Dq
  change DirectEquationsAt μ A P Z s v z
  unfold DirectEquationsAt
  refine ⟨?_,?_,?_,?_⟩
  · change laplacian μ v z+2*L z*v z+4*L z*A.ρ z*(s z-P z)=0
    linarith only [Dρ]
  · change (∑i,d μ i (fun q=>v q*d μ i A.p q+A.ρ q*d μ i P q) z)+
      v z*(2*(∑i,(B i z)^2)+L z)+A.ρ z*(4*(∑i,B i z*DB i z)+2*L z*(s z-P z))=0
    linarith only [Dp]
  · change (∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) z)=
      2*v z*(∑i,d μ i A.p z*B i z)+2*A.ρ z*(∑i,d μ i P z*B i z)+
        2*A.ρ z*(∑i,d μ i A.p z*DB i z)
    simp only [Fin.sum_univ_two] at DY ⊢
    linarith only [DY]
  · change laplacian μ s z+2*(∑i:Fin 2,(d μ i A.p z*d μ i P z+B i z*DB i z))+
      2*L z*(s z-P z)=0
    simp only [Fin.sum_univ_two] at Dq ⊢
    linarith only [Dq]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
