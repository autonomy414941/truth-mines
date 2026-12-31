/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConformalGaugeTarget
public import TruthMines.Results.KerrDeSitterUniqueness.RouthianCovariantVariation
import Mathlib.Tactic

/-! # Pure conformal gauge is a genuine linearized solution

The four actual residuals transform with conformal weight two.
Their infinitesimal gauge derivatives are therefore zero on a
background solution. All quantities here are the previously
defined direct linearized expressions, not a separate proxy.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(G:ConformalGauge)(A:TargetBackground)

theorem pureGauge_directEquations {U:Set OrbitPlane}(ho:IsOpen U)(hcr:GaugeCR μ G U)
    (rs:ContDiffOn ℝ ∞ A.ρ U)(ps:ContDiffOn ℝ ∞ A.p U)
    (qs:ContDiffOn ℝ ∞ A.q U)(Ys:ContDiffOn ℝ ∞ A.Y U)
    (he:∀p∈U,TargetEquationsAt μ A p){p:OrbitPlane}(hp:p∈U):
    DirectEquationsAt μ A (gaugeP μ G A) (gaugeZ μ G A) (gaugeS μ G A) (gaugeV μ G A) p:=by
  let α:=gaugeDilation μ G
  let L:=targetPotential A
  let P:=gaugeP μ G A
  let Z:=gaugeZ μ G A
  let s:=gaugeS μ G A
  let v:=gaugeV μ G A
  let B:=targetB μ A
  let X:=fun i=>d μ i A.p
  let DB:=BVariation μ A P Z
  let N:=fun q=>∑i,(B i q)^2
  let M:=fun q=>∑i,(X i q)^2
  let K:=fun q=>∑i,X i q*B i q
  let WP:=fun i q=>A.ρ q*X i q
  let WY:=fun i q=>A.ρ q*B i q
  let drift:=gaugeDrift μ G
  have r0:=rs.contDiffAt (ho.mem_nhds hp)
  have p0:=ps.contDiffAt (ho.mem_nhds hp)
  have q0:=qs.contDiffAt (ho.mem_nhds hp)
  have y0:=Ys.contDiffAt (ho.mem_nhds hp)
  have Ls:ContDiffAt ℝ ∞ L p:=targetPotential_smoothAt A p0 q0
  have Xs(i:Fin 2):ContDiffOn ℝ ∞ (X i) U:=d_smoothOn μ i ho ps
  have Bs(i:Fin 2):ContDiffOn ℝ ∞ (B i) U:=fun q hq=>
    (targetB_smoothAt μ A i (ps.contDiffAt (ho.mem_nhds hq))
      (Ys.contDiffAt (ho.mem_nhds hq))).contDiffWithinAt
  have Xd(i:Fin 2):DifferentiableAt ℝ (X i) p:=((Xs i).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have Bd(i:Fin 2):DifferentiableAt ℝ (B i) p:=((Bs i).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have B0(i:Fin 2):DB i p=gaugeCovector μ G B i p:=gaugeBVariation_eq μ G A i p0 y0
  have X0(i:Fin 2):d μ i P p=gaugeCovector μ G X i p:=(gaugeCovector_gradient μ G i p0).symm
  have L0:2*L p*(s p-P p)=drift L p+2*α p*L p:=gaugePotentialVariation_eq μ G A p0 q0
  have NP:2*(∑i,B i p*DB i p)=drift N p+2*α p*N p:=by
    have H:=gaugeCovector_dot μ G hcr hp Bd Bd
    simp_rw [←B0] at H
    simp only [N,pow_two,Fin.sum_univ_two] at H ⊢
    linear_combination H
  have MP:2*(∑i,X i p*d μ i P p)=drift M p+2*α p*M p:=by
    have H:=gaugeCovector_dot μ G hcr hp Xd Xd
    simp_rw [←X0] at H
    simp only [M,pow_two,Fin.sum_univ_two] at H ⊢
    linear_combination H
  have KP:(∑i,(d μ i P p*B i p+X i p*DB i p))=drift K p+2*α p*K p:=by
    have H:=gaugeCovector_dot μ G hcr hp Xd Bd
    simpa only [←X0,←B0] using H
  have Vlap:laplacian μ v p=drift (laplacian μ A.ρ) p+2*α p*laplacian μ A.ρ p:=
    gaugeDrift_laplacian μ G ho hcr rs hp
  have Slap:laplacian μ s p=drift (laplacian μ A.q) p+2*α p*laplacian μ A.q p:=by
    have da:ContDiffOn ℝ ∞ α U:=fun q _=>
      (d_smoothAt μ 0 (G.us.contDiffAt (x:=q))).contDiffWithinAt
    have E(i:Fin 2):d μ i s=ᶠ[𝓝 p] fun q=>d μ i (drift A.q) q+d μ i α q:=by
      filter_upwards [ho.mem_nhds hp] with q hq
      exact d_sumTwo μ i (f:=drift A.q) (g:=α)
        ((gaugeDrift_smoothAt μ G (qs.contDiffAt (ho.mem_nhds hq))).differentiableAt (by simp))
        ((da.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))
    have S(i:Fin 2):d μ i (d μ i s) p=
        d μ i (d μ i (drift A.q)) p+d μ i (d μ i α) p:=by
      rw [d_local_eq μ i (E i),d_sumTwo μ i (f:=d μ i (drift A.q)) (g:=d μ i α)
        ((d_smoothAt μ i (gaugeDrift_smoothAt μ G q0)).differentiableAt (by simp))
        ((d_smoothAt μ i (da.contDiffAt (ho.mem_nhds hp))).differentiableAt (by simp))]
    have H:laplacian μ s p=laplacian μ (drift A.q) p+laplacian μ α p:=by
      unfold laplacian divergence
      simp only [Fin.sum_univ_two,S]
      ring
    rw [H,gaugeDrift_laplacian μ G ho hcr qs hp,gauge_dilation_harmonic μ G ho hcr hp,add_zero]
  have DP:(∑i,d μ i (fun q=>v q*X i q+A.ρ q*d μ i P q) p)=
      drift (targetDivergence μ A) p+2*α p*targetDivergence μ A p:=by
    have H:=gaugeCovector_divergence μ G ho hcr (W:=WP) (fun i=>rs.mul (Xs i)) hp
    have E:(∑i,d μ i (fun q=>v q*X i q+A.ρ q*d μ i P q) p)=
        divergence μ (gaugeCovector μ G WP) p:=by
      unfold divergence
      apply Finset.sum_congr rfl
      intro i _
      apply d_local_eq μ i
      filter_upwards [ho.mem_nhds hp] with q hq
      exact gaugePFlux_eq μ G A ho rs ps i hq
    rw [E]
    exact H
  have DY:(∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p)=
      drift (divergence μ WY) p+2*α p*divergence μ WY p:=by
    have H:=gaugeCovector_divergence μ G ho hcr (W:=WY) (fun i=>rs.mul (Bs i)) hp
    have E:(∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p)=
        divergence μ (gaugeCovector μ G WY) p:=by
      unfold divergence
      apply Finset.sum_congr rfl
      intro i _
      apply d_local_eq μ i
      filter_upwards [ho.mem_nhds hp] with q hq
      exact gaugeYFlux_eq μ G A ho rs ps Ys i hq
    rw [E]
    exact H
  have Nd:DifferentiableAt ℝ N p:=by
    unfold N
    simp only [Fin.sum_univ_two]
    exact ((Bd 0).pow 2).add ((Bd 1).pow 2)
  have Md:DifferentiableAt ℝ M p:=by
    unfold M
    simp only [Fin.sum_univ_two]
    exact ((Xd 0).pow 2).add ((Xd 1).pow 2)
  have Kd:DifferentiableAt ℝ K p:=by
    unfold K
    simp only [Fin.sum_univ_two]
    exact ((Xd 0).mul (Bd 0)).add ((Xd 1).mul (Bd 1))
  have rd:=r0.differentiableAt (by simp)
  have ld:=Ls.differentiableAt (by simp)
  have Hρ:drift (laplacian μ A.ρ) p= -2*(drift L p*A.ρ p+L p*v p):=by
    have E:laplacian μ A.ρ=ᶠ[𝓝 p] fun q=> -2*(L q*A.ρ q):=by
      filter_upwards [ho.mem_nhds hp] with q hq
      linarith only [(he q hq).1]
    dsimp only [drift]
    rw [gaugeDrift_local_eq μ G E,gaugeDrift_scale μ G (-2) (f:=fun q=>L q*A.ρ q) (ld.mul rd),
      gaugeDrift_product μ G (f:=L) (g:=A.ρ) ld rd]
    rfl
  have HP:drift (targetDivergence μ A) p=
      -(v p*(2*N p+L p)+A.ρ p*(2*drift N p+drift L p)):=by
    have E:targetDivergence μ A=ᶠ[𝓝 p] fun q=> -1*(A.ρ q*(2*N q+L q)):=by
      filter_upwards [ho.mem_nhds hp] with q hq
      have H:=(he q hq).2.1
      change targetDivergence μ A q= -A.ρ q*(2*N q+L q) at H
      rw [H]
      ring
    have N2:DifferentiableAt ℝ (fun q=>2*N q) p:=(differentiableAt_const (c:=(2:ℝ))).mul Nd
    have NL:DifferentiableAt ℝ (fun q=>2*N q+L q) p:=N2.add ld
    dsimp only [drift]
    rw [gaugeDrift_local_eq μ G E,gaugeDrift_scale μ G (-1) (f:=fun q=>A.ρ q*(2*N q+L q)) (rd.mul NL),
      gaugeDrift_product μ G (f:=A.ρ) (g:=fun q=>2*N q+L q) rd NL,
      gaugeDrift_sum μ G (f:=fun q=>2*N q) (g:=L) N2 ld,gaugeDrift_scale μ G 2 Nd]
    change _= -(drift A.ρ p*(2*N p+L p)+A.ρ p*(2*drift N p+drift L p))
    ring
  have HY:drift (divergence μ WY) p=2*(v p*K p+A.ρ p*drift K p):=by
    have E:divergence μ WY=ᶠ[𝓝 p] fun q=>2*(A.ρ q*K q):=by
      filter_upwards [ho.mem_nhds hp] with q hq
      have H:=(he q hq).2.2.1
      change divergence μ WY q=2*A.ρ q*K q at H
      linarith only [H]
    dsimp only [drift]
    rw [gaugeDrift_local_eq μ G E,gaugeDrift_scale μ G 2 (f:=fun q=>A.ρ q*K q) (rd.mul Kd),gaugeDrift_product μ G (f:=A.ρ) (g:=K) rd Kd]
    rfl
  have HQ:drift (laplacian μ A.q) p= -drift M p-drift N p-drift L p:=by
    have E:laplacian μ A.q=ᶠ[𝓝 p] fun q=> -1*(M q+N q+L q):=by
      filter_upwards [ho.mem_nhds hp] with q hq
      have H:=(he q hq).2.2.2
      simp only [M,N,Fin.sum_univ_two] at H ⊢
      linarith
    dsimp only [drift]
    rw [gaugeDrift_local_eq μ G E,gaugeDrift_scale μ G (-1) (f:=fun q=>M q+N q+L q) ((Md.add Nd).add ld),
      gaugeDrift_sum μ G (f:=fun q=>M q+N q) (g:=L) (Md.add Nd) ld,gaugeDrift_sum μ G (f:=M) (g:=N) Md Nd]
    ring
  change DirectEquationsAt μ A P Z s v p
  unfold DirectEquationsAt
  refine ⟨?_,?_,?_,?_⟩
  · change laplacian μ v p+2*L p*v p+4*L p*A.ρ p*(s p-P p)=0
    calc _=laplacian μ v p+2*L p*v p+2*A.ρ p*(2*L p*(s p-P p)):=by ring
      _=2*α p*(laplacian μ A.ρ p+2*L p*A.ρ p):=by rw [Vlap,Hρ,L0];ring
      _=0:=by rw [(he p hp).1,mul_zero]
  · change (∑i,d μ i (fun q=>v q*X i q+A.ρ q*d μ i P q) p)+
      v p*(2*N p+L p)+A.ρ p*(4*(∑i,B i p*DB i p)+2*L p*(s p-P p))=0
    calc _=(∑i,d μ i (fun q=>v q*X i q+A.ρ q*d μ i P q) p)+
        v p*(2*N p+L p)+A.ρ p*(2*(2*(∑i,B i p*DB i p))+2*L p*(s p-P p)):=by ring
      _=2*α p*(targetDivergence μ A p+A.ρ p*(2*N p+L p)):=by rw [DP,HP,NP,L0];ring
      _=0:=by
        have H:targetDivergence μ A p= -A.ρ p*(2*N p+L p):=(he p hp).2.1
        rw [H]
        ring
  · change (∑i,d μ i (fun q=>v q*B i q+A.ρ q*DB i q) p)=
      2*v p*K p+2*A.ρ p*(∑i,d μ i P p*B i p)+2*A.ρ p*(∑i,X i p*DB i p)
    rw [DY,HY,show divergence μ WY p=2*A.ρ p*K p from (he p hp).2.2.1]
    have H:=KP
    simp only [Fin.sum_univ_two] at H ⊢
    linear_combination -(2*A.ρ p)*H
  · change laplacian μ s p+2*(∑i:Fin 2,(X i p*d μ i P p+B i p*DB i p))+
      2*L p*(s p-P p)=0
    calc
      _=laplacian μ s p+2*(∑i,X i p*d μ i P p)+2*(∑i,B i p*DB i p)+2*L p*(s p-P p):=by
        simp only [Fin.sum_univ_two]
        ring
      _=2*α p*(laplacian μ A.q p+M p+N p+L p):=by rw [Slap,HQ,MP,NP,L0];ring
      _=0:=by
        have H:= (he p hp).2.2.2
        simp only [M,N,Fin.sum_univ_two] at H ⊢
        linear_combination 2*α p*H

theorem pureGauge_covariantEquations {U:Set OrbitPlane}(ho:IsOpen U)(hcr:GaugeCR μ G U)
    (rs:ContDiffOn ℝ ∞ A.ρ U)(ps:ContDiffOn ℝ ∞ A.p U)
    (qs:ContDiffOn ℝ ∞ A.q U)(Ys:ContDiffOn ℝ ∞ A.Y U)
    (he:∀p∈U,TargetEquationsAt μ A p){p:OrbitPlane}(hp:p∈U)(hρ:0<A.ρ p):
    EquationsAt μ (variationFields A (gaugeP μ G A) (gaugeZ μ G A) (gaugeS μ G A) (gaugeV μ G A)) p:=by
  have r0:=rs.contDiffAt (ho.mem_nhds hp)
  have p0:=ps.contDiffAt (ho.mem_nhds hp)
  have y0:=Ys.contDiffAt (ho.mem_nhds hp)
  exact direct_to_covariant μ A hρ r0 p0 y0 (gaugeDrift_smoothAt μ G p0) (gaugeZ_smoothAt μ G A p0 y0)
    (gaugeDrift_smoothAt μ G r0) (he p hp) (pureGauge_directEquations μ G A ho hcr rs ps qs Ys he hp)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
