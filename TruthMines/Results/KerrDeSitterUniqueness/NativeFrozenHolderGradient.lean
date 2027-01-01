/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFrozenHolderBallDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCampanatoIteration
import Mathlib.Tactic

/-! # Local Hölder representative of the genuine weak gradient

Ambrosio (2009--2010), §10.3/§10.5. First iterate the gradient
energy with exponent 3−α, then the oscillation with exponent
3+α. The existing Campanato representative theorem gives an
actual Hölder α/2 gradient and hence an a.e. finite bound on a
smaller closed ball. Only after this derived bound is available
does the second oscillation iteration reach 3+2α.

The output is the Hölder representative of the weak gradient,
not an assumed differentiable representative of the original
function. The local radius is selected using only the ellipticity,
coefficient modulus, exponent and original radius. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.Campanato

namespace TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def en (d:E3→E3)(x:E3)(r:ℝ):ℝ:=∫z in closedBall x r,‖d z‖^2

private theorem en_nonneg (d:E3→E3)(x:E3)(r:ℝ):0≤en d x r:=
  integral_nonneg fun _=>sq_nonneg _

private theorem en_mono {d:E3→E3}{x:E3}{ρ R:ℝ}(hρR:ρ≤R)
    (hd:MemLp d 2 (volume.restrict (closedBall x R))):
    en d x ρ≤en d x R:=
  setIntegral_mono_set hd.norm.integrable_sq
    (Eventually.of_forall fun _=>sq_nonneg _) (closedBall_subset_closedBall hρR).eventuallySubset

private theorem local_ball_in_ball {c x:E3}{R T r:ℝ}
    (hx:x∈closedBall c T)(hr:r≤T)(hT:2*T<R):
    closedBall x r⊆ball c R:=by
  intro z hz
  apply mem_ball.mpr
  have h1:=mem_closedBall.mp hx
  have h2:=mem_closedBall.mp hz
  linarith [dist_triangle z x c]

private theorem local_ball_in_closedBall {c x:E3}{S T r:ℝ}
    (hx:x∈closedBall c T)(hr:r≤4*T)(hT:5*T≤S):
    closedBall x r⊆closedBall c S:=by
  intro z hz
  apply mem_closedBall.mpr
  have h1:=mem_closedBall.mp hx
  have h2:=mem_closedBall.mp hz
  linarith [dist_triangle z x c]

private theorem real_ball_volume_three {x:E3}{r:ℝ}(hr:0≤r):
    volume.real (closedBall x r)=(4*Real.pi/3)*r^3:=by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem en_bound_of_ae {d:E3→E3}{x:E3}{r W:ℝ}
    (hr:0<r)(_hW:0≤W)(hd:MemLp d 2 (volume.restrict (closedBall x r)))
    (hb:∀ᵐ z∂volume.restrict (closedBall x r),‖d z‖≤W):
    en d x r≤(4*Real.pi/3)*W^2*r^3:=by
  let μ:=volume.restrict (closedBall x r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have H:(∫z,‖d z‖^2 ∂μ)≤∫_,W^2 ∂μ:=
    integral_mono_ae hd.norm.integrable_sq (integrable_const _) (by
      filter_upwards [hb] with z hz
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
  calc
    _≤∫_,W^2 ∂μ:=H
    _=volume.real (closedBall x r)*W^2:=by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    _=_:=by rw [real_ball_volume_three hr.le];ring

private theorem outer_decay_to_power {C T β B E r e:ℝ}
    (hC:0≤C)(hT:0<T)(hr:0<r)(hE:e≤E):
    C*((r/T)^β*e+B*r^β)≤(C*(E/T^β+B))*r^β:=by
  calc
    _≤C*((r/T)^β*E+B*r^β):=mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg (div_nonneg hr.le hT.le) _)) le_rfl) hC
    _=_:=by rw [Real.div_rpow hr.le hT.le];ring

private theorem rpow_three_eq (r:ℝ):r^(3:ℝ)=r^3:=by
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

private theorem rpow_five_eq (r:ℝ):r^(5:ℝ)=r^5:=by
  rw [show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]

private theorem ball_mean_norm_le_energy {d:E3→E3}{c:E3}{r E:ℝ}
    (hr:0<r)(hE:0≤E)(hd:MemLp d 2 (volume.restrict (closedBall c r)))
    (he:en d c r≤E):
    ‖ballL2Mean d c r‖≤Real.sqrt (E/((4*Real.pi/3)*r^3)):=by
  let μ:=volume.restrict (closedBall c r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hV:0<(4*Real.pi/3)*r^3:=by positivity
  have H:=l2Average_square_distance μ hd (0:E3)
  rw [measureReal_restrict_apply_univ] at H
  change volume.real (closedBall c r)*‖ballL2Mean d c r-0‖^2≤∫z in closedBall c r,‖d z-0‖^2 at H
  simp only [sub_zero] at H
  rw [real_ball_volume_three hr.le] at H
  apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hE hV.le)).2
  apply (le_div_iff₀ hV).2
  rw [mul_comm]
  exact H.trans he

private theorem representative_sup_le_mean_error {g d:E3→E3}{c:E3}{r β D Q:ℝ}
    (hr:0<r)(hβ:0<β)(H:ℝ≥0)
    (hh:HolderOnWith H ⟨β,hβ.le⟩ g (closedBall c r))
    (hm:dist (g c) (ballL2Mean d c r)≤D*r^β)
    (hq:‖ballL2Mean d c r‖≤Q):
    ∀z∈closedBall c r,‖g z‖≤Q+(D+(H:ℝ))*r^β:=by
  rw [dist_eq_norm] at hm
  have hcenter:‖g c‖≤Q+D*r^β:=by
    calc
      _=‖g c-ballL2Mean d c r+ballL2Mean d c r‖:=by rw [sub_add_cancel]
      _≤‖g c-ballL2Mean d c r‖+‖ballL2Mean d c r‖:=norm_add_le _ _
      _≤_:=by linarith
  intro z hz
  have hh0:=hh.dist_le_of_le hz (mem_closedBall_self hr.le) (mem_closedBall.mp hz)
  rw [dist_eq_norm] at hh0
  change ‖g z-g c‖≤(H:ℝ)*r^β at hh0
  calc
    _=‖g z-g c+g c‖:=by rw [sub_add_cancel]
    _≤‖g z-g c‖+‖g c‖:=norm_add_le _ _
    _≤_:=by nlinarith

set_option maxHeartbeats 1500000 in
/-- Genuine local scalar weak-gradient Hölder regularity in
dimension three for a uniformly positive scalar coefficient and
Hölder divergence forcing. No a priori boundedness or continuity
of the weak gradient is required. The radius depends only on the
original radius, ellipticity, coefficient Hölder constant and
exponent; the representative's Hölder constant may depend on the
solution and forcing. -/
theorem scalar_divergence_gradient_holder_local_three_uniform {R0 α lam M:ℝ}
    (hR0:0<R0)(hα:0<α)(hα1:α<1)(hlam:0<lam)(hM:0≤M)(c:E3)(A B:ℝ≥0):
    ∃τ∈Ioo (0:ℝ) R0,∀Ebar≥0,∃W≥0,∃H:ℝ≥0,∀(a u:E3→ℝ)(Du F:Fin 3→E3→ℝ),
      let U:=ball c R0
      AEStronglyMeasurable a (volume.restrict U)→
      (∀z∈U,|a z|≤M)→(∀z∈U,lam≤a z)→
      HolderOnWith A ⟨α,hα.le⟩ a U→
      HolderOnWith B ⟨α,hα.le⟩ (weakGradientVector3 F) U→
      HasH1GradOn U u Du→(∀i,MemLp (F i) 2 (volume.restrict U))→
      (∀φ:E3→ℝ,IsSmoothTestOn U φ→
        (∫z in U,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
          ∫z in U,∑i:Fin 3,F i z*partialDeriv i φ z)→
      (∫z in U,‖weakGradientVector3 Du z‖^2)≤Ebar→
      ∃g:E3→E3,g=ᵐ[volume.restrict (closedBall c τ)]weakGradientVector3 Du ∧
        HolderOnWith H ⟨α,hα.le⟩ g (closedBall c τ) ∧
        ∀z∈closedBall c τ,‖g z‖≤W:=by
  obtain ⟨C,hC,Hrec⟩:=scalar_frozen_holder_ball_decay_three
  let L:ℝ:=max 1 (4*C)
  let K:ℝ:=(8*C+4)/lam^2
  let V:ℝ:=4*Real.pi/3
  have hL:0≤L:=le_trans (by norm_num:0≤(1:ℝ)) (le_max_left _ _)
  have hL1:1≤L:=le_max_left _ _
  have hLC:4*C≤L:=le_max_right _ _
  have hK:0≤K:=by dsimp [K];positivity
  have hV:0≤V:=by dsimp [V];positivity
  have hb1:0<3-α:=by linarith
  have hb2:0<3+α:=by linarith
  have hb3:0<3+2*α:=by linarith
  obtain ⟨ε0,hε0,C1,hC1,I1⟩:= @campanato_decay_iteration L 3 (3-α) hL hb1 (by linarith)
  obtain ⟨ε1,hε1,C2,hC2,I2⟩:= @campanato_decay_iteration L 5 (3+α) hL hb2 (by linarith)
  obtain ⟨ε2,hε2,C3,hC3,I3⟩:= @campanato_decay_iteration L 5 (3+2*α) hL hb3 (by linarith)
  let b:ℝ:=ε0/(1+K*(A:ℝ)^2)
  have hb:0<b:=by dsimp [b];positivity
  let T:ℝ:=min (min 1 (R0/4)) (b^(1/(2*α)))
  have hT:0<T:=lt_min (lt_min (by norm_num) (by positivity)) (Real.rpow_pos_of_pos hb _)
  have hT1:T≤1:=(min_le_left _ _).trans (min_le_left _ _)
  have hTR:T≤R0/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hTb:T^(2*α)≤b:=by
    calc
      _≤(b^(1/(2*α)))^(2*α):=Real.rpow_le_rpow hT.le (min_le_right _ _) (by positivity)
      _=_:=by rw [←Real.rpow_mul hb.le,show 1/(2*α)*(2*α)=1 by field_simp [hα.ne'],Real.rpow_one]
  have hsmall:K*(A:ℝ)^2*T^(2*α)≤ε0:=by
    calc
      _≤K*(A:ℝ)^2*b:=mul_le_mul_of_nonneg_left hTb (by positivity)
      _≤(1+K*(A:ℝ)^2)*b:=by nlinarith [hb.le]
      _=_:=by dsimp [b];field_simp
  let s:=T/4
  let τ:=s/8
  have hs:0<s:=by dsimp [s];positivity
  have hτ:0<τ:=by dsimp [τ];positivity
  have hsT:s≤T:=by dsimp [s];linarith
  have hτT:τ≤T:=by dsimp [τ,s];linarith
  have hτR:τ<R0:=by linarith
  refine ⟨τ,⟨hτ,hτR⟩,?_⟩
  intro E0 hE0
  let B1:=K*V*(B:ℝ)^2
  have hB1:0≤B1:=by dsimp [B1];positivity
  let N1:=C1*(E0/T^(3-α)+B1)
  have hN1:0≤N1:=by dsimp [N1];positivity
  let B2:=K*(V*(B:ℝ)^2+(A:ℝ)^2*N1)
  have hB2:0≤B2:=by dsimp [B2];positivity
  let N2:=C2*(E0/T^(3+α)+B2)
  have hN2:0≤N2:=by dsimp [N2];positivity
  obtain ⟨D0,hD0,H0,Rep0⟩:=campanato_ball_holder_representative_three_uniform
    (F:=E3) hs (show 0<α/2 by positivity) (show α/2≤1 by linarith) hN2
  let W:=Real.sqrt (E0/(V*s^3))+(D0+(H0:ℝ))*s^(α/2)
  have hW:0≤W:=by dsimp [W];positivity
  let T3:=4*τ
  have hT3:0<T3:=by dsimp [T3];positivity
  have hT3T:T3≤T:=by dsimp [T3,τ,s];linarith
  have h5τ:5*τ≤s:=by dsimp [τ];linarith
  let B3:=K*(V*(B:ℝ)^2+(A:ℝ)^2*V*W^2)
  have hB3:0≤B3:=by dsimp [B3];positivity
  let N3:=C3*(E0/T3^(3+2*α)+B3)
  have hN3:0≤N3:=by dsimp [N3];positivity
  obtain ⟨D3,hD3,H3,Rep3⟩:=campanato_ball_holder_representative_three_uniform
    (F:=E3) hτ hα hα1.le hN3
  let Wf:=Real.sqrt (E0/(V*τ^3))+(D3+(H3:ℝ))*τ^α
  have hWf:0≤Wf:=by dsimp [Wf];positivity
  refine ⟨Wf,hWf,H3,?_⟩
  intro a u Du F U ha hab hla hA hB hu hF hweak hEbar
  let d:=weakGradientVector3 Du
  have hd:MemLp d 2 (volume.restrict U):=weakGradientVector3_memLp fun i=>(hu.2 i).1
  have hsub(x:E3)(hx:x∈closedBall c T){r:ℝ}(hr:r≤T):closedBall x r⊆U:=
    local_ball_in_ball hx hr (by linarith)
  have hmem(x:E3)(hx:x∈closedBall c T){r:ℝ}(hr:r≤T):
      MemLp d 2 (volume.restrict (closedBall x r)):=
    hd.mono_measure (Measure.restrict_mono (hsub x hx hr) le_rfl)
  have hE(x:E3)(hx:x∈closedBall c T){r:ℝ}(hr:r≤T):en d x r≤E0:=
    (setIntegral_mono_set hd.norm.integrable_sq (Eventually.of_forall fun _=>sq_nonneg _) (hsub x hx hr).eventuallySubset).trans hEbar
  have hO(x:E3)(hx:x∈closedBall c T){r:ℝ}(hr:r≤T):ballL2Oscillation d x r≤E0:=by
    refine (ballL2Oscillation_minimal (hmem x hx hr) (0:E3)).trans ?_
    simpa only [sub_zero,en] using hE x hx hr
  have enMon(x:E3)(hx:x∈closedBall c T){T':ℝ}(hT':T'≤T):
      MonotoneOn (en d x) (Ioc 0 T'):=by
    intro ρ hρ R hR hρR
    exact en_mono hρR (hmem x hx (hR.2.trans hT'))
  have oscMon(x:E3)(hx:x∈closedBall c T){T':ℝ}(hT':T'≤T):
      MonotoneOn (ballL2Oscillation d x) (Ioc 0 T'):=by
    intro ρ hρ R hR hρR
    exact ballL2Oscillation_mono (closedBall_subset_closedBall hρR) (hmem x hx (hR.2.trans hT'))
  have hraw(x:E3)(hx:x∈closedBall c T){ρ R:ℝ}(hρ:0<ρ)(hρR:ρ≤R)(hRT:R≤T):
      en d x ρ≤4*C*(ρ/R)^3*en d x R+
        K*(V*(B:ℝ)^2*R^(3+2*α)+(A:ℝ)^2*R^(2*α)*en d x R)∧
      ballL2Oscillation d x ρ≤4*C*(ρ/R)^5*ballL2Oscillation d x R+
        K*(V*(B:ℝ)^2*R^(3+2*α)+(A:ℝ)^2*R^(2*α)*en d x R):=
    Hrec U hα hlam hM a u Du F A B ha hab hla hA hB hu hF hweak x
      (hρ.trans_le hρR) (hsub x hx hRT) ρ hρ hρR
  have hrec1(x:E3)(hx:x∈closedBall c T)(ρ R:ℝ)(hρ:0<ρ)(hρR:ρ≤R)(hRT:R≤T):
      en d x ρ≤L*((ρ/R)^(3:ℝ)+ε0)*en d x R+B1*R^(3-α):=by
    have hR:=hρ.trans_le hρR
    have hR1:=hRT.trans hT1
    have h3:0≤(ρ/R)^3:=by positivity
    have hER:=en_nonneg d x R
    have H0:4*C*(ρ/R)^3*en d x R≤L*(ρ/R)^3*en d x R:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC h3) hER
    have H1:K*(A:ℝ)^2*R^(2*α)≤ε0:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRT (by positivity:0≤2*α))
        (by positivity)).trans hsmall
    have H2:K*(A:ℝ)^2*R^(2*α)*en d x R≤L*ε0*en d x R:=
      mul_le_mul_of_nonneg_right (H1.trans (le_mul_of_one_le_left hε0.le hL1)) hER
    have H3:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith:3-α≤3+2*α)) hB1
    rw [rpow_three_eq]
    have H4:=(hraw x hx hρ hρR hRT).1
    unfold B1 at H3 ⊢
    nlinarith
  have henergy(x:E3)(hx:x∈closedBall c T)(r:ℝ)(hr:0<r)(hrT:r≤T):
      en d x r≤N1*r^(3-α):=by
    have H0:=I1 hT hB1 hε0.le le_rfl (en d x) (enMon x hx le_rfl)
      (fun r _=>en_nonneg d x r) (hrec1 x hx) r T hr hrT le_rfl
    exact H0.trans (outer_decay_to_power hC1 hT hr (hE x hx le_rfl))
  have hrec2(x:E3)(hx:x∈closedBall c T)(ρ R:ℝ)(hρ:0<ρ)(hρR:ρ≤R)(hRT:R≤T):
      ballL2Oscillation d x ρ≤L*((ρ/R)^(5:ℝ)+0)*ballL2Oscillation d x R+B2*R^(3+α):=by
    have hR:=hρ.trans_le hρR
    have hR1:=hRT.trans hT1
    have H0:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLC (show 0≤(ρ/R)^5 by positivity))
      (ballL2Oscillation_nonneg d x R)
    have H1:=mul_le_mul_of_nonneg_left (henergy x hx R hR hRT)
      (show 0≤(A:ℝ)^2*R^(2*α) by positivity)
    have H2:(A:ℝ)^2*R^(2*α)*(N1*R^(3-α))=(A:ℝ)^2*N1*R^(3+α):=by
      calc
        _=(A:ℝ)^2*N1*(R^(2*α)*R^(3-α)):=by ring
        _=_:=by rw [←Real.rpow_add hR,show 2*α+(3-α)=3+α by ring]
    rw [H2] at H1
    have H3:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith:3+α≤3+2*α))
      (show 0≤V*(B:ℝ)^2 by positivity)
    have H4:=mul_le_mul_of_nonneg_left (add_le_add H3 H1) hK
    rw [rpow_five_eq,add_zero]
    have H5:=(hraw x hx hρ hρR hRT).2
    unfold B2
    nlinarith
  have hosc(x:E3)(hx:x∈closedBall c T)(r:ℝ)(hr:0<r)(hrT:r≤T):
      ballL2Oscillation d x r≤N2*r^(3+α):=by
    have H0:=I2 hT hB2 (show 0≤(0:ℝ) by norm_num) hε1.le
      (ballL2Oscillation d x) (oscMon x hx le_rfl)
      (fun r _=>ballL2Oscillation_nonneg d x r) (hrec2 x hx) r T hr hrT le_rfl
    exact H0.trans (outer_decay_to_power hC2 hT hr (hO x hx le_rfl))
  have hsub5s:closedBall c (5*s)⊆U:=by
    intro z hz
    exact mem_ball.mpr (by have H0:=mem_closedBall.mp hz;dsimp [s] at H0;linarith)
  obtain ⟨g0,hg0,hH0,hm0⟩:=Rep0 c d
    (hd.mono_measure (Measure.restrict_mono hsub5s le_rfl)) (by
      intro x hx r hr hrS
      rw [show 3+2*(α/2)=3+α by ring]
      exact hosc x (closedBall_subset_closedBall hsT hx) r hr (by dsimp [s] at hrS;linarith))
  have hcT:c∈closedBall c T:=mem_closedBall_self hT.le
  have hmean0:=ball_mean_norm_le_energy hs hE0 (hmem c hcT hsT) (hE c hcT hsT)
  have hbound:∀z∈closedBall c s,‖g0 z‖≤W:=
    representative_sup_le_mean_error hs (show 0<α/2 by positivity) H0 hH0
      (hm0 c (mem_closedBall_self hs.le) hs (by linarith)) hmean0
  have hdb:∀ᵐ z∂volume.restrict (closedBall c s),‖d z‖≤W:=by
    filter_upwards [hg0,ae_restrict_mem measurableSet_closedBall] with z hz hm
    rw [←hz]
    exact hbound z hm
  have hsmallE(x:E3)(hx:x∈closedBall c τ){r:ℝ}(hr:0<r)(hr3:r≤T3):
      en d x r≤V*W^2*r^3:=by
    have hsb:=local_ball_in_closedBall hx hr3 h5τ
    exact en_bound_of_ae hr hW (hmem x (closedBall_subset_closedBall hτT hx) (hr3.trans hT3T))
      (hdb.filter_mono (ae_mono (Measure.restrict_mono hsb le_rfl)))
  have hrec3(x:E3)(hx:x∈closedBall c τ)(ρ R:ℝ)(hρ:0<ρ)(hρR:ρ≤R)(hRT:R≤T3):
      ballL2Oscillation d x ρ≤L*((ρ/R)^(5:ℝ)+0)*ballL2Oscillation d x R+B3*R^(3+2*α):=by
    have hR:=hρ.trans_le hρR
    have H1:=mul_le_mul_of_nonneg_left (hsmallE x hx hR hRT)
      (show 0≤(A:ℝ)^2*R^(2*α) by positivity)
    have H2:(A:ℝ)^2*R^(2*α)*(V*W^2*R^3)=(A:ℝ)^2*V*W^2*R^(3+2*α):=by
      rw [←rpow_three_eq,Real.rpow_add hR]
      ring
    rw [H2] at H1
    have H3:=mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (V*(B:ℝ)^2*R^(3+2*α))) H1) hK
    have H4:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLC (show 0≤(ρ/R)^5 by positivity))
      (ballL2Oscillation_nonneg d x R)
    have H5:=(hraw x (closedBall_subset_closedBall hτT hx) hρ hρR (hRT.trans hT3T)).2
    rw [rpow_five_eq,add_zero]
    unfold B3
    nlinarith
  have hosc3(x:E3)(hx:x∈closedBall c τ)(r:ℝ)(hr:0<r)(hr3:r≤T3):
      ballL2Oscillation d x r≤N3*r^(3+2*α):=by
    have hxT:=closedBall_subset_closedBall hτT hx
    have H1:=I3 hT3 hB3 (show 0≤(0:ℝ) by norm_num) hε2.le
      (ballL2Oscillation d x) (oscMon x hxT hT3T)
      (fun r _=>ballL2Oscillation_nonneg d x r) (hrec3 x hx) r T3 hr hr3 le_rfl
    exact H1.trans (outer_decay_to_power hC3 hT3 hr (hO x hxT hT3T))
  have hsub5τ:closedBall c (5*τ)⊆U:=
    (closedBall_subset_closedBall h5τ).trans ((closedBall_subset_closedBall (by linarith: s≤5*s)).trans hsub5s)
  obtain ⟨g,hg,hgH,hmg⟩:=Rep3 c d
    (hd.mono_measure (Measure.restrict_mono hsub5τ le_rfl)) hosc3
  have hmean3:=ball_mean_norm_le_energy hτ hE0 (hmem c hcT hτT) (hE c hcT hτT)
  refine ⟨g,hg,hgH,?_⟩
  exact representative_sup_le_mean_error hτ hα H3 hgH
    (hmg c (mem_closedBall_self hτ.le) hτ (by linarith)) hmean3


/-- The original local qualitative Hölder-gradient interface. The
radius is chosen before the actual outer energy is supplied. -/
theorem scalar_divergence_gradient_holder_local_three {R0 α lam M:ℝ}
    (hR0:0<R0)(hα:0<α)(hα1:α<1)(hlam:0<lam)(hM:0≤M)(c:E3)(A B:ℝ≥0):
    ∃τ∈Ioo (0:ℝ) R0,∀(a u:E3→ℝ)(Du F:Fin 3→E3→ℝ),
      let U:=ball c R0
      AEStronglyMeasurable a (volume.restrict U)→
      (∀z∈U,|a z|≤M)→(∀z∈U,lam≤a z)→
      HolderOnWith A ⟨α,hα.le⟩ a U→
      HolderOnWith B ⟨α,hα.le⟩ (weakGradientVector3 F) U→
      HasH1GradOn U u Du→(∀i,MemLp (F i) 2 (volume.restrict U))→
      (∀φ:E3→ℝ,IsSmoothTestOn U φ→
        (∫z in U,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
          ∫z in U,∑i:Fin 3,F i z*partialDeriv i φ z)→
      ∃g:E3→E3,g=ᵐ[volume.restrict (closedBall c τ)]weakGradientVector3 Du ∧
        ∃H:ℝ≥0,HolderOnWith H ⟨α,hα.le⟩ g (closedBall c τ):=by
  obtain ⟨τ,hτ,H⟩:=scalar_divergence_gradient_holder_local_three_uniform
    hR0 hα hα1 hlam hM c A B
  refine ⟨τ,hτ,?_⟩
  intro a u Du F U ha hab hla hA hB hu hF hweak
  let E0:=∫z in U,‖weakGradientVector3 Du z‖^2
  have hE0:0≤E0:=integral_nonneg fun _=>sq_nonneg _
  obtain ⟨W,hW,Hh,Hdata⟩:=H E0 hE0
  obtain ⟨g,hg,hgH,_⟩:=Hdata a u Du F ha hab hla hA hB hu hF hweak le_rfl
  exact ⟨g,hg,Hh,hgH⟩

end TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
end
