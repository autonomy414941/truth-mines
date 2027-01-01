/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ActualInterpolatedResponse
import Mathlib.Tactic

/-! # Non-circular terminal weld with the repaired response hypotheses

The older stepwise uniform-response premise quantifies over every
refinement step and every box index. It is obtained here only
when the actual spectral or macroscopic representations are
provided for every such pair. Separately, the repaired theorem's
direct endpoint comparison needs the representations only for
N≥m and p≥q_m. That restricted comparison is not promoted to the
older global premise. In either case a summable tail closes the
numerical budget without an upper bound on q_m.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
namespace TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

def spectralMomentCap:ℝ:=max (3*Real.exp (-1)) ((9*Real.exp (-1))^3)

theorem spectralMomentCap_nonneg:0≤spectralMomentCap:=
  (show 0≤3*Real.exp (-1) by positivity).trans (le_max_left _ _)

private theorem dyadicSide_ge_one (p:ℕ):1≤(dyadicSide p:ℝ):=by
  exact_mod_cast dyadicSide_pos p

theorem dyadicSide_real_mono {q p:ℕ}(h:q≤p):(dyadicSide q:ℝ)≤(dyadicSide p:ℝ):=by
  unfold dyadicSide
  exact_mod_cast Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide:0<2) h)

theorem spectralVariationCoefficient_scale_mono {L₀ L K a b:ℝ}
    (h₀:0<L₀)(hL:L₀≤L)(hK:0≤K)(hb:0≤b):
    spectralVariationCoefficient L K a b≤spectralVariationCoefficient L₀ K a b:=by
  have hp:0<L:=h₀.trans_le hL
  have hsq:L₀^2≤L^2:=pow_le_pow_left₀ h₀.le hL 2
  unfold spectralVariationCoefficient
  apply mul_le_mul_of_nonneg_left _ hK
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

/-- A size-independent coefficient, with the marginal/irrelevant
terms still distinguished when the actual lower side is used. -/
theorem spectralVariationCoefficient_le {L K a b:ℝ}
    (hL:1≤L)(hK:0≤K)(ha:0≤a)(hb:0≤b):
    spectralVariationCoefficient L K a b≤K*spectralMomentCap*(a+b):=by
  have h₁:3*Real.exp (-1)≤spectralMomentCap:=le_max_left _ _
  have h₃:(9*Real.exp (-1))^3≤spectralMomentCap:=le_max_right _ _
  unfold spectralVariationCoefficient
  calc
    _≤K*(spectralMomentCap*a+spectralMomentCap*b):=by
      apply mul_le_mul_of_nonneg_left _ hK
      apply add_le_add (mul_le_mul_of_nonneg_right h₁ ha)
      exact (div_le_self (by positivity) (one_le_pow₀ hL)).trans (mul_le_mul_of_nonneg_right h₃ hb)
    _=_:=by ring

/-- The actual power suppression for dimensions at least six.
Matching of the renormalized marginal coordinate remains an
additional quantitative hypothesis. -/
theorem dimensionSix_scale_bound {ell Δ:ℝ}(hell:1≤ell)(hΔ:6≤Δ):
    ell^(4-Δ)≤ell^(-2:ℝ):=
  Real.rpow_le_rpow_of_exponent_le hell (by linarith)

theorem matched_response_scale_bound {Lq η δg C ε:ℝ}
    (hL:1≤Lq)(hη:0≤η)(hC:0≤C)
    (he:ε≤C*(|δg|+η/Lq^2)):
    (∀D≥0,|δg|≤D*η→ε≤C*(D+1)*η)∧
      (δg=0→ε≤C*η/Lq^2):=by
  refine ⟨?_,?_⟩
  · intro D hD hmatch
    have H:η/Lq^2≤η:=div_le_self hη (one_le_pow₀ hL)
    exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add hmatch H) hC).trans_eq (by ring))
  · intro h
    rw [h,abs_zero,zero_add] at he
    convert he using 1; ring

variable {beta:ℕ→ℝ}{hbeta:∀n,0≤beta n}
variable {W:RetainedWilsonTrajectory beta hbeta}

/-- The existing consecutive-step path, now viewed at the literal
same finite Haar action interpolations. -/
def stepActionInterpolation (P:ResponseInterpolation W)(n p:ℕ):RetainedActionInterpolation p where
  shortPath:=P.shortPath n p
  doublePath:=P.doublePath n p

/-- The exact factor 16 L^4 is removed only after the true defect
response has been bounded for all the old premise's indices. -/
theorem uniformResponse_of_actual_rate_bound (P:ResponseInterpolation W)
    (eta:ℕ→ℝ)(H:ℝ)
    (h:∀n p t,t∈Icc (0:ℝ) 1→|(stepActionInterpolation P n p).response t|≤16*H*eta n):
    UniformResponse P H eta:=by
  intro n p t ht
  have hL:0<(dyadicSide p:ℝ):=by exact_mod_cast dyadicSide_pos p
  have G:=h n p t ht
  change |16*(dyadicSide p:ℝ)^4*(P.Dd n p t-P.Ds n p t)|≤16*H*eta n at G
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤16*(dyadicSide p:ℝ)^4),abs_sub_comm] at G
  apply (le_div_iff₀ (by positivity:(0:ℝ)<(dyadicSide p:ℝ)^4)).mpr
  nlinarith only [G]

/-- The former all-box uniform response is a theorem if the
genuine spectral hypotheses really hold for every step and
box, with coefficients controlled by eta. -/
theorem spectral_uniformResponse (P:ResponseInterpolation W)
    (ι:ℕ→ℕ→Type*)(a b eta:ℕ→ℝ){K B C:ℝ}
    (hK:0≤K)(hB:0≤B)(_hC:0≤C)(ha:∀n,0≤a n)(hb:∀n,0≤b n)
    (hsmall:∀n,K*(a n+b n)≤Real.log (4/3:ℝ))
    (hmatch:∀n,a n+b n≤C*eta n)
    (hrep:∀n p,Nonempty ((stepActionInterpolation P n p).SpectrumRepresentation (ι n p) K (a n) (b n) B)):
    UniformResponse P (K*B*spectralMomentCap*C/4) eta:=by
  apply uniformResponse_of_actual_rate_bound
  intro n p t ht
  obtain ⟨S⟩:=hrep n p
  have H:=((stepActionInterpolation P n p).spectrum_response hK (ha n) (hb n) hB (hsmall n) S).1 t ht
  have hc:=spectralVariationCoefficient_le (dyadicSide_ge_one p) hK (ha n) (hb n)
  calc
    _≤4*spectralVariationCoefficient (dyadicSide p:ℝ) K (a n) (b n)*B:=H
    _≤4*(K*spectralMomentCap*(a n+b n))*B:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hB
    _≤4*(K*spectralMomentCap*(C*eta n))*B:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmatch n) (mul_nonneg hK spectralMomentCap_nonneg)) (by norm_num)) hB
    _=_:=by ring

/-- The alternative old uniform response under genuine actual
macroscopic block representations for every step and box. -/
theorem macro_uniformResponse (P:ResponseInterpolation W)
    (ell:ℕ→ℕ)(r:ℕ→ℕ→ℕ)[∀n p,NeZero (r n p)]
    (J J':ℕ→ℕ→Type*)(θ eta:ℕ→ℝ)
    {a c₁ M C:ℝ}(ha:0<a)(hc₁:0<c₁)(hM:0≤M)(_hC:0≤C)(hθ:∀n,0≤θ n)
    (hmatch:∀n,θ n≤C*eta n)
    (hrep:∀n p,Nonempty ((stepActionInterpolation P n p).MacroRepresentation
      (ell n) (r n p) (J n p) (J' n p) a c₁ (M*θ n))):
    UniformResponse P (2*M*C*(4*Real.exp (-1)/(a*c₁))^4) eta:=by
  apply uniformResponse_of_actual_rate_bound
  intro n p t ht
  obtain ⟨Q⟩:=hrep n p
  let z:ℝ:=(dyadicSide p:ℝ)/(ell n:ℝ)
  have hz:0≤z:=by dsimp [z];positivity
  have H:=((stepActionInterpolation P n p).macro_response ha.le (mul_nonneg hM (hθ n)) Q).1 t ht
  change |(stepActionInterpolation P n p).response t|≤32*(M*θ n)*z^4*Real.exp (-a*c₁*z) at H
  calc
    _≤_:=H
    _≤32*(M*θ n)*(4*Real.exp (-1)/(a*c₁))^4:=
      RetainedActionInterpolation.macroscopic_uniform_coefficient ha hc₁ (mul_nonneg hM (hθ n)) hz
    _≤32*(M*(C*eta n))*(4*Real.exp (-1)/(a*c₁))^4:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmatch n) hM) (by norm_num)) (by positivity)
    _=_:=by ring

/-- The repaired paper uses direct endpoint comparisons at N≥m,
not necessarily the old consecutive-step paths. This structure
retains the four exact underlying partition identities. -/
structure RetainedEndpointInterpolation (W:RetainedWilsonTrajectory beta hbeta)
    (m N p:ℕ) where
  path : RetainedActionInterpolation p
  short_start : path.shortPath.Z 0=W.short m p
  short_finish : path.shortPath.Z 1=W.short N p
  double_start : path.doublePath.Z 0=W.double m p
  double_finish : path.doublePath.Z 1=W.double N p

namespace RetainedEndpointInterpolation
variable {m N p:ℕ}

theorem defect_zero (P:RetainedEndpointInterpolation W m N p):
    P.path.defect 0=W.defect m p:=by
  unfold RetainedActionInterpolation.defect RetainedWilsonTrajectory.defect
  rw [P.short_start,P.double_start]

theorem defect_one (P:RetainedEndpointInterpolation W m N p):
    P.path.defect 1=W.defect N p:=by
  unfold RetainedActionInterpolation.defect RetainedWilsonTrajectory.defect
  rw [P.short_finish,P.double_finish]

/-- The selected-tail spectral bound uses only the lower scale q≤p.
No upper bound on q, nor spectral estimates at smaller boxes,
is needed. -/
theorem spectrum_tail_response (P:RetainedEndpointInterpolation W m N p)
    {ι:Type*}{q:ℕ}(hq:q≤p){K a b B:ℝ}(hK:0≤K)(ha:0≤a)(hb:0≤b)(hB:0≤B)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ))(S:P.path.SpectrumRepresentation ι K a b B):
    let C:=4*spectralVariationCoefficient (dyadicSide q:ℝ) K a b*B
    (∀t∈Icc (0:ℝ) 1,|P.path.response t|≤C) ∧
      (∫t in (0:ℝ)..1,|P.path.response t|)≤C ∧
      |W.defect N p-W.defect m p|≤C:=by
  have H:=P.path.spectrum_response hK ha hb hB hsmall S
  have hL:=spectralVariationCoefficient_scale_mono (a:=a)
    (by exact_mod_cast dyadicSide_pos q) (dyadicSide_real_mono hq) hK hb
  have hC:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : 0≤(4:ℝ))) hB
  refine ⟨fun t ht=>(H.1 t ht).trans hC,H.2.2.1.trans hC,?_⟩
  rw [←P.defect_one,←P.defect_zero]
  exact H.2.2.2.trans hC

theorem macro_tail_response (P:RetainedEndpointInterpolation W m N p)
    {ell r:ℕ}[NeZero r]{J J':Type*}{a c₁ D:ℝ}
    (ha:0<a)(hc₁:0<c₁)(hD:0≤D)(Q:P.path.MacroRepresentation ell r J J' a c₁ D):
    let C:=32*D*(4*Real.exp (-1)/(a*c₁))^4
    (∀t∈Icc (0:ℝ) 1,|P.path.response t|≤C)∧
      (∫t in (0:ℝ)..1,|P.path.response t|)≤C∧
      |W.defect N p-W.defect m p|≤C:=by
  have H:=P.path.macro_response ha.le hD Q
  have hC:=RetainedActionInterpolation.macroscopic_uniform_coefficient
    (r:=(dyadicSide p:ℝ)/ell) ha hc₁ hD (by positivity)
  refine ⟨fun t ht=>(H.1 t ht).trans hC,H.2.2.1.trans hC,?_⟩
  rw [←P.defect_one,←P.defect_zero]
  exact H.2.2.2.trans hC

end RetainedEndpointInterpolation

/-- The direct endpoint version of the numerical terminal bridge.
Its genuine response paths need only the selected tail of pairs.
The original fixed-coupling Wilson crossover and the two-trajectory
envelope are the explicit inputs. -/
theorem direct_path_terminal_bridge (W:RetainedWilsonTrajectory beta hbeta)
    (k:ℕ→ℕ)(hW:BareWilsonCrossover beta hbeta k)
    (ε:ℕ→ℝ){CIR Cstar D₁ ρ:ℝ}
    (hIR:0≤CIR)(hstar:0≤Cstar)(hD₁:0≤D₁)(hρ:0<ρ)(hρ1:ρ<1)
    (hε₀:∀m,0≤ε m)
    (hε:∀m,ε m≤CIR*(Cstar/((m:ℝ)+1)^2+D₁*ρ^m))
    (m₀:ℕ)
    (hpaths:∀m≥m₀,∀N≥m,∀p≥k m-m,
      ∃ P:RetainedEndpointInterpolation W m N p,
        ∀t∈Icc (0:ℝ) 1,|P.path.response t|≤ε m):
    Summable ε ∧
      (∀m≥1,(∑' j:ℕ,ε (m+j))≤CIR*(Cstar/(m:ℝ)+D₁*ρ^m/(1-ρ))) ∧
      ∃m₁≥m₀,∀m≥m₁,doubleTailSup W.defect m (k m-m)<(59/1000:ℝ):=by
  have henv(m:ℕ):ε m≤(CIR*Cstar)/((m:ℝ)+1)^2+(CIR*D₁)*ρ^m:=
    (hε m).trans_eq (by ring)
  obtain ⟨hSum,hTail⟩:=trajectory_summable_tail ε (C:=CIR*Cstar) (D:=CIR*D₁)
    (mul_nonneg hIR hstar) (mul_nonneg hIR hD₁) hρ hρ1 hε₀ henv
  refine ⟨hSum,fun m hm=>(hTail m hm).trans_eq (by ring),?_⟩
  have hT:Tendsto ε atTop (𝓝 0):=hSum.tendsto_atTop_zero
  obtain ⟨m₁,hm₁⟩:=eventually_atTop.mp (hT.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<47/1000)))
  refine ⟨max m₀ m₁,le_max_left _ _,?_⟩
  intro m hm
  have hbudget:ε m<47/1000:=hm₁ m ((le_max_right _ _).trans hm)
  have hfix:=retained_fixedWilsonCrossover W k hW
  have hmajor:∀N≥m,∀p≥k m-m,W.defect N p≤wilsonCrossoverCap+ε m:=by
    intro N hN p hp
    obtain ⟨P,hresponse⟩:=hpaths m ((le_max_left _ _).trans hm) N hN p hp
    have H:=norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=P.path.defect) (f':=P.path.response)
      (fun t ht=>(P.path.defect_hasDerivAt ht).hasDerivWithinAt)
      (fun t ht=>by simpa only [Real.norm_eq_abs] using hresponse t ⟨ht.1,ht.2.le⟩)
    rw [Real.norm_eq_abs,P.defect_one,P.defect_zero] at H
    have hfix':W.defect m p≤wilsonCrossoverCap:=fixedWilson_cap hfix hp
    linarith only [hfix',(le_abs_self (W.defect N p-W.defect m p)).trans H]
  exact (doubleTailSup_le hmajor).trans_lt (by linarith only [wilsonCrossoverCap_lt,hbudget])

/-- The selected-tail version of repaired Theorem 1 closes the
terminal numerical bridge directly. Spectral data are required
only for the actual endpoint comparisons used in the paper;
no all-index UniformResponse premise is assumed. -/
theorem spectral_direct_terminal_bridge (W:RetainedWilsonTrajectory beta hbeta)
    (k:ℕ→ℕ)(hW:BareWilsonCrossover beta hbeta k)
    (ι:ℕ→ℕ→ℕ→Type*)(a b eta:ℕ→ℝ)
    {K B C Cstar D₁ ρ:ℝ}(hK:0≤K)(hB:0≤B)(hC:0≤C)
    (hstar:0≤Cstar)(hD₁:0≤D₁)(hρ:0<ρ)(hρ1:ρ<1)
    (heta:∀m,0≤eta m)(hbound:∀m,eta m≤Cstar/((m:ℝ)+1)^2+D₁*ρ^m)
    (m₀:ℕ)(ha:∀m≥m₀,0≤a m)(hb:∀m≥m₀,0≤b m)
    (hsmall:∀m≥m₀,K*(a m+b m)≤Real.log (4/3:ℝ))
    (hmatch:∀m≥m₀,a m+b m≤C*eta m)
    (hrep:∀m≥m₀,∀N≥m,∀p≥k m-m,
      ∃P:RetainedEndpointInterpolation W m N p,
        Nonempty (P.path.SpectrumRepresentation (ι m N p) K (a m) (b m) B)):
    let CIR:=4*K*B*spectralMomentCap*C
    let ε:=fun m=>CIR*eta m
    Summable ε ∧
      (∀m≥1,(∑' j:ℕ,ε (m+j))≤CIR*(Cstar/(m:ℝ)+D₁*ρ^m/(1-ρ))) ∧
      ∃m₁≥m₀,∀m≥m₁,doubleTailSup W.defect m (k m-m)<(59/1000:ℝ):=by
  let CIR:=4*K*B*spectralMomentCap*C
  have hIR:0≤CIR:=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hB) spectralMomentCap_nonneg) hC
  apply direct_path_terminal_bridge W k hW (fun m=>CIR*eta m) hIR hstar hD₁ hρ hρ1
    (fun m=>mul_nonneg hIR (heta m))
    (fun m=>mul_le_mul_of_nonneg_left (hbound m) hIR) m₀
  intro m hm N hN p hp
  obtain ⟨P,⟨S⟩⟩:=hrep m hm N hN p hp
  refine ⟨P,?_⟩
  intro t ht
  have H:=(P.spectrum_tail_response hp hK (ha m hm) (hb m hm) hB (hsmall m hm) S).1 t ht
  have hcoef:=spectralVariationCoefficient_le (dyadicSide_ge_one (k m-m)) hK (ha m hm) (hb m hm)
  calc
    _≤4*spectralVariationCoefficient (dyadicSide (k m-m):ℝ) K (a m) (b m)*B:=H
    _≤4*(K*spectralMomentCap*(a m+b m))*B:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num)) hB
    _≤4*(K*spectralMomentCap*(C*eta m))*B:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmatch m hm) (mul_nonneg hK spectralMomentCap_nonneg)) (by norm_num)) hB
    _=CIR*eta m:=by dsimp [CIR];ring

/-- The selected-tail version of repaired Theorem 2. The specified
macroscopic lower and upper block-scale conditions are retained,
and each exact blocking/log-partition representation is an
independent actual input. -/
theorem macro_direct_terminal_bridge (W:RetainedWilsonTrajectory beta hbeta)
    (k:ℕ→ℕ)(hW:BareWilsonCrossover beta hbeta k)
    (ell:ℕ→ℕ)(r:ℕ→ℕ→ℕ→ℕ)[∀m N p,NeZero (r m N p)]
    (J J':ℕ→ℕ→ℕ→Type*)(θ eta:ℕ→ℝ)
    {a c₀ c₁ M C Cstar D₁ ρ:ℝ}(ha:0<a)(_hc₀:0<c₀)(hc₁:0<c₁)
    (hM:0≤M)(hC:0≤C)(hstar:0≤Cstar)(hD₁:0≤D₁)(hρ:0<ρ)(hρ1:ρ<1)
    (heta:∀m,0≤eta m)(hbound:∀m,eta m≤Cstar/((m:ℝ)+1)^2+D₁*ρ^m)
    (m₀:ℕ)(_hscale:∀m≥m₀,c₀*(dyadicSide (k m-m):ℝ)≤(ell m:ℝ)∧ell m≤dyadicSide (k m-m))
    (hθ:∀m≥m₀,0≤θ m)(hmatch:∀m≥m₀,θ m≤C*eta m)
    (hrep:∀m≥m₀,∀N≥m,∀p≥k m-m,
      ∃P:RetainedEndpointInterpolation W m N p,
        Nonempty (P.path.MacroRepresentation (ell m) (r m N p) (J m N p) (J' m N p) a c₁ (M*θ m))):
    let CIR:=32*M*C*(4*Real.exp (-1)/(a*c₁))^4
    let ε:=fun m=>CIR*eta m
    Summable ε ∧
      (∀m≥1,(∑' j:ℕ,ε (m+j))≤CIR*(Cstar/(m:ℝ)+D₁*ρ^m/(1-ρ))) ∧
      ∃m₁≥m₀,∀m≥m₁,doubleTailSup W.defect m (k m-m)<(59/1000:ℝ):=by
  let CIR:=32*M*C*(4*Real.exp (-1)/(a*c₁))^4
  have hIR:0≤CIR:=by dsimp [CIR];positivity
  apply direct_path_terminal_bridge W k hW (fun m=>CIR*eta m) hIR hstar hD₁ hρ hρ1
    (fun m=>mul_nonneg hIR (heta m))
    (fun m=>mul_le_mul_of_nonneg_left (hbound m) hIR) m₀
  intro m hm N hN p hp
  obtain ⟨P,⟨Q⟩⟩:=hrep m hm N hN p hp
  refine ⟨P,?_⟩
  intro t ht
  have H:=(P.macro_tail_response ha hc₁ (mul_nonneg hM (hθ m hm)) Q).1 t ht
  calc
    _≤32*(M*θ m)*(4*Real.exp (-1)/(a*c₁))^4:=H
    _≤32*(M*(C*eta m))*(4*Real.exp (-1)/(a*c₁))^4:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmatch m hm) hM) (by norm_num)) (by positivity)
    _=CIR*eta m:=by dsimp [CIR];ring

end TruthMines.Results.YangMills4DMassGap.InterpolatedResponse
