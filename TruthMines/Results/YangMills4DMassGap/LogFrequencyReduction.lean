/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyPlan
public import TruthMines.Results.YangMills4DMassGap.LogFrequencyOperator
public import TruthMines.Results.YangMills4DMassGap.LogFrequencyOrthogonality
import Mathlib.Tactic

/-! # Conditional logarithmic-frequency covariance reduction

The Hilbert-space data are the actual vectors and operators. A
spectral representation of their quadratic forms and projection
mass is explicitly required, as are propagation, time translation
and the positive-transfer comparison. The result does not prove
the interacting Wilson long-wave mass estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Set Filter MeasureTheory Polynomial
open scoped InnerProductSpace Topology
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

theorem logFrequencyPolynomial_abs_le_one {eta s:ℝ}(he:0≤eta)(he1:eta<1/2)
    (d:ℕ){j:ℕ}(hj:0<j)(q:ℕ)(hs:s∈Set.Icc (0:ℝ) (1/2)):
    |(logFrequencyPolynomial eta d j q).eval s|≤1:=by
  have hs':s∈Set.Icc (0:ℝ) 1:=⟨hs.1,by linarith [hs.2]⟩
  simp only [logFrequencyPolynomial,eval_mul,eval_pow,abs_mul,abs_pow,abs_of_nonneg (fejerPolynomial_nonneg hj hs')]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (fejerPolynomial_nonneg hj hs')
    (fejerPolynomial_le_one hj hs'))).trans (logCutoff_abs_le_one he he1 d hs)

def fourierMassConstant:ℝ:=1+2048*invSquareMass
def windowIntegralConstant (c:ℝ)(p:ℕ):ℝ:=(1+c⁻¹^2)^(2*(p+2))*2^p*invSquareMass

theorem fourierMassConstant_nonneg:0≤fourierMassConstant:=by
  unfold fourierMassConstant
  linarith [invSquareMass_nonneg]
theorem windowIntegralConstant_nonneg (c:ℝ)(p:ℕ):0≤windowIntegralConstant c p:=by
  unfold windowIntegralConstant
  exact mul_nonneg (by positivity) invSquareMass_nonneg

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {L:ℕ}[NeZero L]

/-- The actual projection and per-mode finite spectral measures.
The measure identities do not assume any small spectral mass. -/
structure FrequencySpectralRepresentation (G:H→L[ℂ]H)(h:ZMod L→H) where
  projection : ℝ→H→L[ℂ]H
  measure : ZMod L→Measure ℝ
  finite : ∀n,IsFiniteMeasure (measure n)
  polynomial_norm : ∀(n:ZMod L)(P:ℝ[X]),‖(aeval G P) (timeFourier h n)‖^2=
    ∫s in Set.Icc (0:ℝ) (1/2),|P.eval s|^2 ∂measure n
  projection_mass : ∀n s,s∈Set.Icc (0:ℝ) (1/2)→
    (measure n).real (Set.Icc 0 s)=‖projection s (timeFourier h n)‖^2

variable {G:H→L[ℂ]H}{h:ZMod L→H}

omit [CompleteSpace H] in
private theorem full_norm_bound (S:FrequencySpectralRepresentation G h)
    {eta:ℝ}(he:0≤eta)(he1:eta<1/2)(d:ℕ){j:ℕ}(hj:0<j)(q:ℕ)(n:ZMod L):
    ‖(aeval G (logFrequencyPolynomial eta d j q)) (timeFourier h n)‖^2≤
      (S.measure n).real (Set.Icc 0 (1/2:ℝ)):=by
  let := S.finite n
  rw [S.polynomial_norm]
  let P:=logFrequencyPolynomial eta d j q
  have hfi:IntegrableOn (fun s=>|P.eval s|^2) (Set.Icc 0 (1/2:ℝ)) (S.measure n):=
    (P.continuous.abs.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have H:=setIntegral_mono_on hfi (integrableOn_const (by simp)) measurableSet_Icc (fun s hs=>
    show |P.eval s|^2≤(1:ℝ) from pow_le_one₀ (abs_nonneg _) (logFrequencyPolynomial_abs_le_one he he1 d hj q hs))
  rwa [setIntegral_const,smul_eq_mul,mul_one] at H

theorem log_frequency_reduction (W:BoxcarWidths L)(hG:IsSelfAdjoint G)
    (τ τhalf:H≃ₗᵢ[ℂ]H)(hτ:∀t,τ (h t)=h (t+1))
    (hcomm:∀v,τ (G v)=G (τ v))(hhalfcomm:∀v,τhalf (G v)=G (τhalf v))
    (S:FrequencySpectralRepresentation G h)
    {A c M B K:ℝ}(hA:0<A)(hc:0<c)(hM:0≤M)(hB:0≤B)
    (p d j D:ℕ)(hj:0<j)(hjL:c*(L:ℝ)≤j)
    (he1:logarithmicCutoff A L<1/2)
    (hdecay:14*Real.log (L:ℝ)≤(d:ℝ)*Real.sqrt (2*logarithmicCutoff A L))
    (hdeg:2*(d+(p+2)*(j-1))≤D)
    (hprop:∀u:ℕ,0<u→u≤D→⟪windowAverage h,(G^u) (τhalf (windowAverage h))⟫_ℂ=0)
    (htransfer:K^2≤(⟪windowAverage h,τhalf (windowAverage h)⟫_ℂ).re)
    (htot:∀n,(S.measure n).real (Set.Icc 0 (1/2:ℝ))≤B*(L:ℝ)^8)
    (hlocal:∀n,(foldedFrequency L n.val:ℝ)≤704*Real.log (L:ℝ)→
      ∀t∈Set.Icc (0:ℝ) (A*(Real.log (L:ℝ))^2),
        ‖S.projection (t/(L:ℝ)^2) (timeFourier h n)‖^2≤M*(1+t)^p):
    K^2≤(1+fourierMassConstant*windowIntegralConstant c p+4*fourierMassConstant*B+B)*
       (M+1/(L:ℝ)^2):=by
  let eta:=logarithmicCutoff A L
  let P:=logFrequencyPolynomial eta d j (p+2)
  let R:H→L[ℂ]H:=aeval G P
  have hL1:1≤(L:ℝ):=by exact_mod_cast (show 1≤L by have :=W.hL;omega)
  have hLp:0<(L:ℝ):=zero_lt_one.trans_le hL1
  have he:0≤eta:=by dsimp [eta,logarithmicCutoff];positivity
  have hp0:P.eval 0=1:=logFrequencyPolynomial_zero he he1 d hj _
  have hpd:2*P.natDegree≤D:=
    (Nat.mul_le_mul_left 2 (logFrequencyPolynomial_degree eta d j (p+2))).trans hdeg
  have h0:K^2≤‖R (windowAverage h)‖^2:=htransfer.trans
    (local_filter_covariance G hG τhalf (windowAverage h) P D hp0 hpd hprop
      (polynomial_commutes_of_commutes G τhalf hhalfcomm P))
  rw [filtered_fourier_norm R τ h hτ (polynomial_commutes_of_commutes G τ hcomm P)] at h0
  have hsum:∑n:ZMod L,‖logBoxcarFourier L n.val‖^2≤fourierMassConstant:=by
    have H:=logBoxcar_weight_sum W
    unfold fourierMassConstant
    rw [←Fintype.sum_equiv (ZMod.finEquiv L).toEquiv (fun n:Fin L=>‖logBoxcarFourier L n.val‖^2) _
      (fun n=>by cases L with | zero=>exact (NeZero.ne 0 rfl).elim | succ L=>rfl)]
    exact H
  let C:=windowIntegralConstant c p
  let E:=C*M+4*B/(L:ℝ)^2
  have hC:0≤C:=windowIntegralConstant_nonneg c p
  have hE:0≤E:=by dsimp [E];positivity
  have hlownorm(n:ZMod L)(hn:(foldedFrequency L n.val:ℝ)≤704*Real.log (L:ℝ)):
      ‖R (timeFourier h n)‖^2≤E:=by
    let := S.finite n
    have hm:∀s∈Set.Icc 0 eta,(S.measure n).real (Set.Icc 0 s)≤M*(1+(L:ℝ)^2*s)^p:=by
      intro s hs
      let t:ℝ:=(L:ℝ)^2*s
      have ht:t∈Set.Icc 0 (A*(Real.log (L:ℝ))^2):=by
        refine ⟨by dsimp [t];positivity [hs.1],?_⟩
        have H:=hs.2
        change s≤A*(Real.log (L:ℝ))^2/(L:ℝ)^2 at H
        dsimp [t]
        rw [mul_comm]
        exact (le_div_iff₀ (sq_pos_of_pos hLp)).mp H
      have H:=hlocal n hn t ht
      rw [show t/(L:ℝ)^2=s by dsimp [t];field_simp [hLp.ne']] at H
      rw [S.projection_mass n s ⟨hs.1,hs.2.trans he1.le⟩]
      exact H
    have H:=logFrequency_integral_bound hL1 hc he he1 hM (by positivity : 0≤B*(L:ℝ)^8)
      d hj hjL p hdecay (S.measure n) hm (htot n)
    change ‖(aeval G P) (timeFourier h n)‖^2≤_
    rw [S.polynomial_norm]
    apply H.trans
    unfold E C windowIntegralConstant
    have Htail:4*(B*(L:ℝ)^8)/(L:ℝ)^28≤4*B/(L:ℝ)^2:=by
      rw [show (L:ℝ)^28=(L:ℝ)^8*(L:ℝ)^20 by ring]
      have heq:4*(B*(L:ℝ)^8)/((L:ℝ)^8*(L:ℝ)^20)=4*B/(L:ℝ)^20:=by field_simp [hLp.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hL1 (by decide:2≤20))
    nlinarith
  have hterm(n:ZMod L):
      ‖logBoxcarFourier L n.val‖^2*‖R (timeFourier h n)‖^2≤
      ‖logBoxcarFourier L n.val‖^2*E+B/(L:ℝ)^4:=by
    by_cases hn:(foldedFrequency L n.val:ℝ)≤704*Real.log (L:ℝ)
    · exact (mul_le_mul_of_nonneg_left (hlownorm n hn) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hf:=logBoxcar_high_bound W (ZMod.val_lt n) (lt_of_not_ge hn)
      have hnorm:‖R (timeFourier h n)‖^2≤B*(L:ℝ)^8:=
        (full_norm_bound S he he1 d hj (p+2) n).trans (htot n)
      have HH:=mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf 2) hnorm (sq_nonneg _) (by positivity)
      have heq:(1/(L:ℝ)^6)^2*(B*(L:ℝ)^8)=B/(L:ℝ)^4:=by field_simp [hLp.ne']
      rw [heq] at HH
      exact HH.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hE))
  have H:=h0.trans (Finset.sum_le_sum fun n _=>hterm n)
  have He:(∑n:ZMod L,(‖logBoxcarFourier L n.val‖^2*E+B/(L:ℝ)^4))=
      (∑n:ZMod L,‖logBoxcarFourier L n.val‖^2)*E+(L:ℝ)*(B/(L:ℝ)^4):=by
    rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [He] at H
  have Htail:(L:ℝ)*(B/(L:ℝ)^4)≤B/(L:ℝ)^2:=by
    rw [show (L:ℝ)*(B/(L:ℝ)^4)=B/(L:ℝ)^3 by field_simp [hLp.ne']]
    exact div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ hL1 (by decide:2≤3))
  have Hfinal:=H.trans (add_le_add (mul_le_mul_of_nonneg_right hsum hE) Htail)
  dsimp [E,C] at Hfinal
  have hF:=fourierMassConstant_nonneg
  have hW:=windowIntegralConstant_nonneg c p
  apply Hfinal.trans
  have hnon:0≤M+1/(L:ℝ)^2:=by positivity
  have h1:fourierMassConstant*windowIntegralConstant c p*M≤
      fourierMassConstant*windowIntegralConstant c p*(M+1/(L:ℝ)^2):=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (mul_nonneg hF hW)
  have h2:(4*fourierMassConstant*B)*(1/(L:ℝ)^2)≤
      (4*fourierMassConstant*B)*(M+1/(L:ℝ)^2):=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM) (by positivity)
  have h3:B*(1/(L:ℝ)^2)≤B*(M+1/(L:ℝ)^2):=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM) hB
  calc
    _=fourierMassConstant*windowIntegralConstant c p*M+
       (4*fourierMassConstant*B)*(1/(L:ℝ)^2)+B*(1/(L:ℝ)^2):=by ring
    _≤fourierMassConstant*windowIntegralConstant c p*(M+1/(L:ℝ)^2)+
       (4*fourierMassConstant*B)*(M+1/(L:ℝ)^2)+B*(M+1/(L:ℝ)^2):=
      add_le_add (add_le_add h1 h2) h3
    _≤_:=by nlinarith only [hnon]

/-- The real-exponent criterion has the same conclusion, by increasing
the exponent and choosing the degree using its natural-number ceiling. -/
theorem log_frequency_reduction_real (W:BoxcarWidths L)(hG:IsSelfAdjoint G)
    (τ τhalf:H≃ₗᵢ[ℂ]H)(hτ:∀t,τ (h t)=h (t+1))
    (hcomm:∀v,τ (G v)=G (τ v))(hhalfcomm:∀v,τhalf (G v)=G (τhalf v))
    (S:FrequencySpectralRepresentation G h)
    {A c M B K:ℝ}(hA:0<A)(hc:0<c)(hM:0≤M)(hB:0≤B)
    (p:ℝ)(d j D:ℕ)(hj:0<j)(hjL:c*(L:ℝ)≤j)
    (he1:logarithmicCutoff A L<1/2)
    (hdecay:14*Real.log (L:ℝ)≤(d:ℝ)*Real.sqrt (2*logarithmicCutoff A L))
    (hdeg:2*(d+(⌈p⌉₊+2)*(j-1))≤D)
    (hprop:∀u:ℕ,0<u→u≤D→⟪windowAverage h,(G^u) (τhalf (windowAverage h))⟫_ℂ=0)
    (htransfer:K^2≤(⟪windowAverage h,τhalf (windowAverage h)⟫_ℂ).re)
    (htot:∀n,(S.measure n).real (Set.Icc 0 (1/2:ℝ))≤B*(L:ℝ)^8)
    (hlocal:∀n,(foldedFrequency L n.val:ℝ)≤704*Real.log (L:ℝ)→
      ∀t∈Set.Icc (0:ℝ) (A*(Real.log (L:ℝ))^2),
        ‖S.projection (t/(L:ℝ)^2) (timeFourier h n)‖^2≤M*(1+t)^p):
    K^2≤(1+fourierMassConstant*windowIntegralConstant c ⌈p⌉₊+4*fourierMassConstant*B+B)*
       (M+1/(L:ℝ)^2):=by
  apply log_frequency_reduction W hG τ τhalf hτ hcomm hhalfcomm S hA hc hM hB
    ⌈p⌉₊ d j D hj hjL he1 hdecay hdeg hprop htransfer htot
  intro n hn t ht
  refine (hlocal n hn t ht).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (Nat.le_ceil p)

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
