/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKIntegralData5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma nativeEnergyIntegral_sum6_4 {f₁ f₂ f₃ f₄ f₅ f₆ : Vec4→ℝ}
    (h₁ : NativeEnergyIntegrable4 S f₁) (h₂ : NativeEnergyIntegrable4 S f₂)
    (h₃ : NativeEnergyIntegrable4 S f₃) (h₄ : NativeEnergyIntegrable4 S f₄)
    (h₅ : NativeEnergyIntegrable4 S f₅) (h₆ : NativeEnergyIntegrable4 S f₆) :
    nativeEnergyIntegral4 S (fun X=>f₁ X+f₂ X+f₃ X+f₄ X+f₅ X+f₆ X)=
      nativeEnergyIntegral4 S f₁+nativeEnergyIntegral4 S f₂+nativeEnergyIntegral4 S f₃+
      nativeEnergyIntegral4 S f₄+nativeEnergyIntegral4 S f₅+nativeEnergyIntegral4 S f₆ := by
  rw [nativeEnergyIntegral_add4 (nativeEnergyIntegrable_add4 (nativeEnergyIntegrable_add4 (nativeEnergyIntegrable_add4 (nativeEnergyIntegrable_add4 h₁ h₂) h₃) h₄) h₅) h₆]
  rw [nativeEnergyIntegral_add4 (nativeEnergyIntegrable_add4 (nativeEnergyIntegrable_add4 (nativeEnergyIntegrable_add4 h₁ h₂) h₃) h₄) h₅]
  rw [nativeEnergyIntegral_add4 (nativeEnergyIntegrable_add4 (nativeEnergyIntegrable_add4 h₁ h₂) h₃) h₄]
  rw [nativeEnergyIntegral_add4 (nativeEnergyIntegrable_add4 h₁ h₂) h₃,nativeEnergyIntegral_add4 h₁ h₂]

/-- Independently integrate the exact six ordinary transport equations.
The B-only inequality is the first step of the genuine double
transport coupling. -/
theorem nativeWeightedIK_transport_integral4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ)
    (hδ : 0≤δ) (hτ : 0<τ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S) :
    nativeEnergyIntegral4 S (nativeWeightedTransportMass4 P δ η τ t₀ a N)≤
      nativeEnergyIntegral4 S (nativeWeightedYSourceEnergy4 P δ η τ t₀ a N) ∧
    nativeEnergyIntegral4 S (nativeWeightedBMass4 P δ η τ t₀ a N)≤
      nativeEnergyIntegral4 S (fun X=>‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2) := by
  let K:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let U:=nativeSignedShell4 S
  let l:=nativeCappedRate4 S g δ η τ
  let y : ∀ {n : ℕ},IKTransportEquation5 n→Vec4→NativeTensorFibre5 n:=fun q=>nativePreparedWeightedY4 P δ η τ t₀ a N q
  let f : ∀ {n : ℕ},IKTransportEquation5 n→Vec4→ℝ:=fun q X=>l X^2*‖y q X‖^2
  let e : ∀ {n : ℕ},IKTransportEquation5 n→Vec4→ℝ:=fun q X=>‖nativeWeightedYSource4 P δ η τ t₀ a N q X‖^2
  have hK:=nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
  have hKS:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have hY {n : ℕ} (q : IKTransportEquation5 n) : ContDiffOn ℝ 2 (y q) U:=nativePreparedWeightedY_smoothOn4 D P δ η τ t₀ a N q
  have hYS {n : ℕ} (q : IKTransportEquation5 n) : tsupport (y q)⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedYFrame4 P q) hsmall
  have hl:=nativeCappedRate_contDiff_one4 D δ η τ
  have hle (X : Vec4) (hx : X∈U):nativeEulerDerivative4 S l X≤0:=by
    rw [nativeCappedRate_euler4 D δ η τ hx]
    unfold nativeCappedRateDerivative4
    have hlp:0≤l X:=(cappedLambda5_pos hτ δ η (nativeCalibratedLog4 S g X)).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (capSlope5_nonneg _)) hlp
  have hf {n : ℕ} (q : IKTransportEquation5 n):NativeEnergyIntegrable4 S (f q):=
    nativeWeightedCompact_integrable4 hK hKS ((hl.continuousOn.pow 2).mul ((hY q).continuousOn.norm.pow 2))
      (fun X hx=>by unfold f; rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hYS q h)),norm_zero]; ring)
  have he {n : ℕ} (q : IKTransportEquation5 n):NativeEnergyIntegrable4 S (e q):=
    nativeWeightedCompact_integrable4 hK hKS ((nativeWeightedYSource_continuousOn4 D P δ η τ t₀ a N q).norm.pow 2)
      (fun X hx=>by
        unfold e
        rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hYS q (nativeWeightedYSource_tsupport4 P δ η τ t₀ a N q h))),norm_zero]; norm_num)
  have h {n : ℕ} (q : IKTransportEquation5 n) :
      nativeEnergyIntegral4 S (f q)≤nativeEnergyIntegral4 S (e q) := by
    have hb:=nativeEulerTransport_energy4 S (y q) l ((hY q).of_le (by norm_num)) hl
      (hK.of_isClosed_subset (isClosed_tsupport _) (hYS q)) ((hYS q).trans hKS) hle
    change (∫ X,nativeLogDensity4 S X*l X^2*‖y q X‖^2)≤
      ∫ X,nativeLogDensity4 S X*e q X at hb
    simpa only [nativeEnergyIntegral4,f,mul_assoc] using hb
  refine ⟨?_,h .B⟩
  have hT : nativeWeightedTransportMass4 P δ η τ t₀ a N =
      fun X=>f .B X+f .Bd X+f .P X+f .dB X+f .dBd X+f .dP X:=by
    funext X
    unfold nativeWeightedTransportMass4 nativeWeightedYEnergy4
    change l X^2*(‖y .B X‖^2+‖y .Bd X‖^2+‖y .P X‖^2+‖y .dB X‖^2+‖y .dBd X‖^2+‖y .dP X‖^2)=_
    unfold f; ring
  have hE : nativeWeightedYSourceEnergy4 P δ η τ t₀ a N =
      fun X=>e .B X+e .Bd X+e .P X+e .dB X+e .dBd X+e .dP X:=rfl
  rw [hT,hE,nativeEnergyIntegral_sum6_4 (hf .B) (hf .Bd) (hf .P) (hf .dB) (hf .dBd) (hf .dP),
    nativeEnergyIntegral_sum6_4 (he .B) (he .Bd) (he .P) (he .dB) (he .dBd) (he .dP)]
  linarith only [h .B,h .Bd,h .P,h .dB,h .dBd,h .dP]

/-- Integration of the derived physical pointwise source estimates,
with the actual compact cutoff support and two-transition error
retained. -/
theorem nativeWeightedIK_sources_integral4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (H : Sym2Field5)
    (b δ η τ t₀ a : ℝ) (N : ℕ)
    (hδ : 0≤δ) (hτ : 0<τ) {Csrc L : ℝ} (hCsrc : 1≤Csrc) (hL : 1≤L)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S)
    (hi : NativeWeightedIKIntegrability5 P H b δ η τ t₀ a N)
    (hRate : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),L≤nativeCappedRate4 S g δ η τ X)
    (hPoint : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v X
      let Y:=nativeWeightedYEnergy4 P δ η τ t₀ a N X
      let R:=nativeWeightedRemainder4 P δ η τ t₀ a N X
      ‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2≤Csrc*(E+Q+Y+R) ∧
      nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤Csrc*(E+Q+Y+R) ∧
      ‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2≤Csrc*(Y+R)) :
    let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
    let E:=nativeEnergyIntegral4 S (nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v)
    let Q:=nativeEnergyIntegral4 S (nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v)
    let Y:=nativeEnergyIntegral4 S (nativeWeightedYEnergy4 P δ η τ t₀ a N)
    let R:=nativeEnergyIntegral4 S (nativeWeightedRemainderShell4 P δ η τ t₀ a N)
    let T:=nativeEnergyIntegral4 S (nativeWeightedTransportMass4 P δ η τ t₀ a N)
    let B:=nativeEnergyIntegral4 S (nativeWeightedBMass4 P δ η τ t₀ a N)
    let Pnorm:=nativeEnergyIntegral4 S (fun X=>‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2)
    Pnorm≤Csrc*(E+Q+Y+R) ∧ T≤Csrc*(E+Q+Y+R) ∧
    B≤Csrc*(Y+R) ∧ L^2*Y≤T := by
  intro v EI QI YI RI TI BI PI
  let K:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v
  let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v
  let Y:=nativeWeightedYEnergy4 P δ η τ t₀ a N
  let R:=nativeWeightedRemainderShell4 P δ η τ t₀ a N
  let T:=nativeWeightedTransportMass4 P δ η τ t₀ a N
  let B:=nativeWeightedBMass4 P δ η τ t₀ a N
  let Pnorm:=fun X=>‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2
  let Ysrc:=nativeWeightedYSourceEnergy4 P δ η τ t₀ a N
  let Bsrc:=fun X=>‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2
  let Yq : ∀{n : ℕ},IKTransportEquation5 n→Vec4→NativeTensorFibre5 n:=fun q=>nativePreparedWeightedY4 P δ η τ t₀ a N q
  have hvS:tsupport v⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedWFrame4 P) hsmall
  have hyS {n : ℕ} (q : IKTransportEquation5 n):tsupport (Yq q)⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedYFrame4 P q) hsmall
  have hy0 {n : ℕ} (q : IKTransportEquation5 n) {X : Vec4} (hx : X∉K):Yq q X=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hyS q h))
  have hys0 {n : ℕ} (q : IKTransportEquation5 n) {X : Vec4} (hx : X∉K):
      nativeWeightedYSource4 P δ η τ t₀ a N q X=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hyS q (nativeWeightedYSource_tsupport4 P δ η τ t₀ a N q h)))
  have hY0 (X : Vec4) (hx : X∉K):Y X=0:=by
    unfold Y nativeWeightedYEnergy4
    change ‖Yq .B X‖^2+‖Yq .Bd X‖^2+‖Yq .P X‖^2+‖Yq .dB X‖^2+‖Yq .dBd X‖^2+‖Yq .dP X‖^2=_
    simp only [hy0 _ hx,norm_zero,zero_pow (by decide : 2≠0),zero_add]
  have hYsrc0 (X : Vec4) (hx : X∉K):Ysrc X=0:=by
    unfold Ysrc nativeWeightedYSourceEnergy4
    simp only [hys0 _ hx,norm_zero,zero_pow (by decide : 2≠0),zero_add]
  have hRnon (X : Vec4):0≤R X:=by
    by_cases hx:X∈nativeSignedShell4 S
    · unfold R nativeWeightedRemainderShell4
      rw [Set.indicator_of_mem hx]
      unfold nativeWeightedRemainder4
      exact mul_nonneg (by positivity) (nativePreparedEnergy_nonneg4 P X)
    · simp [R,nativeWeightedRemainderShell4,hx]
  have hYnon (X : Vec4):0≤Y X:=by unfold Y nativeWeightedYEnergy4; positivity
  have hQnon (X : Vec4):0≤Q X:=by unfold Q nativeWeightedMass4; positivity
  have hEnon (X : Vec4):0≤E X:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  let F:=fun X=>Csrc*(E X+Q X+Y X+R X)
  let G:=fun X=>Csrc*(Y X+R X)
  have hEQ:=nativeEnergyIntegrable_add4 hi.jet hi.mass
  have hEQY:=nativeEnergyIntegrable_add4 hEQ hi.y
  have hEQYR:=nativeEnergyIntegrable_add4 hEQY hi.remainder
  have hYR:=nativeEnergyIntegrable_add4 hi.y hi.remainder
  have hF:NativeEnergyIntegrable4 S F:=nativeEnergyIntegrable_const_mul4 hEQYR Csrc
  have hG:NativeEnergyIntegrable4 S G:=nativeEnergyIntegrable_const_mul4 hYR Csrc
  have hFint : nativeEnergyIntegral4 S F=Csrc*(EI+QI+YI+RI):=by
    unfold F
    rw [nativeEnergyIntegral_const_mul4,nativeEnergyIntegral_add4 hEQY hi.remainder,
      nativeEnergyIntegral_add4 hEQ hi.y,nativeEnergyIntegral_add4 hi.jet hi.mass]
  have hGint : nativeEnergyIntegral4 S G=Csrc*(YI+RI):=by
    unfold G
    rw [nativeEnergyIntegral_const_mul4,nativeEnergyIntegral_add4 hi.y hi.remainder]
  have hPV : ∀ X,Pnorm X≤F X:=by
    intro X
    by_cases hx:X∈K
    · have hs:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) hx
      exact (hPoint X hx).1.trans_eq (by change _=Csrc*(E X+Q X+Y X+R X); rw [show R X=nativeWeightedRemainder4 P δ η τ t₀ a N X by simp [R,nativeWeightedRemainderShell4,hs]])
    · unfold Pnorm
      rw [nativeCappedReferenceOperator_zero_off4 H δ η τ (fun h=>hx (hvS h)),norm_zero]
      unfold F
      rw [zero_pow (by decide : 2≠0)]
      exact mul_nonneg (show 0≤Csrc by linarith)
        (add_nonneg (add_nonneg (add_nonneg (hEnon X) (hQnon X)) (hYnon X)) (hRnon X))
  have hYV : ∀ X,Ysrc X≤F X:=by
    intro X
    by_cases hx:X∈K
    · have hs:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) hx
      exact (hPoint X hx).2.1.trans_eq (by change _=Csrc*(E X+Q X+Y X+R X); rw [show R X=nativeWeightedRemainder4 P δ η τ t₀ a N X by simp [R,nativeWeightedRemainderShell4,hs]])
    · rw [hYsrc0 X hx]
      exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (add_nonneg (hEnon X) (hQnon X)) (hYnon X)) (hRnon X))
  have hBV : ∀ X,Bsrc X≤G X:=by
    intro X
    by_cases hx:X∈K
    · have hs:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) hx
      exact (hPoint X hx).2.2.trans_eq (by change _=Csrc*(Y X+R X); rw [show R X=nativeWeightedRemainder4 P δ η τ t₀ a N X by simp [R,nativeWeightedRemainderShell4,hs]])
    · unfold Bsrc; rw [hys0 .B hx,norm_zero]
      simpa only [zero_pow (by decide : 2≠0)] using mul_nonneg (show 0≤Csrc by linarith) (add_nonneg (hYnon X) (hRnon X))
  have hTrans:=nativeWeightedIK_transport_integral4 D P δ η τ t₀ a N hδ hτ hsmall
  refine ⟨(nativeEnergyIntegral_mono4 hi.psrc hF hPV).trans_eq hFint,
    (hTrans.1.trans (nativeEnergyIntegral_mono4 hi.ysrc hF hYV)).trans_eq hFint,
    (hTrans.2.trans (nativeEnergyIntegral_mono4 hi.bsrc hG hBV)).trans_eq hGint,?_⟩
  have hfloor : ∀ X,L^2*Y X≤T X:=by
    intro X
    by_cases hx:X∈K
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0≤L) (hRate X hx) 2) (hYnon X)
    · unfold T nativeWeightedTransportMass4
      change L^2*Y X≤_ * Y X
      rw [hY0 X hx,mul_zero,mul_zero]
  change L^2*nativeEnergyIntegral4 S Y≤nativeEnergyIntegral4 S T
  rw [←nativeEnergyIntegral_const_mul4 S (L^2) Y]
  exact nativeEnergyIntegral_mono4 (nativeEnergyIntegrable_const_mul4 hi.y (L^2)) hi.t hfloor

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

