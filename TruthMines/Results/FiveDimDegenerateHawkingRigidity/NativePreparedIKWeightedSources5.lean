/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKWeightedAlgebra5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKFlatEnergy5

@[expose] public noncomputable section

open Filter Finset Function Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativeWeightedJetEnergy4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (v : Vec4→NativeTensorFibre5 3) (X : Vec4) : ℝ :=
  ∑ i : Fin 5,‖nativeBundleDirectional4 (nativeReferenceBase4 S g a b i)
    (nativeReferenceSpin4 S g a b i) v X‖^2

def nativeWeightedYEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  ‖nativePreparedWeightedY4 P δ η τ t₀ a N .B X‖^2+
  ‖nativePreparedWeightedY4 P δ η τ t₀ a N .Bd X‖^2+
  ‖nativePreparedWeightedY4 P δ η τ t₀ a N .P X‖^2+
  ‖nativePreparedWeightedY4 P δ η τ t₀ a N .dB X‖^2+
  ‖nativePreparedWeightedY4 P δ η τ t₀ a N .dBd X‖^2+
  ‖nativePreparedWeightedY4 P δ η τ t₀ a N .dP X‖^2

def nativeWeightedYSource4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) {n : ℕ} (q : IKTransportEquation5 n) (X : Vec4) : NativeTensorFibre5 n :=
  nativeEulerDerivative4 S (nativePreparedWeightedY4 P δ η τ t₀ a N q) X+
    nativeCappedRate4 S g δ η τ X • nativePreparedWeightedY4 P δ η τ t₀ a N q X

def nativeWeightedYSourceEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  ‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2+
  ‖nativeWeightedYSource4 P δ η τ t₀ a N .Bd X‖^2+
  ‖nativeWeightedYSource4 P δ η τ t₀ a N .P X‖^2+
  ‖nativeWeightedYSource4 P δ η τ t₀ a N .dB X‖^2+
  ‖nativeWeightedYSource4 P δ η τ t₀ a N .dBd X‖^2+
  ‖nativeWeightedYSource4 P δ η τ t₀ a N .dP X‖^2

def nativeWeightedRemainder4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  (nativeCappedAmplitude4 S g δ η τ t₀ X)^2*
    ((nativeLimitCutoffRate4 S g a N X)^2+(nativeLimitCutoffRateDerivative4 S g a N X)^2)*
    nativePreparedEnergy4 P X

lemma nativeWeightedYEnergy_eq4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) :
    nativeWeightedYEnergy4 P δ η τ t₀ a N X=
      (nativePreparedWeight4 S g δ η τ t₀ a N X)^2*nativePreparedYEnergy4 P X := by
  unfold nativeWeightedYEnergy4 nativePreparedWeightedY4 nativePreparedYEnergy4
  simp only [nativeNorm_smul_sq5]
  ring

lemma nativeWeightedYSourceEnergy_bound4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤
      2*((nativePreparedWeight4 S g δ η τ t₀ a N X)^2*nativePreparedYDerivativeEnergy4 P X+
        (nativeCappedAmplitude4 S g δ η τ t₀ X*nativeLimitCutoffRate4 S g a N X)^2*nativePreparedYEnergy4 P X) := by
  have h {n : ℕ} (q : IKTransportEquation5 n) :
      ‖nativeWeightedYSource4 P δ η τ t₀ a N q X‖^2≤2*(
        (nativePreparedWeight4 S g δ η τ t₀ a N X)^2*‖nativeEulerDerivative4 S (nativePreparedYFrame4 P q) X‖^2+
        (nativeCappedAmplitude4 S g δ η τ t₀ X*nativeLimitCutoffRate4 S g a N X)^2*‖nativePreparedYFrame4 P q X‖^2) := by
    unfold nativeWeightedYSource4
    rw [nativePreparedWeightedY_euler_eq4 D P δ η τ t₀ a N q hx]
    have hh:=nativeNorm_add_sq_le5
      ((nativePreparedWeight4 S g δ η τ t₀ a N X) • nativeEulerDerivative4 S (nativePreparedYFrame4 P q) X)
      ((nativeCappedAmplitude4 S g δ η τ t₀ X*nativeLimitCutoffRate4 S g a N X) • nativePreparedYFrame4 P q X)
    rw [nativeNorm_smul_sq5,nativeNorm_smul_sq5] at hh
    exact hh
  unfold nativeWeightedYSourceEnergy4 nativePreparedYDerivativeEnergy4 nativePreparedYEnergy4
  linarith only [h .B,h .Bd,h .P,h .dB,h .dBd,h .dP]

/-- Actual pointwise weighted sources, uniformly in both cutoff
locations and in the Carleman parameter. All loss is supported by the
two differentiated logarithmic transitions. -/
theorem nativeWeightedIK_sources_uniform4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ r₁ C,0<r₁∧r₁≤min 1 (S.r₀/2)∧1≤C∧
      ∀ δ η τ t₀ a N,∀ X∈nativeSignedShell4 S,|S.r_fn X|<r₁→1≤nativeCappedRate4 S g δ η τ X→
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=(nativeCappedRate4 S g δ η τ X)^2*‖v X‖^2
      let Y:=nativeWeightedYEnergy4 P δ η τ t₀ a N X
      let R:=nativeWeightedRemainder4 P δ η τ t₀ a N X
      ‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2≤C*(E+Q+Y+R) ∧
      nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤C*(E+Q+Y+R) ∧
      ‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2≤C*(Y+R) := by
  intro H
  obtain ⟨r₀,C₀,hr₀,hr₀',hC₀,h0⟩:=nativePreparedIK_sources_uniform4 D P hΩ hsub hAs hBs hA hB
  obtain ⟨C₁,hC₁,h1⟩:=nativeReferenceNormal_compact_bound4 S
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  obtain ⟨C₂,hC₂,h2⟩:=nativeSliceFamily_compact_bound4 S
    (fun i=>(nativeMultiplierCoefficient_smooth4 hH i).continuousOn)
  obtain ⟨C₃,hC₃,h3⟩:=nativeMultiplierRadial_near_one4 D hΩ hsub hAs hBs hA hB
  obtain ⟨C₄,hC₄,h4⟩:=nativeMultiplierDivergence_small4 D hΩ hsub hAs hBs hA hB
  let r₁:=min 1 r₀
  let K:=1+C₀+C₁+C₂+C₃+C₄
  let L:=1+20*K^2
  let C:=4*(K*L+102*K^2)+2*(K*L+1)+2*(K+1)+1
  have hK:1≤K:=by unfold K; linarith
  have hL:1≤L:=by unfold L; linarith [sq_nonneg K]
  obtain ⟨hC,hCW,hCT,hCB⟩:=nativeWeightedSource_constant_le5 hK hL
  refine ⟨r₁,C,lt_min zero_lt_one hr₀,le_min (min_le_left _ _) ((min_le_right _ _).trans hr₀'),hC,?_⟩
  intro δ η τ t₀ a N X hx hr hl v E Q Y R
  let p:=nativeCappedAmplitude4 S g δ η τ t₀ X
  let χ:=nativeLimitCutoff4 S g a N X
  let χ₁:=nativeLimitCutoffRate4 S g a N X
  let χ₂:=nativeLimitCutoffRateDerivative4 S g a N X
  let l:=nativeCappedRate4 S g δ η τ X
  let u:=nativePreparedWFrame4 P
  let G:=nativePreparedEnergy4 P X
  let J:=nativePreparedJetEnergy4 P X
  let Y₀:=nativePreparedYEnergy4 P X
  let S₁:=E+Q+Y+R
  have hG : 0≤G:=nativePreparedEnergy_nonneg4 P X
  have hJ : 0≤J:=nativePreparedJetEnergy_nonneg4 P X
  have hY₀ : 0≤Y₀:=nativePreparedYEnergy_nonneg4 P X
  have hJG : J≤G:=le_add_of_nonneg_right hY₀
  have hYG : Y₀≤G:=le_add_of_nonneg_left hJ
  have huG : ‖u X‖^2≤G:=(le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _) : ‖u X‖^2≤J).trans hJG
  have hE:0≤E:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hQ:0≤Q:=by unfold Q; positivity
  have hY:0≤Y:=by unfold Y nativeWeightedYEnergy4; positivity
  have hR:0≤R:=by unfold R nativeWeightedRemainder4; exact mul_nonneg (by positivity) hG
  have hS₁:0≤S₁:=by unfold S₁; positivity
  have hYeq:Y=(p*χ)^2*Y₀:=nativeWeightedYEnergy_eq4 P δ η τ t₀ a N X
  have hRdef:R=p^2*(χ₁^2+χ₂^2)*G:=rfl
  have hR₁:(p*χ₁)^2*G≤R:=by rw [hRdef]; nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg p) (sq_nonneg χ₂)) hG]
  have hR₂:(p*χ₂)^2*G≤R:=by rw [hRdef]; nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg p) (sq_nonneg χ₁)) hG]
  have hr':|S.r_fn X|<S.r₀/2:=(hr.trans_le (min_le_right _ _)).trans_le hr₀'
  have hr0':|S.r_fn X|<r₀:=hr.trans_le (min_le_right _ _)
  have hnorm (i : Fin 5):|nativeReferenceNormal4 S i X|≤K:=(h1 X hx.1 hr' i).trans (by unfold K; linarith)
  have hc (i : Fin 5):|nativeMultiplierCoefficient4 S H i X|≤K:=(h2 X hx.1 hr' i).trans (by unfold K; linarith)
  let h:=nativeMultiplierRadial4 S H X
  let j:=nativeReferenceMultiplierDiv4 S g Ω₁ Ω₂ H X
  have hhr:|S.r_fn X|≤1:=(hr.trans_le (min_le_left _ _)).le
  have hh : |h|≤K:=by
    have ha:|h-1|≤C₃*|S.r_fn X|:=h3 X hx.1 hr'
    have hb:|h-1|≤C₃:=ha.trans (mul_le_of_le_one_right hC₃ hhr)
    have hc:= (abs_add_le (h-1) 1).trans (add_le_add hb (le_refl |(1:ℝ)|))
    rw [sub_add_cancel,abs_one] at hc
    exact hc.trans (by unfold K; linarith)
  have hj : |j|≤K:=(h4 X hx hr').trans ((mul_le_of_le_one_right hC₄ hhr).trans (by unfold K; linarith))
  have hJcut:(p*χ)^2*J≤L*(E+Q+R):=
    nativeWeightedJet_energy_le5 (u X) (v X) (fun i=>nativePreparedReferenceJet4 P i X)
      (fun i=>nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
        (nativeReferenceSpin4 S g Ω₁ Ω₂ i) v X) p χ χ₁ l (fun i=>nativeReferenceNormal4 S i X) hK hl hR
      hnorm rfl (nativePreparedWeightedW_jet_eq4 D P δ η τ t₀ a N hx)
      ((mul_le_mul_of_nonneg_left huG (sq_nonneg (p*χ₁))).trans hR₁)
  have hGcut:(p*χ)^2*G≤L*S₁:=by
    change (p*χ)^2*(J+Y₀)≤_
    rw [mul_add,←hYeq]
    unfold S₁
    nlinarith only [hJcut,mul_nonneg (sub_nonneg.mpr hL) hY]
  obtain ⟨hWave,hTrans,hBonly⟩:=h0 X hx hr0'
  have hWm : ‖nativePreparedWave4 P A B X‖^2≤K*G:=
    hWave.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith : C₀≤K) hG)
  have hTm : nativePreparedYDerivativeEnergy4 P X≤K*G:=
    hTrans.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith : C₀≤K) hG)
  have hBm : ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .B) X‖^2≤K*Y₀:=
    hBonly.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith : C₀≤K) hY₀)
  let w:=nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H u X
  have hw : ‖w‖^2≤25*K^2*G:=by
    unfold w nativeReferenceMultiplierDeriv4
    rw [nativeBundleMultiplier_directional4]
    have hb:=nativeNorm_sum_sq_le5 (fun i=>nativeMultiplierCoefficient4 S H i X)
      (fun i=>nativePreparedReferenceJet4 P i X) (by linarith : 0≤K) hc
    norm_num at hb
    change ‖∑ i,nativeMultiplierCoefficient4 S H i X • nativePreparedReferenceJet4 P i X‖^2≤_
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (sq_nonneg ‖u X‖) : (∑ i,‖nativePreparedReferenceJet4 P i X‖^2)≤J).trans hJG)
      (by positivity))
  have h0cut : ‖(p*χ) • nativePreparedWave4 P A B X‖^2≤K*L*S₁:=by
    rw [nativeNorm_smul_sq5]
    have h:=mul_le_mul_of_nonneg_left hWm (sq_nonneg (p*χ))
    have h':=mul_le_mul_of_nonneg_left hGcut (by linarith : 0≤K)
    nlinarith only [h,h']
  have h1cut : ‖(2*p*χ₁) • w‖^2≤100*K^2*R:=by
    rw [nativeNorm_smul_sq5]
    have ha:=mul_le_mul_of_nonneg_left hw (sq_nonneg (2*p*χ₁))
    have hb:=mul_le_mul_of_nonneg_left hR₁ (show 0≤100*K^2 by positivity)
    nlinarith only [ha,hb]
  have hh2 : h^2≤K^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hj2 : j^2≤K^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hscalar : (p*(χ₂*h+χ₁*j))^2≤2*K^2*(p^2*(χ₁^2+χ₂^2)):=by
    have h1:=mul_le_mul_of_nonneg_right hh2 (sq_nonneg χ₂)
    have h2:=mul_le_mul_of_nonneg_right hj2 (sq_nonneg χ₁)
    have h3: (χ₂*h+χ₁*j)^2≤2*K^2*(χ₁^2+χ₂^2):=by nlinarith only [sq_nonneg (χ₂*h-χ₁*j),h1,h2]
    have h4:=mul_le_mul_of_nonneg_left h3 (sq_nonneg p)
    nlinarith only [h4]
  have h2cut : ‖(p*(χ₂*h+χ₁*j)) • u X‖^2≤2*K^2*R:=by
    rw [nativeNorm_smul_sq5]
    have h1:=mul_le_mul_of_nonneg_left huG (sq_nonneg (p*(χ₂*h+χ₁*j)))
    have h2:=mul_le_mul_of_nonneg_right hscalar hG
    rw [hRdef]
    nlinarith only [h1,h2]
  have hRle:R≤S₁:=by unfold S₁; linarith
  have hWaveV : ‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2≤4*(K*L+102*K^2)*S₁:=by
    rw [nativePreparedWeightedWave_eq4 D P hAs hBs hA hB δ η τ t₀ a N hx]
    change ‖(p*χ) • nativePreparedWave4 P A B X+(2*p*χ₁) • w+(p*(χ₂*h+χ₁*j)) • u X‖^2≤_
    exact nativeWeightedWave_parts_le5 _ _ _ hRle h0cut h1cut h2cut
  have hTransV : nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤2*(K*L+1)*S₁:=by
    have ht:=nativeWeightedYSourceEnergy_bound4 D P δ η τ t₀ a N hx
    change nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤2*((p*χ)^2*nativePreparedYDerivativeEnergy4 P X+(p*χ₁)^2*Y₀) at ht
    have h1:=mul_le_mul_of_nonneg_left hTm (sq_nonneg (p*χ))
    have h2:=mul_le_mul_of_nonneg_left hGcut (by linarith : 0≤K)
    have h3: (p*χ₁)^2*Y₀≤R:=(mul_le_mul_of_nonneg_left hYG (sq_nonneg _)).trans hR₁
    have ha : (p*χ)^2*nativePreparedYDerivativeEnergy4 P X≤K*L*S₁:=
      h1.trans (by rw [show (p*χ)^2*(K*G)=K*((p*χ)^2*G) by ring]; exact h2.trans_eq (by ring))
    exact nativeWeightedTransportParts_le5 ht ha h3 hRle
  have hBV : ‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2≤2*(K+1)*(Y+R):=by
    unfold nativeWeightedYSource4
    rw [nativePreparedWeightedY_euler_eq4 D P δ η τ t₀ a N .B hx]
    change ‖(p*χ) • nativeEulerDerivative4 S (nativePreparedYFrame4 P .B) X+(p*χ₁) • nativePreparedYFrame4 P .B X‖^2≤_
    have ht:=nativeNorm_add_sq_le5 ((p*χ) • nativeEulerDerivative4 S (nativePreparedYFrame4 P .B) X)
      ((p*χ₁) • nativePreparedYFrame4 P .B X)
    simp only [nativeNorm_smul_sq5] at ht
    have h1:=mul_le_mul_of_nonneg_left hBm (sq_nonneg (p*χ))
    have hBsmall:‖nativePreparedYFrame4 P .B X‖^2≤G:=by
      apply LE.le.trans _ hYG
      unfold Y₀ nativePreparedYEnergy4
      linarith only [sq_nonneg ‖nativePreparedYFrame4 P .Bd X‖,sq_nonneg ‖nativePreparedYFrame4 P .P X‖,
        sq_nonneg ‖nativePreparedYFrame4 P .dB X‖,sq_nonneg ‖nativePreparedYFrame4 P .dBd X‖,sq_nonneg ‖nativePreparedYFrame4 P .dP X‖]
    have h2: (p*χ₁)^2*‖nativePreparedYFrame4 P .B X‖^2≤R:=(mul_le_mul_of_nonneg_left hBsmall (sq_nonneg _)).trans hR₁
    have hb : (p*χ)^2*‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .B) X‖^2≤K*Y:=
      h1.trans_eq (by rw [hYeq]; ring)
    exact nativeWeightedBParts_le5 (by linarith : 0≤K) hY hR ht hb h2
  exact ⟨hWaveV.trans (mul_le_mul_of_nonneg_right hCW hS₁),
    hTransV.trans (mul_le_mul_of_nonneg_right hCT hS₁),
    hBV.trans (mul_le_mul_of_nonneg_right hCB (add_nonneg hY hR))⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

