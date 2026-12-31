/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPhaseSequence
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailCutoff

/-!
# The ordered cutoff and exponential bootstrap limit

First remove the upper cutoff at fixed regularizer using the
finite weighted moment. The lower annulus is bounded uniformly
in the regularizer by the exponential weight at its fixed
endpoint. Only then apply Fatou's lemma and the exponential
half-step iteration. The order of limits is the one in the
logarithmic Carleman proof.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem subsonic_cutoff_limit_vanishes {M:Type*} [MeasurableSpace M]
    (μ:Measure M) (t:M→ℝ) (ht:Measurable t) (G:M→ℝ≥0∞) (hG:Measurable G)
    {β T C:ℝ} (hβ:0<β) (hC:0≤C)
    (hpoly:∀ n:ℕ,∫⁻ p,ENNReal.ofReal ((1+Real.exp (t p))^n)*G p ∂μ<⊤)
    (hcut:∀ α≥0,∀ᶠ n:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      let F:=logShiftEnergy (fun p=>Real.exp (t p)) G α β n
      (∫⁻ p,ENNReal.ofReal ((tailCutoff T N (t p))^2)*F p ∂μ)≤
        ENNReal.ofReal C*((∫⁻ p in {p|T≤t p∧t p≤T+1},F p ∂μ)+
          (∫⁻ p in {p|(N:ℝ)-1≤t p},F p ∂μ))):
    ∀ᵐ p∂μ,T+1<t p→G p=0:=by
  let x:=fun p=>Real.exp (t p)
  let R:=Real.exp (T+1)
  let M₀:=∫⁻ p,G p ∂μ
  have hM₀:M₀≠⊤:=by
    have h:=hpoly 0
    simpa [M₀] using h.ne
  let B:=(C+1)*M₀.toReal
  have hB:0≤B:=mul_nonneg (by linarith) ENNReal.toReal_nonneg
  have hxM:Measurable x:=Real.continuous_exp.measurable.comp ht
  have hest:∀ α≥0,∀ᶠ n:ℕ in atTop,
      (∫⁻ p,logShiftEnergy x G α β n p ∂μ)<⊤→
      (∫⁻ p,logShiftEnergy x G α β n p ∂μ)≤ENNReal.ofReal (B*Real.exp (2*(α+β)*R)):=by
    intro α hα
    filter_upwards [hcut α hα,eventually_gt_atTop (0:ℕ)] with n hn hn0
    intro hfin
    let F:=logShiftEnergy x G α β n
    let K:=ENNReal.ofReal (Real.exp (2*(α+β)*R))
    have hFM:Measurable F:=logShiftEnergy_measurable x G hxM hG α β n
    have hle(p:M)(hp:t p≤T+1):F p≤K*G p:=by
      have hphase:=subsonicLogPhase_upper (α:=α) hβ.le
        (div_pos hβ (Nat.cast_pos.mpr hn0)) (t p)
      have hrad:x p≤R:=Real.exp_le_exp.mpr hp
      have hαβ:0≤α+β:=add_nonneg hα hβ.le
      have hbound:2*subsonicLogPhase α β (β/(n:ℝ)) (t p)≤2*(α+β)*R:=by
        calc
          _≤2*((α+β)*x p):=mul_le_mul_of_nonneg_left hphase (by norm_num)
          _≤2*((α+β)*R):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad hαβ) (by norm_num)
          _=_:=by ring
      have hE:Real.exp (2*α*x p)*logShiftPolynomial β n (x p)≤Real.exp (2*(α+β)*R):=by
        rw [show Real.exp (2*α*x p)*logShiftPolynomial β n (x p)=
          Real.exp (subsonicLogPhase α β (β/(n:ℝ)) (t p))^2 from
            (subsonicLogPhase_sequence hβ hn0 (t p)).symm,←Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by simpa using hbound)
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hE) (by positivity)
    have hlower {S:Set M} (hS:MeasurableSet S) (hSt:∀ p∈S,t p≤T+1):
        (∫⁻ p in S,F p ∂μ)≤K*M₀:=by
      have hh:(∫⁻ p in S,F p ∂μ)≤∫⁻ p in S,K*G p ∂μ:=
        lintegral_mono_ae ((ae_restrict_mem hS).mono fun p hp=>hle p (hSt p hp))
      rw [lintegral_const_mul K hG] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) (by positivity))
    have hLmeas:MeasurableSet {p:M|T≤t p∧t p≤T+1}:=
      (measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const)
    have htail:∫⁻ p in {p:M|T+1≤t p},F p ∂μ≤ENNReal.ofReal C*K*M₀:=by
      apply tailEstimate_remove_upper μ ht hFM hfin.ne (C:=ENNReal.ofReal C) ENNReal.ofReal_ne_top
      filter_upwards [hn] with N hN
      have hN':(∫⁻ p,ENNReal.ofReal (tailCutoff T N (t p)^2)*F p ∂μ)≤
          ENNReal.ofReal C*((∫⁻ p in {p|T≤t p∧t p≤T+1},F p ∂μ)+
            (∫⁻ p in {p|(N:ℝ)-1≤t p},F p ∂μ)):=hN
      refine hN'.trans ?_
      rw [mul_add,mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (hlower hLmeas (fun _ hp=>hp.2)) (show 0≤ENNReal.ofReal C from zero_le)) _
    let A:={p:M|T+1≤t p}
    have hA:MeasurableSet A:=measurableSet_le measurable_const ht
    have hcomp:∫⁻ p in Aᶜ,F p ∂μ≤K*M₀:=
      hlower hA.compl (fun _ hp=>le_of_lt (lt_of_not_ge hp))
    calc
      _=(∫⁻ p in A,F p ∂μ)+(∫⁻ p in Aᶜ,F p ∂μ):=(lintegral_add_compl F hA).symm
      _≤ENNReal.ofReal C*K*M₀+K*M₀:=add_le_add htail hcomp
      _=(ENNReal.ofReal C+1)*K*M₀:=by rw [add_mul,one_mul,add_mul]
      _=ENNReal.ofReal (B*Real.exp (2*(α+β)*R)):=by
        unfold B K
        rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add hC zero_le_one,
          ←ENNReal.ofReal_mul (by linarith)]
        conv_lhs => rw [←ENNReal.ofReal_toReal hM₀,←ENNReal.ofReal_mul (by positivity)]
        congr 1;ring
  have hm:=subsonic_exponential_moments μ x G (fun _=>Real.exp_nonneg _) hxM hG hβ hpoly hest
  have hv:=subsonic_exponential_vanishes μ x G hxM hG hβ hB hm
  filter_upwards [hv] with p hp hT
  exact hp (Real.exp_lt_exp.mpr hT)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
