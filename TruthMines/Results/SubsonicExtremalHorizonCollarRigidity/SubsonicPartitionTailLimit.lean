/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPointwiseTailVanishing

/-!
# Ordered limit of the actual summed compact-cutoff inequality

The global inequality is transferred to the disjoint union of
the true chart-support measures, where the polynomial moment
bounds and regularized phase identity apply. The ordered
cutoff-and-regularizer limit then gives almost-everywhere
vanishing of every actual component on the smaller tail.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField}
    (A:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i)

def tailPhaseEnergy (Γ:E4→ℝ) (sgn α β ε:ℝ) (i:Fin p.n) (z:E):ℝ≥0∞:=
  ENNReal.ofReal (Real.exp (subsonicLogPhase α β ε (z 1))^2*(A i).P.logFieldEnergy Γ sgn z)

theorem partition_tail_limit_ae {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {β T C:ℝ} (hβ:0<β) (hC:0≤C)
    (hd:∀ i:Fin p.n,(A i).tailRegion T⊆(A i).P.logDomain Γ)
    (hpoly:∀ i:Fin p.n,∀ n:ℕ,
      (∫⁻ z in (A i).tailRegion T,ENNReal.ofReal ((1+Real.exp (z 1))^n)*
        ENNReal.ofReal ((A i).P.logFieldEnergy Γ sgn z))<⊤)
    (hcut:∀ α≥0,∀ᶠ n:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      let F:=p.tailPhaseEnergy A Γ sgn α β (β/(n:ℝ))
      (∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T,ENNReal.ofReal ((tailCutoff T N (z 1))^2)*F i z)≤
        ENNReal.ofReal C*((∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩{z:E|z 1≤T+1}),F i z)+
          (∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩{z:E|(N:ℝ)-1≤z 1}),F i z))):
    ∀ i:Fin p.n,∀ᵐ z∂(volume.restrict ((A i).tailRegion T)),T+1<z 1→(A i).P.logFieldEnergy Γ sgn z=0:=by
  let μ:=p.totalTailMeasure A T
  let t:=fun x:Fin p.n×E=>x.2 1
  let G:=p.totalTailEnergy A Γ sgn T
  have ht:Measurable t:=(measurable_pi_apply _).comp measurable_snd
  have hG:Measurable G:=p.totalTailEnergy_measurable A hg hΩ hs T hd
  have hpoly':∀ n:ℕ,∫⁻ x,ENNReal.ofReal ((1+Real.exp (t x))^n)*G x ∂μ<⊤:=by
    intro n
    rw [p.totalTail_lintegral]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    refine lt_of_eq_of_lt ?_ (hpoly i n)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) ((A i).tailRegion_measurable T)] with z hz
    unfold G
    rw [p.totalTailEnergy_on A sgn T i hz]
  have hcut':∀ α≥0,∀ᶠ n:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      let F:=logShiftEnergy (fun x=>Real.exp (t x)) G α β n
      (∫⁻ x,ENNReal.ofReal ((tailCutoff T N (t x))^2)*F x ∂μ)≤
        ENNReal.ofReal C*((∫⁻ x in {x|T≤t x∧t x≤T+1},F x ∂μ)+
          (∫⁻ x in {x|(N:ℝ)-1≤t x},F x ∂μ)):=by
    intro α hα
    filter_upwards [hcut α hα,eventually_gt_atTop (0:ℕ)] with n hn hn0
    let F:=logShiftEnergy (fun x:Fin p.n×E=>Real.exp (t x)) G α β n
    let H:=p.tailPhaseEnergy A Γ sgn α β (β/(n:ℝ))
    have he(i:Fin p.n)(z:E)(hz:z∈(A i).tailRegion T):F (i,z)=H i z:=by
      unfold F H G logShiftEnergy tailPhaseEnergy
      rw [p.totalTailEnergy_on A sgn T i hz,←ENNReal.ofReal_mul (by
        exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))]
      congr 1
      rw [subsonicLogPhase_sequence hβ hn0]
    have hlowerEq:
        (∫⁻ x in {x:Fin p.n×E|T≤t x∧t x≤T+1},F x ∂μ)=
          ∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩{z:E|z 1≤T+1}),H i z:=by
      have hm:MeasurableSet {x:Fin p.n×E|T≤t x∧t x≤T+1}:=
        (measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const)
      unfold μ
      rw [p.totalTail_setLIntegral A T _ hm]
      refine Finset.sum_congr rfl fun i _=>?_
      have hset:(A i).tailRegion T∩Prod.mk i ⁻¹' {x:Fin p.n×E|T≤t x∧t x≤T+1}=
        (A i).tailRegion T∩{z:E|z 1≤T+1}:=by
        ext z;constructor
        · exact fun hz=>⟨hz.1,hz.2.2⟩
        · exact fun hz=>⟨hz.1,hz.1.2.2,hz.2⟩
      rw [hset]
      exact setLIntegral_congr_fun (((A i).tailRegion_measurable T).inter
        (measurableSet_le (measurable_pi_apply _) measurable_const)) (fun z hz=>he i z hz.1)
    filter_upwards [hn] with N hN
    have hleftEq:(∫⁻ x,ENNReal.ofReal (tailCutoff T N (t x)^2)*F x ∂μ)=
      ∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T,ENNReal.ofReal (tailCutoff T N (z 1)^2)*H i z:=by
      rw [p.totalTail_lintegral]
      exact Finset.sum_congr rfl fun i _=>setLIntegral_congr_fun ((A i).tailRegion_measurable T)
        (fun z hz=>by rw [he i z hz])
    have hupperEq:(∫⁻ x in {x:Fin p.n×E|(N:ℝ)-1≤t x},F x ∂μ)=
      ∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩{z:E|(N:ℝ)-1≤z 1}),H i z:=by
      rw [p.totalTail_setLIntegral A T _ (measurableSet_le measurable_const ht)]
      exact Finset.sum_congr rfl fun i _=>setLIntegral_congr_fun (((A i).tailRegion_measurable T).inter
        (measurableSet_le measurable_const (measurable_pi_apply _))) (fun z hz=>he i z hz.1)
    change (∫⁻ x,ENNReal.ofReal (tailCutoff T N (t x)^2)*F x ∂μ)≤_
    rw [hleftEq,hlowerEq,hupperEq]
    exact hN
  exact p.totalTailEnergy_ae_zero A
    (subsonic_cutoff_limit_vanishes μ t ht G hG hβ hC hpoly' hcut')

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
