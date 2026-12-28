/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKFlatEnergy5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitVanishing5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitCutoff5

@[expose] public noncomputable section

open Filter Finset Function Set Metric
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- Extend the all-order native energy bound to the entire compact
shell, keeping the lower-radius bound away from the supported
horizon. -/
lemma nativePreparedEnergy_flat_for_limit5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) :
    NativeLimitFlatEnergy5 S (nativePreparedEnergy4 P) := by
  intro m
  let r₀:=min 1 (S.r₀/2)
  have hr₀ : 0<r₀:=lt_min zero_lt_one (by linarith [S.hr₀])
  obtain ⟨C,hC,hnear⟩:=nativePreparedEnergy_flat_decay4 D P m
  let K:=compactNativeShell S
  let A:=K∩{X | r₀≤|S.r_fn X|}
  have hK:=compactNativeShell_compact S
  have hKA : A⊆K:=inter_subset_left
  have hKS : K⊆S.U_shell:=compactNativeShell_subset S
  have hrC : ContinuousOn (fun X=>|S.r_fn X|) K:=(S.smooth_r.continuousOn.mono hKS).abs
  have hA : IsCompact A:=hK.of_isClosed_subset
    (hrC.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Ici (a:=r₀))) hKA
  have hAS : A⊆nativeSignedShell4 S:=fun X hx=>⟨hKS hx.1,fun hn=>by
    have hh:=hx.2
    change r₀≤|S.r_fn X| at hh
    rw [hn,abs_zero] at hh
    exact (not_le_of_gt hr₀) hh⟩
  obtain ⟨M,hM⟩:=hA.exists_bound_of_continuousOn ((nativePreparedEnergy_continuousOn4 D P).mono hAS)
  let L:=C+|M|/r₀^m
  have hL:0≤L:=by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro X hx
  by_cases hnearX: |S.r_fn X|<r₀
  · exact (hnear X hx.2 hnearX).trans
      (mul_le_mul_of_nonneg_right (by unfold L; linarith [show 0≤|M|/r₀^m by positivity]) (by positivity))
  · have hXA : X∈A:=⟨hx.1,le_of_not_gt hnearX⟩
    have hE:= (le_abs_self (nativePreparedEnergy4 P X)).trans ((hM X hXA).trans (le_abs_self M))
    have hpow : r₀^m≤|S.r_fn X|^m:=pow_le_pow_left₀ hr₀.le (le_of_not_gt hnearX) _
    have hC' : |M|≤(|M|/r₀^m)*|S.r_fn X|^m := by
      have h:=mul_le_mul_of_nonneg_left hpow (show 0≤|M|/r₀^m by positivity)
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')] at h
    exact hE.trans (hC'.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) (by positivity)))

/-- A single sufficiently small outer logarithmic cutoff fits both
the compact shell and any prescribed strict radius bound. -/
lemma nativeLimit_outer_small_radius_exists5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (t₀ : ℝ) {r₁ : ℝ} (hr₁ : 0<r₁) :
    ∃ a : ℝ,a+1≤t₀∧∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→
      X∈compactNativeShell S ∧ |S.r_fn X|<r₁ := by
  obtain ⟨a₀,ha₀,hsmall⟩:=nativeLimit_outer_small_exists5 D (t₀-1)
  obtain ⟨M,hM⟩:=(compactNativeShell_compact S).exists_bound_of_continuousOn
    ((contDiffOn_collingFactor4 D).continuousOn.mono (compactNativeShell_subset S))
  let K:=1+|M|
  have hK:0<K:=by positivity
  let a:=min a₀ (Real.log (r₁/(2*K))-1)
  have ha:a≤a₀:=min_le_left _ _
  have hb:a+1≤Real.log (r₁/(2*K)):=by
    have h:=min_le_right a₀ (Real.log (r₁/(2*K))-1)
    unfold a; linarith
  refine ⟨a,by linarith [ha,ha₀],?_⟩
  intro X hx hρ
  have hX := hsmall X hx (hρ.trans (Real.exp_le_exp.mpr (by linarith [ha])))
  have hΓ : |collingFactor4 S g X|≤K:=(hM X hX).trans ((le_abs_self M).trans (by unfold K; linarith))
  have hR : |calR4 S g X|≤r₁/(2*K):=hρ.trans
    ((Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log (by positivity)))
  have he : |S.r_fn X|=|collingFactor4 S g X| *|calR4 S g X|:=by
    unfold calR4
    rw [abs_div]
    field_simp [abs_ne_zero.mpr (collingFactor4_pos S g X).ne']
  refine ⟨hX,?_⟩
  rw [he]
  calc
    _≤K*(r₁/(2*K)):=mul_le_mul hΓ hR (abs_nonneg _) hK.le
    _=r₁/2:=by field_simp [hK.ne']
    _<r₁:=by linarith

lemma nativeCappedRate_large_floor5 (_D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {δ η : ℝ} (hδ : 0≤δ) (hδ' : δ<1/2) (_hη : 0<η) (t₀ L : ℝ) :
    ∃ T>0,∀ τ≥T,0<τ∧capLogRadius5 η τ≤t₀∧
      ∀ X∈nativeSignedShell4 S,nativeCalibratedLog4 S g X≤t₀→L≤nativeCappedRate4 S g δ η τ X := by
  have hmin:=cappedLambda_min_tendsto5 (η:=η) hδ' t₀
  have hEv : ∀ᶠ τ : ℝ in atTop,L≤τ*Real.exp (-δ*(t₀-capLogRadius5 η τ)) :=
    hmin.eventually (eventually_ge_atTop L)
  obtain ⟨T₁,hT₁⟩:=eventually_atTop.mp hEv
  let T:=max 1 (max T₁ (Real.exp ((Real.log η-t₀)/2)))
  have hT:0<T:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨T,hT,fun τ hτ=>?_⟩
  have ht:0<τ:=hT.trans_le hτ
  have hlog : (Real.log η-t₀)/2≤Real.log τ:=by
    apply (Real.le_log_iff_exp_le ht).2
    exact (le_max_right T₁ _).trans ((le_max_right 1 _).trans hτ)
  have hcap:capLogRadius5 η τ≤t₀:=by unfold capLogRadius5; linarith
  refine ⟨ht,hcap,fun X hx hX=>?_⟩
  exact (hT₁ τ ((le_max_left T₁ _).trans ((le_max_right 1 _).trans hτ))).trans
    (cappedLambda5_uniform_lower hδ ht hcap hX)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

