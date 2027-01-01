/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.MidpointCovariance
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality

/-! # Actual finite-volume energy variance

The full energy is the sum of the original periodic slab scores plus
the exact plaquette-count additive normalization. The Gibbs derivative
and the midpoint covariance bound are computed on the same physical box.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators InnerProductSpace

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ} [NeZero p]
local notation "Box" => (Fin.cons p S : Fin 4→ℕ)
variable [∀ i : Fin 4,NeZero ((Fin.cons p S : Fin 4→ℕ) i)]

/-- The unsubtracted physical energy, i.e. the sum of normalized real
fundamental plaquette traces. -/
def fullEnergy (U : GaugeConfig N Box) : ℝ :=
  Fintype.card (Plaquette4D Box)-wilsonAction 1 U

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] in
theorem fullEnergy_eq_sum (U:GaugeConfig N Box) :
    fullEnergy (S:=S) (N:=N) (p:=p) U=∑ t:Plaquette4D Box,(plaquetteHolonomy U t).1.trace.re/(N:ℝ) := by
  simp only [fullEnergy,wilsonAction,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,mul_one,sub_sub_cancel]

def fullMean (b : ℝ) : ℝ :=
  ∫ U,fullEnergy (S:=S) (N:=N) U ∂wilsonMeasure N Box b

def fullVariance (b : ℝ) : ℝ :=
  ∫ U,(fullEnergy (S:=S) (N:=N) U-fullMean (S:=S) (N:=N) (p:=p) b)^2 ∂wilsonMeasure N Box b

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] in
theorem fullEnergy_continuous : Continuous (fullEnergy (S:=S) (N:=N) (p:=p)) :=
  continuous_const.sub (continuous_wilsonAction 1)

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] in
theorem fullMean_eq_action (b:ℝ) :
    fullMean (S:=S) (N:=N) (p:=p) b=
      (Fintype.card (Plaquette4D Box):ℝ)-(∫ U,wilsonAction 1 U ∂wilsonMeasure N Box b) := by
  unfold fullMean fullEnergy
  rw [integral_sub (integrable_const _) ((continuous_wilsonAction 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [integral_const,probReal_univ]

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] in
theorem fullVariance_nonneg (b:ℝ) : 0≤fullVariance (S:=S) (N:=N) (p:=p) b :=
  integral_nonneg fun _=>sq_nonneg _

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] in
/-- Exact coupling fluctuation-response identity; no derivative of a
thermodynamic-limit energy is used. -/
theorem fullMean_hasDerivAt (b:ℝ) :
    HasDerivAt (fullMean (S:=S) (N:=N) (p:=p)) (fullVariance (S:=S) (N:=N) (p:=p) b) b := by
  let μ:=wilsonMeasure N Box b
  let f:=fullEnergy (S:=S) (N:=N) (p:=p)
  let m:=fullMean (S:=S) (N:=N) (p:=p) b
  have hf:Continuous f:=fullEnergy_continuous
  have hfi:Integrable f μ:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hci:Integrable (fun U=>f U-m) μ:=hfi.sub (integrable_const m)
  have hci':Integrable (fun U=>(f U-m)^2) μ:=
    ((hf.sub continuous_const).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc:(∫ U,f U-m ∂μ)=0:=by
    rw [integral_sub hfi (integrable_const m),integral_const,probReal_univ,one_smul]
    exact sub_self m
  have h := hasDerivAt_wilsonMeasure_integral N hf b
  change HasDerivAt (fullMean (S:=S) (N:=N) (p:=p)) (-(∫ U,
    (wilsonAction 1 U-(∫ V,wilsonAction 1 V ∂μ))*f U ∂μ)) b at h
  have he (U:GaugeConfig N Box) :
      -((wilsonAction 1 U-(∫ V,wilsonAction 1 V ∂μ))*f U)=(f U-m)^2+m*(f U-m):=by
    dsimp [f,m]
    rw [fullMean_eq_action]
    unfold fullEnergy
    ring
  rw [←integral_neg] at h
  simp_rw [he] at h
  rw [integral_add hci' (hci.const_mul m),integral_const_mul,hc,mul_zero,add_zero] at h
  exact h

omit [∀ (j : Fin 3), NeZero (S j)] [NeZero p] in
theorem fullMean_mono : Monotone (fullMean (S:=S) (N:=N) (p:=p)) := by
  apply monotone_of_deriv_nonneg
  · intro b
    exact (fullMean_hasDerivAt (S:=S) (N:=N) (p:=p) b).differentiableAt
  · intro b
    rw [(fullMean_hasDerivAt (S:=S) (N:=N) (p:=p) b).deriv]
    exact fullVariance_nonneg (S:=S) (N:=N) (p:=p) b

omit [NeZero p] in
private theorem centered_score_integrable (b:ℝ) (t:ZMod p) :
    Integrable (centeredOriginalScore (S:=S) (N:=N) b t) (wilsonMeasure N Box b) :=
  ((continuous_originalSlabScore t).sub continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero p] in
private theorem centered_score_product_integrable (b:ℝ) (s t:ZMod p) :
    Integrable (fun U=>centeredOriginalScore (S:=S) (N:=N) b s U*centeredOriginalScore (S:=S) (N:=N) (p:=p) b t U)
      (wilsonMeasure N Box b) :=
  (((continuous_originalSlabScore s).sub continuous_const).mul
    ((continuous_originalSlabScore t).sub continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fullEnergy_sub_mean_eq_sum (b:ℝ) (U:GaugeConfig N Box) :
    fullEnergy (S:=S) (N:=N) (p:=p) U-fullMean (S:=S) (N:=N) (p:=p) b=∑t:ZMod p,centeredOriginalScore (S:=S) (N:=N) (p:=p) b t U := by
  rw [fullMean_eq_action]
  simp only [fullEnergy,centeredOriginalScore,sum_sub_distrib,sum_originalSlabScore,
    sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  have h:=integral_wilsonAction_eq_period_score (S:=S) (N:=N) (p:=p) b
  rw [integral_neg] at h
  linarith

/-- All time pairs on the periodic box are counted with their exact
multiplicity, including coincident pairs. -/
theorem fullVariance_eq_period_sum (b:ℝ) :
    fullVariance (S:=S) (N:=N) (p:=p) b=
      (p:ℝ)*∑t:ZMod p,originalScoreCovariance (S:=S) (N:=N) b t := by
  let f:=centeredOriginalScore (S:=S) (N:=N) (p:=p) b
  let μ:=wilsonMeasure N Box b
  have he (U:GaugeConfig N Box) : (fullEnergy (S:=S) (N:=N) (p:=p) U-fullMean (S:=S) (N:=N) (p:=p) b)^2=
      ∑s:ZMod p,∑t:ZMod p,f s U*f t U:=by
    rw [fullEnergy_sub_mean_eq_sum,pow_two,sum_mul]
    apply sum_congr rfl
    intro t _
    rw [mul_sum]
  unfold fullVariance
  simp_rw [he]
  rw [integral_finsetSum]
  · have h (s:ZMod p) :
        (∫U,∑t:ZMod p,f s U*f t U ∂μ)=∑t:ZMod p,originalScoreCovariance (S:=S) (N:=N) b t:=by
      rw [integral_finsetSum]
      · simp_rw [f,μ,original_centered_pair]
        exact Fintype.sum_equiv (Equiv.subRight s) _ _ (fun _=>rfl)
      · intro t _
        exact centered_score_product_integrable (S:=S) (N:=N) (p:=p) b s t
    change (∑ s:ZMod p,∫U,∑t:ZMod p,f s U*f t U ∂μ)=_
    simp_rw [h,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  · intro s _
    exact integrable_finsetSum _ fun t _=>centered_score_product_integrable (S:=S) (N:=N) (p:=p) b s t

/-- The actual half-period Lehmann variance dominates the diagonal
energy variance and is dominated by the full Gibbs variance. -/
theorem midpoint_square_le_fullVariance {b:ℝ} (hb:0<b) {m:ℕ} (hp:p=2*m+2) (hm:0<m) :
    (p:ℝ)^2*originalScoreCovariance (S:=S) (N:=N) b ((m+1:ℕ):ZMod p)≤fullVariance (S:=S) (N:=N) (p:=p) b := by
  rw [fullVariance_eq_period_sum]
  have h:=sum_le_sum (fun t (_:t∈(univ:Finset (ZMod p)))=>
    original_midpoint_covariance_le (S:=S) (N:=N) hb hp hm t)
  simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] at h
  rw [pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

section TwoPeriods
variable [NeZero (2*p)] [∀ i,NeZero ((Fin.cons (2*p) S : Fin 4→ℕ) i)]

/-- Exact derivative hierarchy from the actual transfer energy score to
the actual finite Wilson fluctuation. The total Lean derivative at
zero log-purity is interpreted as in the verified original inequality. -/
theorem actual_energy_variance_hierarchy {b:ℝ} (hb:0<b) {m:ℕ} (hp:p=2*m+2) (hm:0<m) :
    let T:=transfer N S hb.le
    let A:=insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
    let α:=actualWilsonLogPurity (S:=S) (N:=N) (p:=p)
    let K:ℝ:=(p:ℝ)*Real.sqrt (originalScoreCovariance (S:=S) (N:=N) b ((m+1:ℕ):ZMod p))
    |deriv (angle∘α) b|^2≤scoreVariance T p A ∧
      scoreVariance T p A≤K^2 ∧ K^2≤fullVariance (S:=S) (N:=N) (p:=p) b ∧ fullVariance (S:=S) (N:=N) (p:=p) b=deriv (fullMean (S:=S) (N:=N) (p:=p)) b := by
  intro T A α K
  let j:Fin p:=⟨m+1,by omega⟩
  have hj:ZMod.finEquiv p j=((m+1:ℕ):ZMod p):=by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt (by omega : m+1<p)]
    cases p with
    | zero => exact Fin.elim0 j
    | succ n => rfl
  have hc:=originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb j (by dsimp [j];omega) (by dsimp [j];omega)
  change T.covariance p 1 (j.val-1) A=_ at hc
  have hj':j.val-1=m:=by rfl
  rw [hj',hj] at hc
  have hnon:=originalScoreCovariance_nonneg (N:=N) (S:=S) hb j (by dsimp [j];omega) (by dsimp [j];omega)
  rw [hj] at hnon
  have hK:K^2=(p:ℝ)^2*originalScoreCovariance (S:=S) (N:=N) b ((m+1:ℕ):ZMod p):=by
    dsimp [K]
    rw [mul_pow,Real.sq_sqrt hnon]
  have hsv:0≤scoreVariance T p A:=tsum_nonneg fun i=>mul_nonneg
    (div_nonneg (pow_nonneg (T.nonneg i) _) (T.pos p (by omega)).le) (sq_nonneg _)
  refine ⟨?_,?_,?_,(fullMean_hasDerivAt (S:=S) (N:=N) (p:=p) b).deriv.symm⟩
  · by_cases hα:0<α b
    · have h := (wilson_renyi_covariance_bound (N:=N) (S:=S) hb j (by dsimp [j];omega) (by dsimp [j];omega)).1
      have hd:=actualWilsonLogPurity_hasDerivAt (N:=N) (S:=S) (p:=p) hb (by omega)
      rw [hd.deriv] at h
      have hh:=angle_rate_bound hd hα h
      rw [hh.1.deriv]
      exact (pow_le_pow_left₀ (abs_nonneg _) hh.2 2).trans_eq (Real.sq_sqrt hsv)
    · have hαn:0≤α b:=by
        change 0≤actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b
        rw [actualWilsonLogPurity_eq hb.le]
        exact logPurity_nonneg T (by omega)
      have h0:α b=0:=le_antisymm (le_of_not_gt hα) hαn
      have hmin:IsLocalMin (angle∘α) b:=by
        apply IsMinOn.isLocalMin (s:=univ) _ (by simp)
        intro x _
        change angle (α b)≤angle (α x)
        rw [h0]
        simp only [angle,zero_div,Real.exp_zero,sub_self,Real.sqrt_zero,Real.arctan_zero,mul_zero]
        exact mul_nonneg (by norm_num) (by rw [←Real.arctan_zero];exact Real.arctan_mono (Real.sqrt_nonneg _))
      simpa only [hmin.deriv_eq_zero,abs_zero,zero_pow (by decide : (2:ℕ)≠0)] using hsv
  · have h:=scoreVariance_bound T (p:=p) (n:=m) (by omega) A
    rwa [hc,Complex.ofReal_re,←hK] at h
  · rw [hK]
    exact midpoint_square_le_fullVariance hb hp hm

end TwoPeriods
end TruthMines.Results.YangMills4DMassGap.GrowingCube
