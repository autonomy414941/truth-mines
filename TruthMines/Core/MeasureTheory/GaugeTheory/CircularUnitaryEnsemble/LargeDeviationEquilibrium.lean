/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationRate
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Unique equilibrium probability

The nonzero Fourier moments separate weak probability measures, and
a uniformly positive contribution from a differing moment gives strict
midpoint convexity of the extended logarithmic cost at finite cost.
Compactness supplies the minimizer. This completes the uniqueness
clause of Hiai–Petz's main theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

private theorem integral_fejerApprox_moments (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (m : ℕ) (f : C(UN 1,ℝ)) :
    (∫ u, fejerApprox m f u ∂ν)=logMean f+2*∑ j : Fin (m+1),
      ((fejerCoefficient m f j).re*realCircleMoment ν (j.val+1)-
      (fejerCoefficient m f j).im*imagCircleMoment ν (j.val+1)) := by
  have hf := f.continuous.integrable_of_hasCompactSupport (μ:=unHaar 1) (HasCompactSupport.of_compactSpace _)
  have hr (j : Fin (m+1)) : Integrable (fun u => (un1Entry u^(j.val+1)).re) ν :=
    (Complex.continuous_re.comp (continuous_un1Entry.pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (j : Fin (m+1)) : Integrable (fun u => (un1Entry u^(j.val+1)).im) ν :=
    (Complex.continuous_im.comp (continuous_un1Entry.pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI (j : Fin (m+1)) : Integrable (fun u =>
      (fejerCoefficient m f j).re*(un1Entry u^(j.val+1)).re-
        (fejerCoefficient m f j).im*(un1Entry u^(j.val+1)).im) ν :=
    ((hr j).const_mul _).sub ((hi j).const_mul _)
  simp_rw [fejerApprox_fourier m f hf,Complex.re_sum,Complex.mul_re]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _
    (fun j _ => hI j)).const_mul _),integral_const_mul,integral_finsetSum]
  · simp_rw [integral_sub ((hr _).const_mul _) ((hi _).const_mul _),integral_const_mul,
      realCircleMoment,imagCircleMoment]
    simp
  · exact fun j _ => hI j

/-- Equality of all positive Fourier coefficients forces equality of the
true probability measures (the zeroth moment is one for both). -/
theorem probability_eq_of_positive_moments (P Q : ProbabilityMeasure (UN 1))
    (hR : ∀ j : ℕ, realCircleMoment P.toMeasure (j+1)=realCircleMoment Q.toMeasure (j+1))
    (hI : ∀ j : ℕ, imagCircleMoment P.toMeasure (j+1)=imagCircleMoment Q.toMeasure (j+1)) :
    P=Q := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(UN 1,ℝ) := ⟨f,f.continuous⟩
  have hp := smoothCircle_tendsto P.toMeasure g.continuous
  have hq := smoothCircle_tendsto Q.toMeasure g.continuous
  have he : (fun m => ∫ u,g u ∂smoothCircle P.toMeasure m) =
      fun m => ∫ u,g u ∂smoothCircle Q.toMeasure m := by
    funext m
    rw [integral_smoothCircle P.toMeasure m g.continuous,integral_smoothCircle Q.toMeasure m g.continuous]
    change (∫ u,fejerApprox m g u ∂P.toMeasure)=∫ u,fejerApprox m g u ∂Q.toMeasure
    simp_rw [integral_fejerApprox_moments,hR,hI]
  rw [he] at hp
  exact tendsto_nhds_unique hp hq

/-- The genuine arithmetic mixture of two probability measures. -/
def midpointProb (P Q : ProbabilityMeasure (UN 1)) : ProbabilityMeasure (UN 1) :=
  ⟨ENNReal.ofReal (1/2:ℝ) • P.toMeasure+ENNReal.ofReal (1/2:ℝ) • Q.toMeasure, by
    constructor
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ]
    simp only [smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

theorem midpointProb_integral (P Q : ProbabilityMeasure (UN 1)) {f : UN 1→ℝ}
    (hf : Continuous f) :
    (∫ u,f u ∂(midpointProb P Q).toMeasure)=
      ((∫ u,f u ∂P.toMeasure)+(∫ u,f u ∂Q.toMeasure))/2 := by
  have hp := hf.integrable_of_hasCompactSupport (μ:=P.toMeasure) (HasCompactSupport.of_compactSpace _)
  have hq := hf.integrable_of_hasCompactSupport (μ:=Q.toMeasure) (HasCompactSupport.of_compactSpace _)
  change (∫ u,f u ∂(ENNReal.ofReal (1/2:ℝ) • P.toMeasure+ENNReal.ofReal (1/2:ℝ) • Q.toMeasure))=_
  rw [integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top) (hq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,smul_eq_mul]
  ring

theorem midpoint_realMoment (P Q : ProbabilityMeasure (UN 1)) (j : ℕ) :
    realCircleMoment (midpointProb P Q).toMeasure j =
      (realCircleMoment P.toMeasure j+realCircleMoment Q.toMeasure j)/2 :=
  midpointProb_integral P Q (Complex.continuous_re.comp (continuous_un1Entry.pow j))

theorem midpoint_imagMoment (P Q : ProbabilityMeasure (UN 1)) (j : ℕ) :
    imagCircleMoment (midpointProb P Q).toMeasure j =
      (imagCircleMoment P.toMeasure j+imagCircleMoment Q.toMeasure j)/2 :=
  midpointProb_integral P Q (Complex.continuous_im.comp (continuous_un1Entry.pow j))

/-- Squared difference of the real and imaginary parts of a Fourier moment. -/
def momentDifferenceSq (P Q : ProbabilityMeasure (UN 1)) (j : ℕ) : ℝ :=
  (realCircleMoment P.toMeasure j-realCircleMoment Q.toMeasure j)^2+
  (imagCircleMoment P.toMeasure j-imagCircleMoment Q.toMeasure j)^2

theorem momentDifferenceSq_nonneg (P Q : ProbabilityMeasure (UN 1)) (j : ℕ) :
    0≤momentDifferenceSq P Q j := by unfold momentDifferenceSq; positivity

theorem exists_positive_momentDifference (P Q : ProbabilityMeasure (UN 1)) (hne : P≠Q) :
    ∃ j : ℕ, 0<momentDifferenceSq P Q (j+1) := by
  by_contra! h
  apply hne
  apply probability_eq_of_positive_moments P Q
  · intro j
    have hh := h j
    unfold momentDifferenceSq at hh
    nlinarith [sq_nonneg (imagCircleMoment P.toMeasure (j+1)-imagCircleMoment Q.toMeasure (j+1))]
  · intro j
    have hh := h j
    unfold momentDifferenceSq at hh
    nlinarith [sq_nonneg (realCircleMoment P.toMeasure (j+1)-realCircleMoment Q.toMeasure (j+1))]

theorem polynomialEnergy_midpoint_gap (P Q : ProbabilityMeasure (UN 1)) (r : ℝ) (l : ℕ) :
    4*polynomialEnergy (midpointProb P Q).toMeasure (midpointProb P Q).toMeasure r l-
      2*polynomialEnergy P.toMeasure P.toMeasure r l-
      2*polynomialEnergy Q.toMeasure Q.toMeasure r l =
      ∑ j ∈ Finset.range l, r^(j+1)/(j+1:ℕ)*momentDifferenceSq P Q (j+1) := by
  simp_rw [polynomialEnergy_moments,midpoint_realMoment,midpoint_imagMoment]
  simp only [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold momentDifferenceSq
  ring

theorem regularEnergy_midpoint_gap (P Q : ProbabilityMeasure (UN 1)) {r : ℝ}
    (hr : 0≤r) (hr1 : r<1) (j : ℕ) :
    r^(j+1)/(j+1:ℕ)*momentDifferenceSq P Q (j+1) ≤
      4*regularEnergy (midpointProb P Q).toMeasure (midpointProb P Q).toMeasure r-
        2*regularEnergy P.toMeasure P.toMeasure r-2*regularEnergy Q.toMeasure Q.toMeasure r := by
  have ht := (((polynomialEnergy_tendsto (midpointProb P Q).toMeasure
    (midpointProb P Q).toMeasure hr hr1).const_mul 4).sub
      ((polynomialEnergy_tendsto P.toMeasure P.toMeasure hr hr1).const_mul 2)).sub
      ((polynomialEnergy_tendsto Q.toMeasure Q.toMeasure hr hr1).const_mul 2)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_ge_atTop (j+1)] with l hl
  rw [polynomialEnergy_midpoint_gap]
  exact Finset.single_le_sum (f:=fun k => r^(k+1)/(k+1:ℕ)*momentDifferenceSq P Q (k+1))
    (fun k _ => mul_nonneg (by positivity) (momentDifferenceSq_nonneg P Q _))
    (Finset.mem_range.mpr (by omega))

/-- A differing moment provides a strictly positive midpoint cost
improvement, uniformly in all radial cutoff indices. -/
theorem unitaryCostApprox_midpoint_strict (V : C(UN 1,ℝ)) (P Q : ProbabilityMeasure (UN 1))
    (hne : P≠Q) :
    ∃ ε : ℝ, 0<ε ∧ ∀ n : ℕ,
      (unitaryCostApprox V n (midpointProb P Q)).toReal+ε≤
        ((unitaryCostApprox V n P).toReal+(unitaryCostApprox V n Q).toReal)/2 := by
  obtain ⟨j,hj⟩ := exists_positive_momentDifference P Q hne
  let ε := radialParameter 0^(j+1)/(j+1:ℕ)*momentDifferenceSq P Q (j+1)/4
  have hε : 0<ε := by
    dsimp [ε]
    exact div_pos (mul_pos (div_pos (pow_pos (radialParameter_pos 0) _) (by positivity)) hj) (by norm_num)
  refine ⟨ε,hε,?_⟩
  intro n
  have hr := regularEnergy_midpoint_gap P Q (radialParameter_pos n).le
    (radialParameter_lt_one n) j
  have hpow : radialParameter 0^(j+1)≤radialParameter n^(j+1) :=
    pow_le_pow_left₀ (radialParameter_pos 0).le (radialParameter_monotone (Nat.zero_le n)) _
  have hb : 4*ε≤radialParameter n^(j+1)/(j+1:ℕ)*momentDifferenceSq P Q (j+1) := by
    dsimp [ε]
    have h := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow (by positivity : (0:ℝ)≤(j+1:ℕ))) hj.le
    linarith
  have h := hb.trans hr
  simp_rw [unitaryCostApprox_toReal,midpointProb_integral P Q V.continuous,correctedEnergy_eq]
  linarith

theorem unitaryRate_exists_zero (V : C(UN 1,ℝ)) : ∃ P, unitaryRate V P=0 := by
  have hl : LowerSemicontinuous (unitaryRate V) :=
    lowerSemicontinuous_iff_isClosed_preimage.2 (unitaryRate_closed_sublevel V)
  have hne : (Set.univ : Set (ProbabilityMeasure (UN 1))).Nonempty :=
    ⟨⟨unHaar 1,inferInstance⟩,mem_univ _⟩
  obtain ⟨P,_,hP⟩ := (hl.lowerSemicontinuousOn Set.univ).exists_isMinOn hne isCompact_univ
  have hP' (Q : ProbabilityMeasure (UN 1)) : unitaryRate V P≤unitaryRate V Q :=
    hP (mem_univ Q)
  have he : unitaryRate V P≤⨅ Q, unitaryRate V Q := le_iInf hP'
  rw [unitaryRate_iInf V] at he
  exact ⟨P,le_antisymm he bot_le⟩

theorem unitaryRate_unique_zero (V : C(UN 1,ℝ)) : ∃! P, unitaryRate V P=0 := by
  obtain ⟨P,hP⟩ := unitaryRate_exists_zero V
  refine ⟨P,hP,?_⟩
  intro Q hQ
  by_contra hne
  have hPc : unitaryCost V P=unitaryMinimumCost V := by simpa [hP] using (unitaryRate_add_minimum V P).symm
  have hQc : unitaryCost V Q=unitaryMinimumCost V := by simpa [hQ] using (unitaryRate_add_minimum V Q).symm
  obtain ⟨ε,hε,hεn⟩ := unitaryCostApprox_midpoint_strict V Q P hne
  let m := (unitaryMinimumCost V).toReal
  have hmfin := unitaryMinimumCost_ne_top V
  have hle (n : ℕ) : (unitaryCostApprox V n (midpointProb Q P)).toReal≤m-ε := by
    have hp : (unitaryCostApprox V n P).toReal≤m := by
      apply ENNReal.toReal_mono hmfin
      rw [← hPc,unitaryCost_eq_iSup]
      exact le_iSup (fun k => unitaryCostApprox V k P) n
    have hq : (unitaryCostApprox V n Q).toReal≤m := by
      apply ENNReal.toReal_mono hmfin
      rw [← hQc,unitaryCost_eq_iSup]
      exact le_iSup (fun k => unitaryCostApprox V k Q) n
    linarith [hεn n]
  have hs : unitaryCost V (midpointProb Q P)≤ENNReal.ofReal (m-ε) := by
    rw [unitaryCost_eq_iSup]
    apply iSup_le
    intro n
    have hfin : unitaryCostApprox V n (midpointProb Q P)≠⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hm : 0<m := ENNReal.toReal_pos (unitaryMinimumCost_pos V).ne' hmfin
  have hlt : ENNReal.ofReal (m-ε)<unitaryMinimumCost V := by
    rw [← ENNReal.ofReal_toReal hmfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hm).2 (by linarith)
  exact hlt.not_ge ((unitaryMinimumCost_le V (midpointProb Q P)).trans hs)

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
