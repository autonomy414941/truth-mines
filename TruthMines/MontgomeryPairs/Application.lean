module

public import TruthMines.MontgomeryPairs.Main
public import TruthMines.MontgomeryPairs.Zeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Long averages for the critical zeros, conditional on analytic inputs

The five moment limits here have the integral values in Xu. We also
assume the upper side of the explicit formula with a vanishing uniform
error and a continuous mean-square estimate for the differentiated
product. The theorem does not prove these number-theoretic inputs.
-/

@[expose] public section

noncomputable section

open Real Filter Finset

namespace TruthMines.MontgomeryPairs.Xu

structure Cutoff (W : ℝ → ℝ) : Prop where
  range : ∀ u, W u ∈ Set.Icc 0 1
  support : ∀ u, 0 < W u → u ∈ Set.Icc 1.00001 1.99999
  plateau : ∀ u ∈ Set.Icc left right, W u = 1

def mass (z : Spectrum) (W : ℝ → ℝ) (X : ℝ) := sample z X (data z W X) (fun _ => 1)

def expectation (z : Spectrum) (W : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ) : ℝ :=
  sample z X (data z W X) (fun i => G X (z.γ i)) / mass z W X

/-- Lemmas 2.3 and 4.3 and Corollary 4.4 of Xu, after adding the
real offset to J and uncentring the covariance. -/
def DiscreteMoments (z : Spectrum) (W : ℝ → ℝ) : Prop :=
  let E := expectation z W
  Tendsto (E (fun X t => (D X t).re)) atTop (nhds A) ∧
  Tendsto (E (fun X t => (Q X t).re)) atTop (nhds meanQ) ∧
  Tendsto (E (fun X t => Complex.normSq (D X t))) atTop (nhds secondD) ∧
  Tendsto (E (fun X t => (D X t * star (Q X t)).re)) atTop (nhds mixed) ∧
  Tendsto (E (fun X t => Complex.normSq (Q X t))) atTop (nhds secondQ)

/-- An upper bound from (3.3) of Xu. A finite part of the sum
suffices because every term is nonnegative. -/
def ExplicitFormula (z : Spectrum) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∀ i, z.γ i ∈ Set.Icc X (2*X) →
    ∑ j ∈ range (z.n (2*X)), test (scale X * (z.γ i-z.γ j)) ≤
      k 0 * scale (z.γ i) / scale X - 2 * (J X (ρ (z.γ i))).re + ε

/-- Continuous mollified mean square, with both derivatives taken
on the entire product. The right side has order X (log X)^4. -/
def ContinuousMoment : Prop :=
  ∃ C > 0, ∀ᶠ X in atTop,
    (∫ t in X..2*X, Complex.normSq (deriv (deriv (product X)) (ρ t))) ≤
      C * mainTerm X * scale X^3

variable {z : Spectrum} {W : ℝ → ℝ} {X : ℝ}

private theorem Cutoff.window (h : Cutoff W) (hx : 0 < X) (i : ℕ)
    (hi : 0 < (data z W X).w i) : z.γ i ∈ Set.Icc (1.00001*X) (1.99999*X) := by
  obtain ⟨hl,hu⟩ := h.support (z.γ i / X) hi
  exact ⟨(le_div_iff₀ hx).mp hl, (div_le_iff₀ hx).mp hu⟩

private theorem mass_step (z : Spectrum) (h : Cutoff W) (hx : 0 < X) :
    mass z W X + z.n X ≤ z.n (2*X) := by
  let s := range (z.n (2*X))
  have hs : range (z.n X) ⊆ s := range_mono (z.count_mono (by linarith))
  have he : (∑ i ∈ s, if i ∈ range (z.n X) then (1:ℝ) else 0) = z.n X := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
    simp
  rw [← he]
  unfold mass sample
  rw [← sum_add_distrib]
  apply le_trans _ (show (∑ _i ∈ s, (1:ℝ)) ≤ z.n (2*X) by simp [s])
  apply sum_le_sum
  intro i _
  rw [mul_one]
  split_ifs with hi
  · have hh := (z.count i X).mp (mem_range.mp hi)
    apply add_le_of_nonpos_left
    exact le_of_not_gt fun hw => by linarith [(h.window hx i hw).1]
  · rw [add_zero]
    exact (h.range _).2

private theorem mass_bound (z : Spectrum) (h : Cutoff W) :
    ∀ᶠ X in atTop, mass z W X ≤ 1.00001 * mainTerm X := by
  have hd : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1000000 * log 2)),
    (z.asymptotic.comp hd).eventually_le_const (by norm_num : (1:ℝ) < 1.000001),
    z.asymptotic.eventually_const_le (show (0.999999:ℝ) < 1 by norm_num)]
    with X hx hl hu hb
  have hp := mainTerm_pos hx
  have hx' := zero_lt_one.trans hx
  change (z.n (2*X) : ℝ) / mainTerm (2*X) ≤ 1.000001 at hu
  rw [div_le_iff₀ (mainTerm_pos (by linarith : 1 < 2*X))] at hu
  rw [le_div_iff₀ hp] at hb
  have hh : mainTerm (2*X) ≤ 2.000002 * mainTerm X := by
    rw [mainTerm,mainTerm, ← mul_div_assoc,log_mul (by norm_num) hx'.ne']
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hl hx'.le])
      (by positivity)
  linarith [mass_step z h hx']

private theorem enclosures (hw : Cutoff W) (hm : DiscreteMoments z W) :
    ∀ᶠ X in atTop, Moments z X (data z W X) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm
  obtain ⟨m₁,m₂,m₃,m₄,m₅⟩ := margins
  filter_upwards [mass_bound z hw,h₁.eventually_const_le m₁,h₂.eventually_const_le m₂,
    h₃.eventually_le_const m₃,h₄.eventually_le_const m₄,h₅.eventually_le_const m₅]
    with X hb h₁ h₂ h₃ h₄ h₅
  unfold expectation at *
  have hp : 0 < mass z W X := by
    have hn : 0 ≤ mass z W X := by
      unfold mass sample
      exact sum_nonneg (fun i _ => mul_nonneg (hw.range (z.γ i / X)).1 zero_le_one)
    exact lt_of_le_of_ne hn (fun h => by rw [← h,div_zero] at h₁; norm_num at h₁)
  refine ⟨hb,(le_div_iff₀ hp).mp h₁,(le_div_iff₀ hp).mp h₂,
    (div_le_iff₀ hp).mp h₃,?_,(div_le_iff₀ hp).mp h₅⟩
  simpa only [mass,data,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add] using (div_le_iff₀ hp).mp h₄

private theorem scale_bound {t : ℝ} (hx : 0 < X) (ht : t ∈ Set.Icc X (2*X))
    (hs : 0 < scale X) (hl : 2000000 * (|k 0| * log 2) ≤ scale X) :
    k 0 * scale t / scale X ≤ k 0 + 0.0000005 := by
  have ha : scale X ≤ scale t :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right ht.1 (by positivity))
  have hb : scale t ≤ log 2 + scale X := by
    unfold scale
    rw [← log_mul (by norm_num) (by positivity), ← mul_div_assoc]
    have := hx.trans_le ht.1
    exact log_le_log (by positivity) (div_le_div_of_nonneg_right ht.2 (by positivity))
  apply (div_le_iff₀ hs).mpr
  have hc : k 0 * (scale t-scale X) ≤ |k 0| * log 2 :=
    mul_le_mul (le_abs_self _) (by linarith) (sub_nonneg.mpr ha) (abs_nonneg _)
  linarith only [hc,hl]

private theorem energy (z : Spectrum) (W : ℝ → ℝ) (hx : 0 < X) :
    (∫ t in X..2*X, ((data z W X).f'' t)^2) ≤
      ∫ t in X..2*X, Complex.normSq (deriv (deriv (product X)) (ρ t)) := by
  apply intervalIntegral.integral_mono_on (by linarith : X ≤ 2*X)
    (((data_continuous (z := z) (W := W) (X := X)).pow 2).intervalIntegrable _ _)
    ((Complex.continuous_normSq.comp (product_second_continuous (X := X))).intervalIntegrable _ _)
  intro t _
  simp only [Pi.pow_apply,Function.comp_apply,data,neg_sq,Complex.normSq_apply,← sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem analytic_input (hz : CriticalZeros z) (hw : Cutoff W)
    (hd : DiscreteMoments z W) (hf : ExplicitFormula z) (hc : ContinuousMoment) :
    WindowInput z := by
  obtain ⟨C,hC,he⟩ := hc
  refine ⟨test,C,hC,test_continuous.continuousAt,test_zero,fun _ => sq_nonneg _,?_⟩
  have hs : Tendsto scale atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < (2:ℝ)*π))
  filter_upwards [eventually_gt_atTop (0:ℝ),hs.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_ge_atTop (2000000 * (|k 0| * log 2))),he,
    hf 0.0000005 (by norm_num),enclosures hw hd] with X hx hL hl he hf hm
  refine ⟨data z W X,fun i => (hw.range (z.γ i / X)).1,
    fun i => (hw.range (z.γ i / X)).2,hw.window hx,?_,data_deriv,data_deriv',
    data_continuous,data_zero hz,data_multiple hz,data_detector hz hL,
    (energy z W hx).trans he,?_,hm⟩
  · intro i hi
    exact hw.plateau _ ⟨(le_div_iff₀ hx).mpr hi.1,(div_le_iff₀ hx).mpr hi.2⟩
  · intro i hi
    have hu := hw.window hx i hi
    have ht : z.γ i ∈ Set.Icc X (2*X) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    apply (hf i ht).trans
    simp only [data,Q,Complex.add_re,Complex.ofReal_re,offset]
    linarith only [scale_bound hx ht hL hl]

/-- The two bounds for the positive critical zeros with their true
multiplicities, conditional on the counting asymptotic in Spectrum
and the three analytic inputs displayed in this file. -/
theorem zeta_long_averages (hz : CriticalZeros z) (hw : Cutoff W)
    (hd : DiscreteMoments z W) (hf : ExplicitFormula z) (hc : ContinuousMoment) :
    (∀ᶠ L in atTop, ∀ᶠ T in atTop, ∀ b, z.average T b L < 1.293) ∧
    (∀ b ≥ 0, ∀ᶠ L in atTop, ∀ᶠ T in atTop, 0.936 < z.average T b L) :=
  long_averages (analytic_input hz hw hd hf hc)

end TruthMines.MontgomeryPairs.Xu
