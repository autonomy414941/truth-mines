module

public import TruthMines.Results.AbcDensity.Gain
public import TruthMines.Results.AbcDensity.Statement

/-!
# Approaching the limiting constant from below

The pool endpoints approach exponents 1/2 and infinity. At the same
time the supply parameter approaches 2 and the fraction of height
left for the simplex approaches 1.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting
open scoped Topology

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c A B s σ r K : ℝ}

theorem parameters (hr : r < exponent a b c) :
    ∃ s A l B : ℝ, 0 < s ∧ s < 1 ∧ 0 < A ∧ A ≤ 2 ∧ 1/2 < l ∧ l ≤ 1 ∧ l < B ∧
      A < s/l - s/B ∧
      r < 2*(frequency A s a + frequency A s b + frequency A s c) := by
  let f := fun t => 2 * (frequency (3*t^2-1) t a + frequency (3*t^2-1) t b +
    frequency (3*t^2-1) t c)
  have he : f 1 = exponent a b c := by
    unfold f frequency exponent
    norm_num
  have hc : ContinuousAt f 1 := by unfold f frequency; fun_prop
  have hv : ∀ᶠ t in 𝓝[<] (1:ℝ), r < f t :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds (hr.trans_eq he.symm))
  obtain ⟨t,ht,hu,hw⟩ := (hv.and ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 from self_mem_nhdsWithin).and
    ((eventually_gt_nhds (by norm_num : (3:ℝ)/4 < 1)).filter_mono nhdsWithin_le_nhds))).exists
  have ht₀ : 0 < t := by linarith
  have ht₁ := sub_pos.mpr hu
  refine ⟨t,3*t^2-1,1/(2*t),1/(1-t),ht₀,hu,by nlinarith,by nlinarith,?_,?_,?_,?_,ht⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) ht₁]
    linarith
  · rw [div_div_eq_mul_div,div_div_eq_mul_div]
    linarith

theorem pool_for_three {l : ℝ} (hl : 1/2 < l) (hl' : l ≤ 1) (hB : l < B)
    (hs : 0 < s) (hs' : s < 1) (hA : A < s/l - s/B)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2) (hc : 0 ≤ c) (hc' : c ≤ 2) :
    ∀ᶠ x : ℝ in atTop,
      Pool (primes (x^l) (x^B)) (steps a x + steps b x + steps c x)
        (B*log x) (A/log x) (x^B*x) := by
  filter_upwards [pool_at_scale hl hl' hB hs hs' hA,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hp hx hlx
  apply hp
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [steps_sqrt ha ha' hx hlx,steps_sqrt hb hb' hx hlx,steps_sqrt hc hc' hx hlx]

theorem many_eligible (hl : ∀ ε : ℝ, 0 < ε → SignedBound ε)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 1 < a+b+c) (hr : r < exponent a b c) (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, ∃ t : Finset Signed,
      K * X^(a+b+c-1) * exp (r*scale (log X)) < t.card ∧
        ∀ u ∈ t, Eligible a b c X u := by
  obtain ⟨s,A,l,B,hs,hs',hA,hA',hl₁,hl₂,hl₃,h₄,hr'⟩ := parameters hr
  have hB : 0 < B := by linarith
  obtain ⟨σ,hσ,h₁,h₂,h₃,hD⟩ := choose_slack ha hb hc hd
  obtain ⟨C,hC,hL⟩ := lower_of_signed (hl σ hσ)
  have hfa := frequency_le ha ha' hA' hs hs'
  have hfb := frequency_le hb hb' hA' hs hs'
  have hfc := frequency_le hc hc' hA' hs hs'
  have hP := pool_for_three hl₁ hl₂ hl₃ hs hs' h₄ (frequency_nonneg ..) hfa
    (frequency_nonneg ..) hfb (frequency_nonneg ..) hfc
  have hf := factor_pos
  have hg := gain_limit (frequency_nonneg ..) hfa (frequency_nonneg ..) hfb
    (frequency_nonneg ..) hfc hr' (by positivity : 0 < K * (1280 * factor))
  filter_upwards [capacity_limit hσ h₁ h₂ h₃ hD hC hL hB,
    tendsto_log_atTop.eventually hP,plan_limit ha ha' hA hA' hB hs hs' hσ,
    plan_limit hb hb' hA hA' hB hs hs' hσ,plan_limit hc hc' hA hA' hB hs hs' hσ,
    tendsto_log_atTop.eventually hg,tendsto_log_atTop.eventually_gt_atTop 1]
    with X h hp h₁' h₂' h₃' hg' hx
  have hh := log_pos hx
  obtain ⟨t,ht,hu⟩ := assemble h hp (by positivity) ha' hb' hc' h₁' h₂' h₃'
  have hm := mainTerm_pos a b c (zero_lt_one.trans_le h.x)
  refine ⟨t,lt_of_lt_of_le ?_ ht,hu⟩
  convert mul_lt_mul_of_pos_left hg' hm using 1
  · unfold mainTerm
    field_simp
  · ring

end TruthMines.Results.AbcDensity
