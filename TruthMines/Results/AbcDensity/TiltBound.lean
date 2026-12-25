module

public import TruthMines.Results.AbcDensity.Cutoff

/-!
# Three simultaneous exponential tilts

Any fixed loss in the secondary coefficient absorbs powers of log X.
All constants in the excluded range and all multiplicities in the
passage between counting conventions are absorbed in this way.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c D J K r s X : ℝ}

lemma absorb (D : ℝ) (hr : r < s) (hK : 0 < K) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, K * (log X)^n * estimate D r X < estimate D s X := by
  have he : 0 < (s-r)/(n+2:ℝ) := div_pos (sub_pos.mpr hr) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop K,tendsto_log_atTop.eventually (little_log he)]
      with X hx hl hk hh
  have hp := zero_lt_one.trans hl
  have h₁ := log_lt_log hK hk
  have h₂ := log_pos hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  rw [← log_lt_log_iff (mul_pos (by positivity) (estimate_pos D r hx)) (estimate_pos D s hx)]
  rw [log_mul (by positivity : 0 < K*(log X)^n).ne'
    (estimate_pos D r hx).ne']
  simp only [estimate, log_mul (by positivity : 0 < X^D).ne' (exp_pos _).ne',
    log_mul hK.ne' (by positivity : 0 < (log X)^n).ne',log_pow,log_exp]
  linarith

lemma total_bound (D : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : J + 2/a + 2/b + 2/c < r) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ,
      estimate D J X * total (tilt a (log X)) N * total (tilt b (log X)) N *
        total (tilt c (log X)) N ≤ estimate D r X := by
  let δ := (r - (J + 2/a + 2/b + 2/c))/3
  have hd : 0 < δ := div_pos (sub_pos.mpr hr) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (tilted_total ha (lt_add_of_pos_right _ hd)),
    tendsto_log_atTop.eventually (tilted_total hb (lt_add_of_pos_right _ hd)),
    tendsto_log_atTop.eventually (tilted_total hc (lt_add_of_pos_right _ hd))] with X hx h₁ h₂ h₃
  intro N
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ N) (estimate_pos D J hx).le)
    (h₂ N) (total_nonneg ..) (mul_nonneg (estimate_pos D J hx).le (exp_pos _).le))
    (h₃ N) (total_nonneg ..) (by unfold estimate; positivity)).trans_eq ?_
  unfold estimate
  simp only [mul_assoc,← exp_add]
  congr 2
  unfold δ
  ring

def budget (D J a b c X : ℝ) :=
  allowance (tilt a (log X)) (tilt b (log X)) (tilt c (log X)) (estimate D J X)

theorem tilted_count (h : Coverage D) (hJ : 0 ≤ J) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hr : J + 2/a + 2/b + 2/c < r) (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ (t.2.2:ℝ) ≤ X ∧ area t ≤ budget D J a b c X (repeats t)) →
      K * (#s:ℝ) < estimate D r X := by
  obtain ⟨r',hr',hr''⟩ := exists_between hr
  have hp : 0 < r' := lt_of_le_of_lt (by positivity) hr'
  filter_upwards [h r' hp,total_bound D ha hb hc hr',eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,absorb D hr'' (by positivity : 0 < 11*K) 1]
      with X hw hh hx hl hf
  obtain ⟨S,hS,hS',ht⟩ := hw
  intro s hs
  have h₁ := ht (s.filter fun t => repeats t ∉ S) (by
    intro t hmem
    obtain ⟨hmem,ht'⟩ := mem_filter.mp hmem
    exact ⟨(hs t hmem).1,(hs t hmem).2.1,ht'⟩)
  have he := estimate_pos D J hx
  have h₂ := area_sum (a := tilt a (log X)) (b := tilt b (log X)) (c := tilt c (log X))
    (s.filter fun t => repeats t ∈ S) hl he.le hS (by
      intro t hmem
      obtain ⟨hmem,ht'⟩ := mem_filter.mp hmem
      obtain ⟨h₁,h₂,h₃⟩ := hs t hmem
      exact ⟨h₁,h₂,ht',h₃⟩)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (add_le_add hS' (hh _)) (by linarith))
  rw [pow_one] at hf
  refine lt_of_le_of_lt ?_ hf
  rw [show 11*K*log X*estimate D r' X = K*(11*log X*estimate D r' X) by ring]
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hi := add_le_add h₃ h₁
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at hi
  linarith only [hi,le_mul_of_one_le_left (estimate_pos D r' hx).le hl]

end TruthMines.Results.AbcDensity
