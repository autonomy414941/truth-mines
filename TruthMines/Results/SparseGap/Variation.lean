module

public import TruthMines.Results.SparseGap.Smooth

/-!
# The cost of passing through a small disk

Integrate the absolute derivative of r arctan(f/r) between successive
stationary points. Only the range of this primitive and the number of
stationary points matter.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Finset Real MeasureTheory intervalIntegral

variable {a b : ℝ} {f g : ℝ → ℝ}

private lemma fixed_sign (hg : Continuous g) (hz : ∀ t ∈ Set.Ioo a b, g t ≠ 0) :
    (∀ t ∈ Set.Ioo a b, 0 ≤ g t) ∨ ∀ t ∈ Set.Ioo a b, g t ≤ 0 := by
  by_contra! h
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  rcases le_total x y with hxy | hyx
  · obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hxy hg.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (g x) (g y) from ⟨hx',hy'⟩)
    exact hz t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩ he
  · obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' hyx hg.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (g x) (g y) from ⟨hx',hy'⟩)
    exact hz t ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩ he

private lemma one_piece (hab : a ≤ b) (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    {C : ℝ} (hf : ∀ t, |f t| ≤ C) (hz : ∀ t ∈ Set.Ioo a b, g t ≠ 0) :
    ∫ t in a..b, |g t| ≤ 2*C := by
  have he := integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hg.intervalIntegrable a b)
  have ha := abs_le.mp (hf a)
  have hb := abs_le.mp (hf b)
  rcases fixed_sign hg hz with hp | hn
  · have hh : Set.EqOn (fun t ↦ |g t|) g (Set.uIoo a b) := by
      rw [Set.uIoo_of_le hab]
      exact fun t ht ↦ abs_of_nonneg (hp t ht)
    rw [integral_congr_uIoo hh, he]
    linarith
  · have hh : Set.EqOn (fun t ↦ |g t|) (fun t ↦ -g t) (Set.uIoo a b) := by
      rw [Set.uIoo_of_le hab]
      exact fun t ht ↦ abs_of_nonpos (hn t ht)
    rw [integral_congr_uIoo hh, intervalIntegral.integral_neg, he]
    linarith

private lemma variation (hab : a ≤ b) (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    {C : ℝ} (hf : ∀ t, |f t| ≤ C) (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Ioo a b)
    (hz : ∀ t ∈ Set.Ioo a b, g t = 0 → t ∈ s) :
    ∫ t in a..b, |g t| ≤ (#s + 1 : ℝ) * (2*C) := by
  induction hn : #s using Nat.strong_induction_on generalizing s a with
  | h n ih =>
    by_cases h : s.Nonempty
    · let u := s.min' h
      have hu : u ∈ s := min'_mem s h
      obtain ⟨ha,hb⟩ := hs u hu
      have hl := one_piece ha.le hg hd hf fun t ht he ↦
        ht.2.not_ge (min'_le s t (hz t ⟨ht.1,ht.2.trans hb⟩ he))
      have hr := ih #(s.erase u) (hn ▸ card_erase_lt_of_mem hu) hb.le (s.erase u)
        (by
          intro t ht
          obtain ⟨hne,ht⟩ := mem_erase.mp ht
          exact ⟨lt_of_le_of_ne (min'_le s t ht) hne.symm,(hs t ht).2⟩)
        (fun t ht he ↦ mem_erase.mpr ⟨ht.1.ne',hz t ⟨ha.trans ht.1,ht.2⟩ he⟩) rfl
      have he : (#(s.erase u) : ℝ) + 1 = n := by
        exact_mod_cast (card_erase_add_one hu).trans hn
      rw [← integral_add_adjacent_intervals (hg.abs.intervalIntegrable a u)
        (hg.abs.intervalIntegrable u b)]
      rw [he] at hr
      linarith
    · have h0 := one_piece hab hg hd hf fun t ht he ↦ h ⟨t,hz t ht he⟩
      rw [← hn,not_nonempty_iff_eq_empty.mp h]
      simpa using h0

def FewZeros (d : ℕ) (g : ℝ → ℝ) : Prop :=
  (∀ t, g t = 0) ∨ ∃ s : Finset ℝ, #s ≤ 2*d ∧ (∀ t ∈ s, t ∈ Set.Ioo 0 (2*π)) ∧
    ∀ t ∈ Set.Ioo 0 (2*π), g t = 0 → t ∈ s

def weight (r x : ℝ) : ℝ := r^2 / (r^2 + x^2)

theorem weighted_variation (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    {d : ℕ} (hz : FewZeros d g) {r : ℝ} (hr : 0 < r) :
    avg (fun t ↦ weight r (f t) * |g t|) ≤ (2*d+1 : ℝ)*r := by
  rcases hz with h | ⟨s,hs,hs',hz⟩
  · simp only [h,abs_zero,mul_zero,avg_const]
    positivity
  let F := fun t ↦ r * arctan (f t / r)
  let G := fun t ↦ weight r (f t) * g t
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hG : Continuous G := by
    unfold G weight
    exact Continuous.mul (Continuous.div continuous_const (by fun_prop)
      (fun t ↦ by positivity)) hg
  have hD (t) : HasDerivAt F (G t) t := by
    convert! (((hd t).div_const r).arctan).const_mul r using 1
    unfold G weight
    field_simp
  have hF (t) : |F t| ≤ r * π := by
    rw [show F t = _ from rfl,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [neg_pi_div_two_lt_arctan (f t/r),
      pi_pos],by linarith [arctan_lt_pi_div_two (f t/r),pi_pos]⟩) hr.le
  have ht := variation (by positivity) hG hD hF s hs' fun t hi he ↦ hz t hi
    ((mul_eq_zero.mp he).resolve_left (by unfold weight; positivity))
  have he (t) : |G t| = weight r (f t) * |g t| := by
    unfold G
    rw [abs_mul,abs_of_nonneg (by unfold weight; positivity : 0 ≤ weight r (f t))]
  simp only [he] at ht
  rw [avg,inv_mul_le_iff₀ (by positivity)]
  have hs0 : (#s : ℝ) ≤ 2*d := by exact_mod_cast hs
  exact ht.trans ((mul_le_mul_of_nonneg_right (add_le_add_left hs0 1)
    (by positivity : 0 ≤ 2 * (r * π))).trans_eq (by ring))

end TruthMines.Results.SparseGap
