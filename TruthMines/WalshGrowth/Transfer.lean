module

public import TruthMines.WalshGrowth.Induction

/-!
# Conversion from the level-dependent weights to the critical exponent
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

theorem one_le_pr {r : ℝ} (h : 1 ≤ r) : 1 ≤ pr r := by
  unfold pr
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem pr_le_two {r : ℝ} (h : 0 < r) : pr r ≤ 2 := by
  unfold pr
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem pr_mono {r d : ℝ} (h : 0 < r) (hd : r ≤ d) : pr r ≤ pr d := by
  have hh := h.trans_le hd
  unfold pr
  field_simp
  linarith

theorem drop_power {x p q : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1) (hq : 0 < q) (hp : q ≤ p) :
    x^p ≤ x^q := by
  rcases hx.eq_or_lt with he|ha
  · rw [← he, Real.zero_rpow (hq.trans_le hp).ne', Real.zero_rpow hq.ne']
  exact Real.rpow_le_rpow_of_exponent_ge ha hb hp

theorem scale_upper {r L d : ℝ} (hr : 0 < r) (hrd : r ≤ d)
    (hL : 0 < L) (hl : 100 * log d ≤ L) :
    scale L r ≤ exp 1 * d * √r := by
  have hd := hr.trans_le hrd
  have hh : 100/L * log r ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hL]
    linarith [log_le_log hr hrd]
  conv_rhs =>
    rw [sqrt_eq_rpow, rpow_def_of_pos hr, ← exp_log hd, ← exp_add, ← exp_add]
  rw [scale, exp_le_exp]
  linarith [show 0 ≤ 200/r by positivity, log_le_log hr hrd]

variable {ι : Type*} {U S : Finset ι} {a : Finset ι → ℝ} {d : ℕ} {L D M : ℝ}

private theorem convert_entry (hd : 0 < d) (hL : 0 < L)
    (hl : 100 * log d ≤ L) (hD : 0 < D) (hM : D*(exp 1 * d) ≤ M)
    (he : Deg U a d) (hn : potential (scale L) U (shrink D a) ≤ 1) (hs : S ∈ focus U) :
    (|a S|/M)^pr d ≤ (S.card+1:ℝ)*atom (scale L) (shrink D a) S := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hnn := atom_nn (scale_pos L) (shrink D a)
  by_cases ha : a S = 0
  · rw [ha, abs_zero, zero_div, Real.zero_rpow (pr_pos hd').ne']
    exact mul_nonneg (by positivity) (hnn _)
  obtain ⟨hu,hc⟩ := mem_filter.mp hs
  have hr : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have hr' : 0 < (S.card:ℝ) := by linarith
  have hrd : (S.card:ℝ) ≤ d := by exact_mod_cast (le_of_not_gt fun h => ha (he S hu h))
  have hv := scale_pos L S.card
  let z := |shrink D a S| / scale L S.card
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := by
    rw [← Real.rpow_le_rpow_iff hz zero_le_one (pr_pos hr'), Real.one_rpow]
    apply le_trans _ hn
    refine le_trans (le_mul_of_one_le_left (hnn S) (by simp : (1:ℝ) ≤ S.card + 1)) ?_
    exact single_le_sum (f := fun S => (S.card+1:ℝ) * atom (scale L) (shrink D a) S)
      (fun S _ => mul_nonneg (by positivity) (hnn S)) hs
  have h1 : |a S| / M ≤ √(S.card:ℝ) * z := by
    have hh := mul_le_mul_of_nonneg_left (scale_upper hr' hrd hL hl) hD.le
    rw [← mul_assoc] at hh
    have hc' := hh.trans (mul_le_mul_of_nonneg_right hM (sqrt_nonneg _))
    unfold z shrink
    rw [abs_div, abs_of_pos hD, div_div, ← mul_div_assoc, div_le_div_iff₀ hm (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc' (abs_nonneg (a S))]
  refine (Real.rpow_le_rpow (by positivity) h1 (pr_pos hd').le).trans ?_
  rw [Real.mul_rpow (sqrt_nonneg _) hz]
  apply mul_le_mul _ (drop_power hz hz' (pr_pos hr') (pr_mono hr' hrd))
    (by positivity) (by positivity)
  have hh := Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr hr) (pr_le_two hd')
  rw [Real.rpow_two, Real.sq_sqrt hr'.le] at hh
  linarith

private theorem low_l1 (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d) :
    ∑ S ∈ U.powerset with ¬ 2 ≤ S.card, |a S| ≤ 1 + exp 2 * d := by
  have hf : |a ∅| ≤ 1 := by
    have hh := hb (fun _ => 0) (by norm_num)
    have h0 : poly U a (fun _ => 0) = a ∅ := by
      unfold poly
      rw [sum_eq_single ∅]
      · simp
      · intro S _ hs
        obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
        rw [prod_eq_zero hj rfl, mul_zero]
      · simp
    rwa [h0] at hh
  let A := U.powerset.filter fun S => ¬2 ≤ S.card
  rw [← sum_filter_add_sum_filter_not A (fun S => S = ∅)]
  apply add_le_add
  · simpa [sum_filter, A] using hf
  · refine le_trans (le_of_eq ?_) (first_bound hd hb he)
    symm
    refine sum_bij (fun i _ => {i}) ?_ ?_ ?_ ?_
    · intro i hi; simp [A,hi]
    · intro i _ j _ h; simpa using h
    · intro S h
      obtain ⟨hs,hn⟩ := mem_filter.mp h
      obtain ⟨hs,hc⟩ := mem_filter.mp hs
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      exact ⟨i,mem_powerset.mp hs (mem_singleton_self _),rfl⟩
    · intros; rfl

theorem real_moment [DecidableEq ι] [Fintype ι] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (hd : 0 < d) (hL : 1000 ≤ L) (hl : (Fintype.card J:ℝ) = L)
    (hle : 100 * log d ≤ L) (hM : budget L d * (exp 1 * d) ≤ M) (h1 : 1 + exp 2 * d ≤ M)
    (hb : Bdd U a 1) (he : Deg U a d) :
    ∑ S ∈ U.powerset, (|a S|/M)^pr d ≤ 2 := by
  have hp : 0 < L := by linarith
  have hm : 0 < M := lt_of_lt_of_le (by positivity) h1
  have hn := (potential_bound hd hL hl hb he).le
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset ι => 2 ≤ S.card)]
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply add_le_add
  · exact (sum_le_sum (fun _ hS => convert_entry hd hp hle (budget_pos hd hp) hM he hn hS)).trans hn
  · have hh := (low_l1 hd hb he).trans h1
    have hg : ∑ S ∈ U.powerset with ¬2 ≤ S.card, |a S| / M ≤ 1 := by
      rw [← sum_div]; exact (div_le_one hm).mpr hh
    refine le_trans (sum_le_sum (fun S hS => ?_)) hg
    have hu := (single_le_sum (f := fun S => |a S| / M)
      (fun _ _ => by positivity) hS).trans hg
    simpa only [Real.rpow_one] using drop_power (by positivity) hu zero_lt_one
      (one_le_pr (show (1:ℝ) ≤ d by exact_mod_cast hd))

end TruthMines.WalshGrowth
