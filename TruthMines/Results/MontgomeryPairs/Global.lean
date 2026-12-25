module

public import TruthMines.Results.MontgomeryPairs.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a smooth window to the initial segment of the spectrum

A centre below T can see a neighbour just above T. We enlarge only the
second cutoff to T+1 in the induction. This avoids ever needing a bound
on the multiplicity at a cutting point.
-/

@[expose] public section

noncomputable section

open Real Filter Finset

namespace TruthMines.Results.MontgomeryPairs

theorem Spectrum.count_mono (z : Spectrum) : Monotone z.n := by
  intro a b hab
  by_contra! h
  exact (lt_irrefl (z.n b)) ((z.count _ b).mpr (((z.count _ a).mp h).trans hab))

theorem mainTerm_pos {T : ℝ} (h : 1 < T) : 0 < mainTerm T :=
  div_pos (mul_pos (zero_lt_one.trans h) (log_pos h)) (by positivity)

theorem mainTerm_top : Tendsto mainTerm atTop atTop :=
  (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop).atTop_div_const (by positivity)

private def seen (z : Spectrum) (T δ : ℝ) (i : ℕ) : Finset ℕ :=
  (range (z.n (T+1))).filter fun j => j ≠ i ∧ |z.γ i-z.γ j| ≤ δ / log T

private def total (z : Spectrum) (T δ : ℝ) : ℝ :=
  ∑ i ∈ range (z.n T), ((seen z T δ i).card : ℝ)

variable {z : Spectrum} {K : ℝ → ℝ} {C X T δ : ℝ} {d : Data}

private theorem close_le_total (z : Spectrum) (hT : 1 < T) (δ : ℝ) :
    z.closePairs T δ ≤ total z T δ := by
  apply sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,hne,he⟩ := mem_filter.mp hj
  have hp := log_pos hT
  rw [Spectrum.freq, abs_mul, abs_of_pos hp, mul_comm] at he
  exact mem_filter.mpr ⟨range_mono (z.count_mono (by linarith)) hj,hne,
    (le_div_iff₀ hp).mpr he⟩

private theorem total_crude (z : Spectrum) {T B : ℝ} (h : T ≤ B) (δ : ℝ) :
    total z T δ ≤ (z.n (B+1) : ℝ)^2 := by
  let n := z.n (B+1)
  have he (i : ℕ) : seen z T δ i ⊆ range n :=
    (filter_subset _ _).trans (range_mono (z.count_mono (by linarith)))
  have hb (i : ℕ) (_ : i ∈ range (z.n T)) : ((seen z T δ i).card : ℝ) ≤ n :=
    Nat.cast_le.mpr ((card_le_card (he i)).trans_eq (card_range _))
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [card_range, nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (z.count_mono (by linarith))) (by positivity)

private theorem Window.split (h : Window z K C X d) (hX : 100000 ≤ X)
    (hL : 1 ≤ scale X) (hd : 0 < δ) (hd' : δ ≤ 1) :
    total z (right*X) δ ≤ total z (left*X) δ + localPairs z X δ d := by
  have h₀ : 0 < X := by linarith
  have hl : 1 < left*X := by unfold left; linarith
  have hr : left*X ≤ right*X := by unfold left right; linarith
  have he : right*X+1 ≤ 2*X := by unfold right; linarith
  have hs : scale X ≤ log (right*X) := by
    apply log_le_log (by positivity)
    apply (div_le_iff₀ (by positivity : 0 < 2*π)).mpr
    unfold right
    nlinarith only [h₀, mul_le_mul_of_nonneg_left Real.two_le_pi h₀.le]
  have hd₀ := div_le_div_of_nonneg_left hd.le (zero_lt_one.trans_le hL) hs
  have hd₁ := div_le_div_of_nonneg_left hd.le (log_pos hl)
    (log_le_log (zero_lt_one.trans hl) hr)
  have ht := z.count_mono hr
  unfold total
  rw [← sum_range_add_sum_Ico _ ht]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨_,hne,hj⟩ := mem_filter.mp hj
    have hu := (z.count _ _).mp (mem_range.mp hi)
    have h₁ := hj.trans (hd₀.trans ((div_le_one (zero_lt_one.trans_le hL)).mpr (hd'.trans hL)))
    have hh := (abs_le.mp h₁).1
    exact mem_filter.mpr ⟨mem_range.mpr ((z.count _ _).mpr (by linarith)), hne, hj.trans hd₁⟩
  · have hs' : Finset.Ico (z.n (left*X)) (z.n (right*X)) ⊆ range (z.n (2*X)) := by
      intro i hi
      exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (z.count_mono (by linarith)))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs'
      (f := fun i => d.w i * ((neighbours z X δ i).card : ℝ))
      (fun i _ _ => mul_nonneg (h.nonneg i) (by positivity)))
    apply sum_le_sum
    intro i hi
    obtain ⟨hl',hu⟩ := mem_Ico.mp hi
    have hi' : left*X < z.γ i := lt_of_not_ge (fun hh => hl'.not_gt ((z.count i _).mpr hh))
    rw [h.plateau i ⟨hi'.le,(z.count i _).mp hu⟩, one_mul]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hj,hne,hb⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨range_mono (z.count_mono he) hj, hne, hb.trans hd₀⟩

private theorem scaled_le (hX : 100000 ≤ X) {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ right) :
    mainTerm (a*X) ≤ a * (X * log (right*X) / (2*π)) := by
  have hp : 0 < X := by linarith
  have ha₀ : 0 < a := by linarith
  rw [mainTerm, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right ha' hp.le)) (by positivity)) (by positivity)

private theorem main_split (hX : 100000 ≤ X) :
    0.2929 * mainTerm (left*X) + 0.29285 * mainTerm X ≤ 0.2929 * mainTerm (right*X) := by
  have hl := scaled_le hX (a := left) (by norm_num [left]) (by norm_num [left,right])
  have hr := scaled_le hX (a := 1) le_rfl (by norm_num [right])
  rw [one_mul,one_mul] at hr
  have hm : 0 ≤ mainTerm X := (mainTerm_pos (by linarith : 1 < X)).le
  rw [show mainTerm (right*X) = right * (X * log (right*X) / (2*π)) by
    rw [mainTerm, ← mul_div_assoc, ← mul_assoc]]
  unfold left right at *
  linarith only [hm, hl, hr]

private theorem iterate (z : Spectrum) (δ : ℝ) {B : ℝ} (hb : 100000 ≤ B)
    (step : ∀ X ≥ B, total z (right*X) δ ≤ total z (left*X) δ + 0.29285 * mainTerm X) :
    ∀ T > 1, total z T δ ≤ 0.2929 * mainTerm T + (z.n (right*B+1) : ℝ)^2 := by
  suffices hh : ∀ n : ℕ, ∀ T > 1, T ≤ (n : ℝ) →
      total z T δ ≤ 0.2929 * mainTerm T + (z.n (right*B+1) : ℝ)^2 by
    intro T ht
    obtain ⟨n,hn⟩ := exists_nat_ge T
    exact hh n T ht hn
  intro n
  induction n with
  | zero =>
    intro T ht hn
    rw [Nat.cast_zero] at hn
    linarith
  | succ n ih =>
    intro T ht hn
    by_cases h : T ≤ right*B
    · exact (total_crude z h δ).trans (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (mainTerm_pos ht).le))
    let X := T/right
    have e : right*X = T := mul_div_cancel₀ _ (by norm_num [right])
    have hX : B ≤ X := (le_div_iff₀ (by norm_num [right] : 0 < right)).mpr
      (by rw [mul_comm]; exact (not_le.mp h).le)
    have hX' := hb.trans hX
    have ht' : 1 < left*X := by unfold left; linarith
    have hn' : left*X ≤ (n : ℝ) := by
      rw [Nat.cast_succ] at hn
      unfold left
      unfold right at e
      linarith
    rw [← e]
    linarith only [step X hX, ih _ ht' hn', main_split hX']

private theorem choose_radius (hc : 0 < C) (hK : ContinuousAt K 0) (hk : K 0 = 1) :
    ∃ δ > 0, δ ≤ 1 ∧ δ*C ≤ 1/1000000000 ∧ NearOne K δ := by
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp hK 0.000001 (by norm_num)
  let δ := min (min 1 (1/1000000000/C)) (η/2)
  have he : δ ≤ 1 ∧ δ ≤ 1/1000000000/C :=
    le_min_iff.mp (min_le_left _ _)
  refine ⟨δ,by unfold δ; positivity,he.1,(le_div_iff₀ hc).mp he.2,?_⟩
  intro t ht
  have hu : δ ≤ η/2 := min_le_right _ _
  have hx := hh (x := t) (by rw [Real.dist_eq,sub_zero]; linarith)
  rw [Real.dist_eq,hk] at hx
  linarith [(abs_lt.mp hx).1]

/-- A fixed positive radius accommodates all sufficiently large cutoffs.
The diagonal of equal indices is excluded, even when ordinates repeat. -/
theorem close_pairs (h : WindowInput z) :
    ∃ δ > 0, ∀ᶠ T in atTop, z.closePairs T δ ≤ 0.29295 * mainTerm T := by
  obtain ⟨K,C,hc,hK,hk,hn,hw⟩ := h
  obtain ⟨δ,hd,hd',hC,hδ⟩ := choose_radius hc hK hk
  have hs : Tendsto scale atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < (2:ℝ)*π))
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (100000:ℝ)).and (hs.eventually (eventually_ge_atTop 1))).and hw)
  have hb := (hB B le_rfl).1.1
  have step (X : ℝ) (hX : B ≤ X) :
      total z (right*X) δ ≤ total z (left*X) δ + 0.29285 * mainTerm X := by
    obtain ⟨⟨hx,hL⟩,d,h⟩ := hB X hX
    exact (h.split hx hL hd hd').trans (add_le_add_right
      (h.local_bound hx hL hn hδ hd hd' hC (mainTerm_pos (by linarith : 1 < X)).le) _)
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    mainTerm_top.eventually (eventually_ge_atTop (20000 * (z.n (right*B+1) : ℝ)^2))]
    with T ht hm
  exact (close_le_total z ht δ).trans ((iterate z δ hb step T ht).trans (by linarith only [hm]))

end TruthMines.Results.MontgomeryPairs
