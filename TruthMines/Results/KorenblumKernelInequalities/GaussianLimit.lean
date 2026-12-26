module

public import TruthMines.Results.KorenblumKernelInequalities.Variation

/-!
# Two families of translates with the same limiting shape

The adjacent-term identity interpolates between the sampled Hardy kernel
and the unit mass at zero. A pair of differences advances both parameters
by a factor of `c²`. After normalization at zero the limit has adjacent
ratio `c^(2j+1)` on each half-line.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.Results.KorenblumKernelInequalities

def walk (c a b : ℝ) (u : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => u
  | n + 1 => diff (-1) (a * (c^2)^n) (diff 1 (b * (c^2)^n) (walk c a b u n))

def centered (c a b : ℝ) (u : ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  (walk c a b u n 0)⁻¹ * walk c a b u n j

def adjacent (c a b : ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ j : ℤ, (1 + c * b * (c^2)^j) * u (j + 1) = (a + c * (c^2)^j) * u j

variable {c a b : ℝ} {u : ℤ → ℝ}

lemma summable_walk (hu : Summable u) (c a b : ℝ) (n : ℕ) : Summable (walk c a b u n) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact summable_diff (summable_diff ih _ _) _ _

lemma adjacent.forward (h : adjacent c a b u) (hc : 0 < c) :
    adjacent c a (b * c^2) (diff 1 b u) := by
  intro j
  have hn := h (j + 1)
  rw [zpow_add₀ (by positivity : c^2 ≠ 0), zpow_one] at hn
  unfold diff
  linear_combination h j - b * hn

lemma adjacent.backward (h : adjacent c a b u) (hc : 0 < c) :
    adjacent c (a * c^2) b (diff (-1) a u) := by
  intro j
  have hp := h (j + -1)
  rw [show j + -1 + 1 = j by omega,
    zpow_add₀ (by positivity : c^2 ≠ 0), zpow_neg, zpow_one] at hp
  unfold diff
  rw [show j + 1 + -1 = j by omega]
  have hp' : (c^2 + c * b * (c^2)^j) * u j =
      (a * c^2 + c * (c^2)^j) * u (j + -1) := by
    field_simp at hp
    linear_combination c * hp
  linear_combination h j - a * hp'

lemma adjacent.reflect (h : adjacent c a b u) (hc : 0 < c) :
    adjacent c b a (fun j => u (-j)) := by
  intro j
  have he := h (-(j + 1))
  rw [show -(j + 1) + 1 = -j by omega, zpow_neg, zpow_add₀ (by positivity : c^2 ≠ 0),
    zpow_one] at he
  have hq : 0 < (c^2)^j := zpow_pos (sq_pos_of_pos hc) j
  field_simp at he
  linear_combination -he

lemma adjacent.iterate (h : adjacent c a b u) (hc : 0 < c) (n : ℕ) :
    adjacent c (a * (c^2)^n) (b * (c^2)^n) (walk c a b u n) := by
  induction n with
  | zero => simpa [walk] using h
  | succ n ih =>
    rw [walk, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (ih.forward hc).backward hc

lemma scaled_lt_one (hc : 0 < c) (hc1 : c < 1) (ha : a < 1) (n : ℕ) :
    a * (c^2)^n < 1 := by
  have hq : c^2 ≤ 1 := by nlinarith
  exact (mul_lt_mul_of_pos_right ha (by positivity : 0 < (c^2)^n)).trans_le
    (by rw [one_mul]; exact pow_le_one₀ (sq_nonneg c) hq)

lemma scaled_lower (hc : 0 < c) (hc1 : c < 1) (ha : -c ≤ a) (n : ℕ) :
    -c ≤ a * (c^2)^n := by
  have hp := pow_le_one₀ (sq_nonneg c) (by nlinarith : c^2 ≤ 1) (n := n)
  nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (c^2)^n by positivity)]

private lemma forward_center (h : adjacent c a b u) (hc : 0 < c) (hc1 : c < 1)
    (ha : -c ≤ a) (ha1 : a < 1) (hb : -c ≤ b) (hb1 : b < 1) (hu : 0 < u 0) :
    0 < diff 1 b u 0 := by
  have he := h 0
  rw [zpow_zero] at he
  have hd : 0 < 1 + c * b := by nlinarith
  have hab : 0 < 1 - a * b := by
    nlinarith [mul_pos (by linarith : 0 < 1 + a) (by linarith : 0 < 1 - b),
      mul_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 + b)]
  apply pos_of_mul_pos_right _ hd.le
  unfold diff
  have hid : (1 + c * b) * (u 0 - b * u (0 + 1)) = (1 - a * b) * u 0 := by
    linear_combination -b * he
  rw [hid]
  exact mul_pos hab hu

lemma walk_center_pos (h : adjacent c a b u) (hc : 0 < c) (hc1 : c < 1)
    (ha : -c ≤ a) (ha1 : a < 1) (hb : -c ≤ b) (hb1 : b < 1) (hu : 0 < u 0) (n : ℕ) :
    0 < walk c a b u n 0 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    have hn := h.iterate hc n
    have hf := forward_center hn hc hc1 (scaled_lower hc hc1 ha n)
      (scaled_lt_one hc hc1 ha1 n) (scaled_lower hc hc1 hb n) (scaled_lt_one hc hc1 hb1 n) ih
    have hr := forward_center ((hn.forward hc).reflect hc) hc hc1
      (by rw [mul_assoc, ← pow_succ]; exact scaled_lower hc hc1 hb (n+1))
      (by rw [mul_assoc, ← pow_succ]; exact scaled_lt_one hc hc1 hb1 (n+1))
      (scaled_lower hc hc1 ha n) (scaled_lt_one hc hc1 ha1 n) (by simpa using hf)
    simpa only [walk, diff, neg_zero, zero_add] using hr



def gaussian (c : ℝ) (j : ℤ) : ℝ := c ^ (j.natAbs ^ 2)

private lemma half_limit {f : ℕ → ℤ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hz : ∀ n, f n 0 = 1)
    (he : ∀ n : ℕ, adjacent c (a * (c^2)^n) (b * (c^2)^n) (f n)) (k : ℕ) :
    Tendsto (fun n => f n k) atTop (𝓝 (c^(k^2))) := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg c)
      (show c^2 < 1 by nlinarith)
    have ht' : Tendsto (fun n : ℕ => 1 + c * (b * (c^2)^n) * (c^2)^k) atTop (𝓝 1) := by
      simpa using (((ht.const_mul b).const_mul c).mul_const ((c^2)^k)).const_add 1
    have ha : Tendsto (fun n : ℕ => a * (c^2)^n + c * (c^2)^k) atTop
        (𝓝 (c * (c^2)^k)) := by
      simpa using (ht.const_mul a).add_const (c * (c^2)^k)
    have hl := (ha.mul ih).div ht' (by norm_num)
    rw [div_one] at hl
    rw [show (k + 1)^2 = 1 + 2*k + k^2 by ring, pow_add, pow_add c 1, pow_one, pow_mul c 2 k]
    apply hl.congr'
    filter_upwards [ht'.eventually_const_lt zero_lt_one] with n hn
    have h := he n k
    rw [zpow_natCast] at h
    simp only [Pi.div_apply, Nat.cast_succ]
    exact (div_eq_iff hn.ne').mpr (by rw [mul_comm (f n _), h])

private lemma half_bound {f : ℕ → ℤ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hz : ∀ n, f n 0 = 1)
    (he : ∀ n : ℕ, adjacent c (a * (c^2)^n) (b * (c^2)^n) (f n)) :
    ∀ᶠ n in atTop, ∀ k : ℕ, |f n k| ≤ ((1+c)/2)^k := by
  let r := (1+c)/2
  have hr : 0 < r := by unfold r; positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg c)
    (show c^2 < 1 by nlinarith)
  have hf : Tendsto (fun n : ℕ => |a * (c^2)^n| + c + |c * (b * (c^2)^n)| * r)
      atTop (𝓝 c) := by
    simpa using (((ht.const_mul a).abs.add_const c).add
      (((ht.const_mul b).const_mul c).abs.mul_const r))
  filter_upwards [hf.eventually_lt_const (show c < r by unfold r; linarith)] with n hn
  intro k
  change |f n k| ≤ r^k
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have h := he n k
    rw [zpow_natCast] at h
    have hq := pow_le_one₀ (sq_nonneg c) (show c^2 ≤ 1 by nlinarith) (n := k)
    have hq0 : 0 ≤ (c^2)^k := by positivity
    have hden : 1 - |c * (b * (c^2)^n)| ≤ |1 + c * (b * (c^2)^n) * (c^2)^k| := by
      have hp := abs_le.mp (show |c * (b * (c^2)^n) * (c^2)^k| ≤ |c * (b * (c^2)^n)| by
        rw [abs_mul, abs_of_nonneg hq0]; exact mul_le_of_le_one_right (abs_nonneg _) hq)
      linarith [le_abs_self (1 + c * (b * (c^2)^n) * (c^2)^k)]
    have hnum : |a * (c^2)^n + c * (c^2)^k| ≤ |a * (c^2)^n| + c := by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (mul_nonneg hc.le hq0)]
      exact add_le_add_right (mul_le_of_le_one_right hc.le hq) _
    have hrn : |a * (c^2)^n| + c < |1 + c * (b * (c^2)^n) * (c^2)^k| * r := by
      linarith [mul_le_mul_of_nonneg_right hden hr.le]
    have hpos : 0 < |1 + c * (b * (c^2)^n) * (c^2)^k| :=
      pos_of_mul_pos_left (lt_trans (by positivity) hrn) hr.le
    rw [Nat.cast_succ, pow_succ']
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_mul, h, abs_mul, ← mul_assoc]
    exact mul_le_mul (hnum.trans hrn.le) ih (abs_nonneg _) (by positivity)

theorem centered_limit (h : adjacent c a b u) (hc : 0 < c) (hc1 : c < 1)
    (ha : -c ≤ a) (ha1 : a < 1) (hb : -c ≤ b) (hb1 : b < 1) (hu : 0 < u 0) :
    (∀ j, Tendsto (fun n => centered c a b u n j) atTop (𝓝 (gaussian c j))) ∧
    (∀ᶠ n in atTop, ∀ j : ℤ, ‖centered c a b u n j‖ ≤ ((1+c)/2)^j.natAbs) := by
  have hz (n) : centered c a b u n 0 = 1 :=
    inv_mul_cancel₀ (walk_center_pos h hc hc1 ha ha1 hb hb1 hu n).ne'
  have he (n : ℕ) : adjacent c (a * (c^2)^n) (b * (c^2)^n) (centered c a b u n) := by
    intro j
    unfold centered
    linear_combination (walk c a b u n 0)⁻¹ * h.iterate hc n j
  have hz' : ∀ n, centered c a b u n (-0) = 1 := by simpa
  have he' := fun n => (he n).reflect hc
  constructor
  · intro j
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · simpa only [gaussian, Int.natAbs_natCast] using half_limit hc hc1 hz he k
    · simpa only [gaussian, Int.natAbs_neg, Int.natAbs_natCast] using
        half_limit (f := fun n j => centered c a b u n (-j)) hc hc1 hz' he' k
  · filter_upwards [half_bound hc hc1 hz he,
      half_bound (f := fun n j => centered c a b u n (-j)) hc hc1 hz' he'] with n h₁ h₂ j
    rw [Real.norm_eq_abs]
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · simpa using h₁ k
    · simpa using h₂ k

lemma summable_bound (hc : 0 < c) (hc1 : c < 1) :
    Summable (fun j : ℤ => ((1+c)/2)^j.natAbs) := by
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ (1+c)/2) (by linarith)
  exact Summable.of_nat_of_neg (by simpa) (by simpa)

lemma mass_gaussian_pos (hc : 0 < c) (hc1 : c < 1) : 0 < mass (gaussian c) := by
  have hs : Summable (gaussian c) := by
    apply (summable_bound hc hc1).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold gaussian; positivity : 0 ≤ gaussian c j)]
    exact (pow_le_pow_of_le_one hc.le hc1.le
      (show j.natAbs ≤ j.natAbs ^ 2 from Nat.le_self_pow (by decide) _)).trans
      (pow_le_pow_left₀ hc.le (by linarith) _)
  exact hs.tsum_pos (fun j => by unfold gaussian; positivity) 0 (by simp [gaussian])

end TruthMines.Results.KorenblumKernelInequalities
