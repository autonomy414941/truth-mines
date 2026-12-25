module

import Mathlib.Analysis.Complex.ExponentialBounds
public import TruthMines.Results.AbcDensity.Euler
public import TruthMines.Results.AbcDensity.Scales

/-!
# Sharp cost of the tilted radical weight

Below x^b with b < 1/2 use only the number of terms in the Euler
product. Above that cutoff use the prime sum, taking b as close as
necessary to 1/2. In this file x is the logarithm of the height.
-/

@[expose] public section

open Filter Real Finset

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {b c D r x σ : ℝ} {N : ℕ}

def tilt (c x : ℝ) := c * scale x / x

lemma tilt_pos (hc : 0 < c) (hx : 1 < x) : 0 < tilt c x :=
  div_pos (mul_pos hc (scale_pos hx)) (zero_lt_one.trans hx)

lemma tilt_le (c : ℝ) : ∀ᶠ x : ℝ in atTop, tilt c x ≤ 1 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (c^2),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hx he hl
  have hx' := zero_lt_one.trans hx
  rw [tilt,div_le_iff₀ hx',one_mul]
  apply le_of_sq_le_sq _ hx'.le
  rw [mul_pow,scale_square hx,sq x]
  exact mul_le_mul he (div_le_self hx'.le hl) (by positivity) hx'.le

private def charge (σ : ℝ) (p : ℕ) := log (1 + 1/(σ*((p:ℝ)*log p)))

private lemma prime_log {p : ℕ} (hp : p.Prime) : 1 ≤ (p:ℝ)*log p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := log_le_log (by norm_num) hp'
  nlinarith only [hp',h,Real.log_two_gt_d9]

private lemma charge_small (hc : 0 < c) (hx : 1 < x) (hu : 1 ≤ scale x)
    (ht : 1 + 1/c ≤ x) {p : ℕ} (hp : p.Prime) :
    charge (tilt c x) p ≤ 2*log x := by
  have hh := tilt_pos hc hx
  have hx' := zero_lt_one.trans hx
  have he : c/x ≤ tilt c x * ((p:ℝ)*log p) :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hc.le hu) hx'.le).trans
      (le_mul_of_one_le_right hh.le (prime_log hp))
  have hl := one_div_le_one_div_of_le (div_pos hc hx') he
  have hu' := mul_le_mul_of_nonneg_left ht hx'.le
  rw [one_div_div] at hl
  have hi : 1 + 1/(tilt c x * ((p:ℝ)*log p)) ≤ x^2 := by
    rw [mul_add,mul_one,mul_one_div] at hu'
    linarith
  have := mul_pos hh (zero_lt_one.trans_le (prime_log hp))
  refine (log_le_log (by positivity) hi).trans_eq ?_
  rw [log_pow]
  norm_num

private lemma small_primes (hc : 0 < c) (hb : b < 1/2) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      (∑ p ∈ n.primesLE with ((p:ℕ):ℝ) ≤ x^b, charge (tilt c x) p) ≤ r * scale x := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (1+1/c),
    tendsto_log_atTop.eventually_ge_atTop 1,little_log (η := 1) zero_lt_one,
    log_power_small 3 (by linarith : 0 < 1-2*b) (by positivity : 0 < r^2/4)]
      with x hx ht hl hu he
  intro n
  have hp := zero_lt_one.trans hx
  have hℓ := log_pos hx
  rw [one_mul] at hu
  let s := n.primesLE.filter fun p => ((p:ℕ):ℝ) ≤ x^b
  have hs : (#s:ℝ) ≤ x^b := by
    have hh : s ⊆ Icc 1 ⌊x^b⌋₊ := by
      intro p h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h₁).2.pos,Nat.le_floor h₂⟩
    refine le_trans (Nat.cast_le.mpr (card_le_card hh)) ?_
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le (by positivity : 0 ≤ x^b)
  refine (sum_le_sum (g := fun _ => 2 * log x) (fun p h =>
    charge_small hc hx (hl.trans hu) ht (Nat.mem_primesLE.mp (mem_filter.mp h).1).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  have := scale_pos hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow r,scale_square hx,← mul_div_assoc,le_div_iff₀ hℓ]
  rw [rpow_ofNat,rpow_sub hp,rpow_one,mul_comm (2:ℝ) b,rpow_mul hp.le,rpow_two] at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  linarith only [he]

private lemma charge_nonneg (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    0 ≤ charge σ p :=
  log_nonneg (le_add_of_nonneg_right (by have := prime_log hp; positivity))

private lemma large_primes (hc : 0 < c) (hb : 0 < b) (hD : 1 < D) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      (∑ p ∈ n.primesLE with ¬((p:ℕ):ℝ) ≤ x^b, charge (tilt c x) p) ≤ D/(b*c) * scale x := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hb).eventually (supply_upper hD)] with x hx hu
  intro n
  have ht := tilt_pos hc hx
  have hp := zero_lt_one.trans hx
  have hℓ := log_pos hx
  have hs := scale_pos hx
  let z := max (x^b) (n:ℝ)
  let s := n.primesLE.filter fun p => ¬((p:ℕ):ℝ) ≤ x^b
  have h : s ⊆ primes (x^b) z := by
    intro p hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr (not_le.mp h₂),
      Nat.le_floor ((Nat.cast_le.mpr h₃).trans (le_max_right ..))⟩,h₄⟩
  have hu' : x^b ≤ z := le_max_left ..
  calc
    _ ≤ ∑ p ∈ primes (x^b) z, charge (tilt c x) p :=
      sum_le_sum_of_subset_of_nonneg h (fun _ hp _ => charge_nonneg ht (mem_filter.mp hp).2)
    _ ≤ (1/tilt c x) * supply (primes (x^b) z) := by
      rw [supply,mul_sum]
      apply sum_le_sum
      intro p hh
      have hh' := zero_lt_one.trans_le (prime_log (mem_filter.mp hh).2)
      unfold charge
      rw [one_div_mul_one_div]
      linarith only [log_le_sub_one_of_pos
        (by positivity : 0 < 1 + 1/(tilt c x * ((p:ℝ)*log p)))]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (hu z hu') (by positivity)).trans_eq ?_
      rw [log_rpow hp,tilt]
      have he := (eq_div_iff hℓ.ne').mp (scale_square hx)
      field_simp
      linear_combination -he

theorem tilted_total (hc : 0 < c) (hr : 2/c < r) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, total (tilt c x) n ≤ exp (r * scale x) := by
  have hr' := (div_lt_iff₀ hc).mp hr
  have hr₀ := lt_trans (by positivity) hr
  obtain ⟨b,hb,hb'⟩ := exists_between (show 1/(r*c) < 1/2 by
    rw [div_lt_iff₀ (by positivity)]
    linarith)
  have hb₀ := lt_trans (by positivity) hb
  obtain ⟨D,hD,hD'⟩ := exists_between (show 1 < r*(b*c) by
    rw [div_lt_iff₀ (by positivity)] at hb
    linarith)
  have hs := sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < b*c)).mpr hD')
  filter_upwards [eventually_gt_atTop (1:ℝ),small_primes hc hb' hs,
    large_primes hc hb₀ hD] with x hx hl hu
  intro n
  have ht := tilt_pos hc hx
  refine (euler ht n).trans ?_
  calc
    _ = exp (∑ p ∈ n.primesLE, charge (tilt c x) p) := by
      rw [exp_sum]
      apply prod_congr rfl
      intro p hp
      have := prime_log (Nat.mem_primesLE.mp hp).2
      exact (exp_log (by positivity)).symm
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have h := add_le_add (hl n) (hu n)
      rw [sum_filter_add_sum_filter_not] at h
      linarith only [h]

end TruthMines.Results.AbcDensity
