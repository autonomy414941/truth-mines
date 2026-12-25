module

public import TruthMines.Results.AbcDensity.Disjoint
public import TruthMines.Results.AbcDensity.PrimeSum

/-!
# Keeping enough primes after deletions

Use primes in (x^b,x^B] for x equal to the logarithm of the height.
Choosing b above 1/2 makes both the cost of the selected primes and
their share of the prime sum negligible.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting
open scoped Topology

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {x y z b B A d Z : ℝ} {n : ℕ}

lemma prime_bounds {p : ℕ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : p ∈ primes y z) :
    p.Prime ∧ y < p ∧ (p:ℝ) ≤ z := by
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
  exact ⟨hp,(Nat.floor_lt hy).mp h₁,(Nat.cast_le.mpr h₂).trans (Nat.floor_le hz)⟩

lemma prime_size (hz : 0 ≤ z) (y : ℝ) : (#(primes y z):ℝ) ≤ z := by
  apply le_trans _ (Nat.floor_le hz)
  rw [Nat.cast_le]
  exact (card_filter_le _ _).trans ((Nat.card_Ioc ..).le.trans (Nat.sub_le ..))

lemma reserve_of_surplus (hy : 1 < y) (hz : 0 ≤ z)
    (hs : A + n * (1/(y*log y)) ≤ supply (primes y z)) : Reserve (primes y z) n A := by
  intro Q hQ hn
  let R := primes y z \ Q
  have hc : #R ≤ n := by
    unfold R
    rw [card_sdiff_of_subset hQ]
    omega
  have hp := zero_lt_one.trans hy
  have hl := log_pos hy
  have hr : supply R ≤ #R * (1/(y*log y)) := by
    rw [supply,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p h
    have hh := (prime_bounds hp.le hz (Finset.mem_sdiff.mp h).1).2.1
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hh.le (log_le_log hp hh.le) hl.le (by positivity))
  have hr' := hr.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc : (#R:ℝ) ≤ n) (by positivity))
  have he : supply R + supply Q = supply (primes y z) := sum_sdiff hQ
  linarith

lemma sieve_bound (hx : 1 ≤ x) (hb : b ≤ 1) (hy : 2 ≤ x^b) (hz : 1 ≤ z)
    (hn : (n:ℝ) ≤ 6 * √x) :
    sieveBudget ⌈x^b⌉₊ n (z*x) z ≤ 3/100 + 18 * (√x / x^b) := by
  have hx' := zero_lt_one.trans_le hx
  have hz' := zero_lt_one.trans_le hz
  have hy' := (by norm_num : (0:ℝ) < 2).trans_le hy
  have hs : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have hc := Nat.le_ceil (x^b)
  have he : x^b ≤ x := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx hb
  have h₀ : 1/(z*x) ≤ 1/x^b :=
    one_div_le_one_div_of_le hy' (he.trans (le_mul_of_one_le_left hx'.le hz))
  have h₁ : 1/(⌈x^b⌉₊:ℝ) ≤ 1/x^b := one_div_le_one_div_of_le hy' hc
  have h₂ : 1/((⌈x^b⌉₊:ℝ)-1) ≤ 2/x^b := by
    rw [div_le_div_iff₀ (by linarith) hy']
    linarith
  have h₃ : z * (1/(z*x)) ≤ 1/x^b := by
    rw [show z * (1/(z*x)) = 1/x by field_simp]
    exact one_div_le_one_div_of_le hy' he
  have h₄ := mul_le_mul hn (add_le_add h₁ h₀) (by positivity) (by positivity)
  have h₅ := div_le_div_of_nonneg_right hs hy'.le
  unfold sieveBudget
  rw [show 6 * √x * (1/x^b + 1/x^b) = 12 * (√x/x^b) by ring] at h₄
  rw [show 2/x^b = 2 * (1/x^b) by ring] at h₂
  linarith only [h₀,h₂,h₃,h₄,h₅]

lemma small_ratio (hb : 1/2 < b) :
    Tendsto (fun x : ℝ => √x / x^b) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [neg_sub,rpow_sub hx,Real.sqrt_eq_rpow]

lemma ample_supply (hb : 1/2 < b) (hB : b < B) (hd : 0 < d) (hd' : d < 1)
    (hA : A < d/b - d/B) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ 6*√x →
      Reserve (primes (x^b) (x^B)) n (A/log x) := by
  have hb' : 0 < b := by linarith
  have hB' := hb'.trans hB
  have hi : Tendsto (fun x : ℝ => 6/b * (√x / x^b) + (2/b^2) / log x) atTop (𝓝 0) := by
    simpa using ((small_ratio hb).const_mul (6/b)).add
      (tendsto_const_nhds.div_atTop (tendsto_log_atTop) (a := 2/b^2))
  filter_upwards [(tendsto_rpow_atTop hb').eventually (supply_lower hd hd'),
    hi.eventually (eventually_lt_nhds (sub_pos.mpr hA)),eventually_gt_atTop (1:ℝ)]
    with x hx hu hp
  intro n hn
  have hp' := zero_lt_one.trans hp
  have hl := log_pos hp
  have hs := hx (x^B) (rpow_le_rpow_of_exponent_le hp.le hB.le)
  apply reserve_of_surplus (one_lt_rpow hp hb') (by positivity)
  refine le_trans ?_ hs
  rw [log_rpow hp',log_rpow hp']
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hn (by positivity)) _).trans ?_
  rw [show 6*√x * (1/(x^b*(b*log x))) = (6/b * (√x / x^b)) / log x by field_simp,
    show d/(b*log x) = d/b / log x by ring, show d/(B*log x) = d/B / log x by ring,
    show 2/(b*log x)^2 = (2/b^2 / log x) / log x by field_simp,
    ← add_div,← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hl.le

end TruthMines.Results.AbcDensity
