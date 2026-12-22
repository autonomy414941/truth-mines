module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Signed lifts of residue classes

Suppose `p ∣ m` and a unit coefficient is `-1 + K*m`. For each unit class
modulo `m` we choose one of its lifts modulo `p*m`. The high digit depends
only on the centered residue of `K*u` modulo `p`. The three inequalities
below exclude all possible two- and three-term cancellations on these lifts.
-/

public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

private def center (p n : ℤ) : ℤ :=
  if 2 * (n % p) ≤ p then n % p else n % p - p

/-- The angular digit of the signed section on a centered nonzero residue. -/
def highDigit (r : ℤ) : ℤ :=
  if 0 < r then -1 else if r = -2 then 1 else 2

private def liftDigit (p r : ℤ) : ℤ :=
  if p = 7 then
    match (r % 7).toNat with
    | 2 => 4 | 3 => 5 | 5 => 3 | 6 => 5 | _ => 0
  else if p = 11 then
    match (r % 11).toNat with
    | 2 => 4 | 4 | 5 => 3 | 6 | 7 | 8 | 9 => 8 | 10 => 9 | _ => 0
  else highDigit r

/-- Lift the least representative `u` modulo `m` to a signed representative modulo `p*m`. -/
def signedLift (p m K u : ℤ) : ℤ := u + m * liftDigit p (center p (K*u))

theorem signedLift_mod (p m K u : ℤ) : signedLift p m K u ≡ u [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-liftDigit p (center p (K*u)), by unfold signedLift; ring⟩

private theorem center_spec {p : ℤ} (hp : 0 < p) (n : ℤ) :
    -p < 2 * center p n ∧ 2 * center p n ≤ p ∧ p ∣ n - center p n := by
  have h₁ := Int.emod_nonneg n (ne_of_gt hp)
  have h₂ := Int.emod_lt_of_pos n hp
  have h₃ := Int.emod_add_mul_ediv n p
  unfold center
  split_ifs <;> refine ⟨by omega, by omega, ?_⟩
  · exact ⟨n / p, by omega⟩
  · exact ⟨n / p + 1, by rw [mul_add, mul_one]; omega⟩

private theorem multiple_eq_zero {p n : ℤ} (hp : 0 < p) (h₁ : -p < n) (h₂ : n < p)
    (h : p ∣ n) : n = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp.le
    omega
  · ring
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hp.le
    omega

private theorem one_carry {m n : ℤ} (hm : 0 < m) (lo : -m < n) (hi : n < 2*m)
    (h : m ∣ n) : n = 0 ∨ n = m := by
  obtain ⟨k, rfl⟩ := h
  by_cases h₁ : k < 0
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hm.le
    omega
  by_cases h₂ : 2 ≤ k
  · have := mul_le_mul_of_nonneg_left h₂ hm.le
    linarith
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> simp

private theorem short_sum {p r s t : ℤ} (hp : 0 < p)
    (hr : -p < 2*r ∧ 2*r ≤ p) (hs : -p < 2*s ∧ 2*s ≤ p)
    (ht : -p < 2*t ∧ 2*t ≤ p) (h : p ∣ s+t-r) :
    s+t-r = -p ∨ s+t-r = 0 ∨ s+t-r = p := by
  obtain ⟨k, hk⟩ := h
  by_cases h₁ : k ≤ -2
  · have := mul_le_mul_of_nonneg_left h₁ hp.le
    linarith [hr.1, hr.2, hs.1, hs.2, ht.1, ht.2]
  by_cases h₂ : 2 ≤ k
  · have := mul_le_mul_of_nonneg_left h₂ hp.le
    linarith [hr.1, hr.2, hs.1, hs.2, ht.1, ht.2]
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> simp_all

/-- The signed high digits exclude both possible carries of a three-term relation. -/
theorem digit_sum_ne {p r s t carry : ℤ} (hp : 13 ≤ p)
    (hr : -p < 2*r ∧ 2*r ≤ p) (hs : -p < 2*s ∧ 2*s ≤ p)
    (ht : -p < 2*t ∧ 2*t ≤ p) (rn : r ≠ 0) (sn : s ≠ 0) (tn : t ≠ 0)
    (h : p ∣ s+t-r) (hc : 0 ≤ carry ∧ carry ≤ 1) :
    ¬ p ∣ r + highDigit s + highDigit t - highDigit r + carry := by
  have hadd := short_sum (by omega) hr hs ht h
  intro hd
  have hb (u : ℤ) : -1 ≤ highDigit u ∧ highDigit u ≤ 2 := by
    unfold highDigit; split_ifs <;> omega
  have heq := multiple_eq_zero (by omega : 0 < p)
    (by have := hb r; have := hb s; have := hb t; omega)
    (by have := hb r; have := hb s; have := hb t; omega) hd
  unfold highDigit at heq
  split_ifs at heq <;> omega

private theorem digit_pair_ne {p s t : ℤ} (hp : 13 ≤ p)
    (hs : -p < 2*s ∧ 2*s ≤ p) (ht : -p < 2*t ∧ 2*t ≤ p)
    (h : p ∣ s+t) :
    ¬ p ∣ 1 + highDigit s + highDigit t := by
  have hadd := short_sum (by omega : 0 < p) (r := 0) (by omega) hs ht (by simpa using h)
  intro hd
  unfold highDigit at hd
  split_ifs at hd <;> (have := multiple_eq_zero (by omega : 0 < p) (by omega) (by omega) hd; omega)

private def digitTests (p w : ℕ) : Prop :=
  (∀ i j : Fin p,
    let s := (i.val : ℤ) - w
    let t := (j.val : ℤ) - w
    (p : ℤ) ∣ s+t → ¬ (p : ℤ) ∣ 1 + liftDigit p s + liftDigit p t) ∧
  (∀ i j k : Fin p, ∀ c : Fin 2,
    let r := (i.val : ℤ) - w
    let s := (j.val : ℤ) - w
    let t := (k.val : ℤ) - w
    r ≠ 0 → s ≠ 0 → t ≠ 0 → (p : ℤ) ∣ s+t-r →
      ¬ (p : ℤ) ∣ r + liftDigit p s + liftDigit p t - liftDigit p r + c.val)

private def checkDigitTests (p w : ℕ) : Bool :=
  let pZ : ℤ := p
  let rg := List.range p
  (rg.all fun i =>
    let s : ℤ := (i : ℤ) - w
    let t : ℤ := ((p - 1 - i : ℕ) : ℤ) - w
    (1 + liftDigit p s + liftDigit p t) % pZ != 0) &&
  (rg.all fun j => rg.all fun k =>
    let i := (j + k + p - w) % p
    let r : ℤ := (i : ℤ) - w
    let s : ℤ := (j : ℤ) - w
    let t : ℤ := (k : ℤ) - w
    r == 0 || s == 0 || t == 0 ||
      (let a := r + liftDigit p s + liftDigit p t - liftDigit p r
       a % pZ != 0 && (a + 1) % pZ != 0))

private theorem digitTests_of_check {p w : ℕ} (hw : p = 2*w+1) (h : checkDigitTests p w = true) :
    digitTests p w := by
  simp only [checkDigitTests, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro i j
    dsimp only
    intro hd
    have hj : j.val = p - 1 - i.val := by
      obtain ⟨q, hq⟩ := hd
      have hq0 : q = 0 := by
        have := i.isLt; have := j.isLt; nlinarith
      subst hq0; omega
    have hi := h1 i.val i.isLt
    intro hdiv
    rw [hj] at hdiv
    exact hi (Int.emod_eq_zero_of_dvd hdiv)
  · intro i j k c
    dsimp only
    intro hr hs ht hd
    have hi : i.val = (j.val + k.val + p - w) % p := by
      have hm : ((j.val + k.val + p - w : ℕ) : ℤ) % (p : ℤ) = (i.val : ℤ) % (p : ℤ) := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        obtain ⟨q, hq⟩ := hd
        refine ⟨q + 1, ?_⟩
        rw [Nat.cast_sub (by omega : w ≤ j.val + k.val + p)]
        push_cast
        linarith
      have hi' : (i.val : ℤ) % (p : ℤ) = i.val := Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)
      rw [hi'] at hm
      exact_mod_cast hm.symm
    have hjk : ((↑((j.val + k.val + p - w) % p) - ↑w + liftDigit (↑p) (↑j.val - ↑w) +
        liftDigit (↑p) (↑k.val - ↑w) - liftDigit (↑p) (↑((j.val + k.val + p - w) % p) - ↑w)) % ↑p ≠ 0 ∧
        (↑((j.val + k.val + p - w) % p) - ↑w + liftDigit (↑p) (↑j.val - ↑w) +
        liftDigit (↑p) (↑k.val - ↑w) - liftDigit (↑p) (↑((j.val + k.val + p - w) % p) - ↑w) + 1) % ↑p ≠ 0) := by
      rcases h2 j.val j.isLt k.val k.isLt with ((h0 | h0) | h0) | hok
      · rw [← hi] at h0; exact (hr h0).elim
      · exact (hs h0).elim
      · exact (ht h0).elim
      · exact hok
    intro hdiv
    rw [hi] at hdiv
    have hmod := Int.emod_eq_zero_of_dvd hdiv
    rcases c with ⟨cval, hc⟩
    match cval with
    | 0 => exact hjk.1 (by simpa only [Nat.cast_zero, add_zero] using hmod)
    | 1 => exact hjk.2 (by simpa only [Nat.cast_one] using hmod)
    | _ + 2 => omega

private theorem test_7 : digitTests 7 3 := digitTests_of_check rfl (by decide)

private theorem test_11 : digitTests 11 5 := digitTests_of_check rfl (by decide)

private theorem signed_index {n w : ℕ} {r : ℤ} (hw : n = 2*w+1)
    (hr : -(n : ℤ) < 2*r ∧ 2*r ≤ (n : ℤ)) :
    ∃ i : Fin n, (i.val : ℤ) - w = r := by
  refine ⟨⟨(r+w).toNat, by omega⟩, ?_⟩
  change (((r+w).toNat : ℕ) : ℤ) - w = r
  omega

private theorem tested_pair {p w : ℕ} (hw : p = 2*w+1) (h : digitTests p w)
    {s t : ℤ} (hs : -(p : ℤ) < 2*s ∧ 2*s ≤ (p : ℤ))
    (ht : -(p : ℤ) < 2*t ∧ 2*t ≤ (p : ℤ)) (hd : (p : ℤ) ∣ s+t) :
    ¬ (p : ℤ) ∣ 1 + liftDigit p s + liftDigit p t := by
  obtain ⟨i, rfl⟩ := signed_index hw hs
  obtain ⟨j, rfl⟩ := signed_index hw ht
  exact h.1 i j hd

private theorem tested_sum {p w : ℕ} (hw : p = 2*w+1) (h : digitTests p w)
    {r s t c : ℤ} (hr : -(p : ℤ) < 2*r ∧ 2*r ≤ (p : ℤ))
    (hs : -(p : ℤ) < 2*s ∧ 2*s ≤ (p : ℤ)) (ht : -(p : ℤ) < 2*t ∧ 2*t ≤ (p : ℤ))
    (rn : r ≠ 0) (sn : s ≠ 0) (tn : t ≠ 0) (hd : (p : ℤ) ∣ s+t-r)
    (hc : 0 ≤ c ∧ c ≤ 1) : ¬ (p : ℤ) ∣ r + liftDigit p s + liftDigit p t - liftDigit p r + c := by
  obtain ⟨i, rfl⟩ := signed_index hw hr
  obtain ⟨j, rfl⟩ := signed_index hw hs
  obtain ⟨k, rfl⟩ := signed_index hw ht
  let d : Fin 2 := ⟨c.toNat, by omega⟩
  have he : (d.val : ℤ) = c := Int.toNat_of_nonneg hc.1
  rw [← he]
  exact h.2 i j k d rn sn tn hd

private theorem liftDigit_pair_ne {p s t : ℤ} (hp : p = 7 ∨ p = 11 ∨ 13 ≤ p)
    (hs : -p < 2*s ∧ 2*s ≤ p) (ht : -p < 2*t ∧ 2*t ≤ p) (h : p ∣ s+t) :
    ¬ p ∣ 1 + liftDigit p s + liftDigit p t := by
  rcases hp with rfl | rfl | hp
  · exact tested_pair (p := 7) (w := 3) rfl test_7 hs ht h
  · exact tested_pair (p := 11) (w := 5) rfl test_11 hs ht h
  · simpa [liftDigit, show p ≠ 7 by omega, show p ≠ 11 by omega] using digit_pair_ne hp hs ht h

private theorem liftDigit_sum_ne {p r s t c : ℤ} (hp : p = 7 ∨ p = 11 ∨ 13 ≤ p)
    (hr : -p < 2*r ∧ 2*r ≤ p) (hs : -p < 2*s ∧ 2*s ≤ p) (ht : -p < 2*t ∧ 2*t ≤ p)
    (rn : r ≠ 0) (sn : s ≠ 0) (tn : t ≠ 0) (h : p ∣ s+t-r) (hc : 0 ≤ c ∧ c ≤ 1) :
    ¬ p ∣ r + liftDigit p s + liftDigit p t - liftDigit p r + c := by
  rcases hp with rfl | rfl | hp
  · exact tested_sum (p := 7) (w := 3) rfl test_7 hr hs ht rn sn tn h hc
  · exact tested_sum (p := 11) (w := 5) rfl test_11 hr hs ht rn sn tn h hc
  · simpa [liftDigit, show p ≠ 7 by omega, show p ≠ 11 by omega] using
      digit_sum_ne hp hr hs ht rn sn tn h hc

private theorem low_and_high {p m low high : ℤ} (hm : 0 < m)
    (h : p*m ∣ low + m*high) :
    m ∣ low ∧ ∀ c : ℤ, low = m*c → p ∣ c + high := by
  obtain ⟨q, hq⟩ := h
  refine ⟨⟨p*q - high, by linear_combination hq⟩, ?_⟩
  intro c hc
  refine ⟨q, mul_left_cancel₀ hm.ne' ?_⟩
  linear_combination hq - hc

/-- The signed representatives avoid all three minimal-term relations for
the coefficient triple `(1, -1 + K*m, 1)` modulo `p*m`. -/
theorem signedLift_avoids_of_good_modulus {p m K x y z : ℤ} (hp : p = 7 ∨ p = 11 ∨ 13 ≤ p) (hm : 0 < m) (hpm : p ∣ m)
    (hx : 0 < x ∧ x < m ∧ ¬ p ∣ K*x) (hy : 0 < y ∧ y < m ∧ ¬ p ∣ K*y)
    (hz : 0 < z ∧ z < m ∧ ¬ p ∣ K*z) :
    (¬ p*m ∣ signedLift p m K x + signedLift p m K z) ∧
    (¬ p*m ∣ (-1+K*m)*signedLift p m K y + signedLift p m K z) ∧
    (¬ p*m ∣ signedLift p m K x + (-1+K*m)*signedLift p m K y + signedLift p m K z) := by
  have hp₀ : 0 < p := by rcases hp with rfl | rfl | hp <;> omega
  let s := center p (K*x)
  let r := center p (K*y)
  let t := center p (K*z)
  obtain ⟨hs₁, hs₂, hs⟩ := center_spec hp₀ (K*x)
  obtain ⟨hr₁, hr₂, hr⟩ := center_spec hp₀ (K*y)
  obtain ⟨ht₁, ht₂, ht⟩ := center_spec hp₀ (K*z)
  change -p < 2*s at hs₁
  change 2*s ≤ p at hs₂
  change p ∣ K*x-s at hs
  change -p < 2*r at hr₁
  change 2*r ≤ p at hr₂
  change p ∣ K*y-r at hr
  change -p < 2*t at ht₁
  change 2*t ≤ p at ht₂
  change p ∣ K*z-t at ht
  have sn : s ≠ 0 := fun he => hx.2.2 (by simpa [he] using hs)
  have rn : r ≠ 0 := fun he => hy.2.2 (by simpa [he] using hr)
  have tn : t ≠ 0 := fun he => hz.2.2 (by simpa [he] using ht)
  obtain ⟨ps, hps⟩ := hs
  obtain ⟨pr, hpr⟩ := hr
  obtain ⟨pt, hpt⟩ := ht
  obtain ⟨M, hM⟩ := hpm
  change (¬ p*m ∣ (x + m*liftDigit p s) + (z + m*liftDigit p t)) ∧
    (¬ p*m ∣ (-1+K*m)*(y + m*liftDigit p r) + (z + m*liftDigit p t)) ∧
    (¬ p*m ∣ (x + m*liftDigit p s) + (-1+K*m)*(y + m*liftDigit p r) + (z + m*liftDigit p t))
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hl := low_and_high hm (low := x+z) (high := liftDigit p s + liftDigit p t)
      (by convert h using 1; ring)
    have hc : x+z = m := (one_carry hm (by omega) (by omega) hl.1).resolve_left (by omega)
    have hd : p ∣ s+t := ⟨K*M-ps-pt, by linear_combination K*hc + K*hM - hps - hpt⟩
    exact liftDigit_pair_ne hp ⟨hs₁, hs₂⟩ ⟨ht₁, ht₂⟩ hd (by simpa [add_assoc] using hl.2 1 (by simpa using hc))
  · intro h
    have hl := low_and_high hm (low := z-y)
      (high := liftDigit p t - liftDigit p r + K*y + K*m*liftDigit p r)
      (by convert h using 1; ring)
    have hc : z-y = 0 := multiple_eq_zero hm (by omega) (by omega) hl.1
    have hzy : z = y := by omega
    have htr : t = r := by simp [t, r, hzy]
    obtain ⟨q, hq⟩ := hl.2 0 (by simpa using hc)
    rw [htr] at hq
    exact hy.2.2 ⟨q-K*M*liftDigit p r, by linear_combination hq - (K*liftDigit p r)*hM⟩
  · intro h
    have hl := low_and_high hm (low := x+z-y)
      (high := liftDigit p s + liftDigit p t - liftDigit p r + K*y + K*m*liftDigit p r)
      (by convert h using 1; ring)
    obtain ⟨c, hc, hlow⟩ : ∃ c : ℤ, (0 ≤ c ∧ c ≤ 1) ∧ x+z-y = m*c := by
      rcases one_carry hm (by omega) (by omega) hl.1 with h₀ | h₁
      · exact ⟨0, by omega, by simpa using h₀⟩
      · exact ⟨1, by omega, by simpa using h₁⟩
    have hadd : p ∣ s+t-r := ⟨K*M*c-ps-pt+pr, by
      linear_combination K*hlow + (K*c)*hM - hps - hpt + hpr⟩
    apply liftDigit_sum_ne hp ⟨hr₁, hr₂⟩ ⟨hs₁, hs₂⟩ ⟨ht₁, ht₂⟩ rn sn tn hadd hc
    obtain ⟨q, hq⟩ := hl.2 c hlow
    exact ⟨q-pr-K*M*liftDigit p r, by linear_combination hq - hpr - (K*liftDigit p r)*hM⟩

/-- Every base of size at least thirteen admits the signed section. -/
theorem signedLift_avoids {p m K x y z : ℤ} (hp : 13 ≤ p) (hm : 0 < m) (hpm : p ∣ m)
    (hx : 0 < x ∧ x < m ∧ ¬ p ∣ K*x) (hy : 0 < y ∧ y < m ∧ ¬ p ∣ K*y)
    (hz : 0 < z ∧ z < m ∧ ¬ p ∣ K*z) :
    (¬ p*m ∣ signedLift p m K x + signedLift p m K z) ∧
    (¬ p*m ∣ (-1+K*m)*signedLift p m K y + signedLift p m K z) ∧
    (¬ p*m ∣ signedLift p m K x + (-1+K*m)*signedLift p m K y + signedLift p m K z) :=
  signedLift_avoids_of_good_modulus (.inr (.inr hp)) hm hpm hx hy hz

end TruthMines.RadoBoundedness.SingletonTransversals
