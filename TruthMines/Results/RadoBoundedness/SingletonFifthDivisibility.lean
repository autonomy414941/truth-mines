module

public import TruthMines.Results.RadoBoundedness.SingletonCubeBound

/-!
# Divisibility at singleton and shared primes

At a singleton prime the opposite pair sum is required to have at least
three quarters of the coefficient valuation. Distinct primes dividing two
coefficients contribute separate strict factors.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- A prime dividing a single coefficient to order `d` divides the sum of
the other coefficients to order at least `3d/4`. -/
def SingletonThreeQuarters (a b c : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (vp p b = 0 → vp p c = 0 → 3*vp p a ≤ 4*vp p (b+c)) ∧
    (vp p a = 0 → vp p c = 0 → 3*vp p b ≤ 4*vp p (a+c)) ∧
    (vp p a = 0 → vp p b = 0 → 3*vp p c ≤ 4*vp p (a+b))

private theorem slope_five {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a = 0) (hb : vp p b = 0) (hc : vp p c ≤ 5) :
    3*vp p c ≤ 4*vp p (a+b) := by
  by_contra! hfail
  have he : 5*vp p c < 8*vp p (a+b) := by
    by_contra! hh
    exact hno (avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
      ha hb (by omega) hh)
  have hsmall : vp p c = 0 ∨ vp p c = 1 ∨ vp p c = 2 ∨ vp p c = 3 ∨ vp p c = 4 ∨ vp p c = 5 := by omega
  rcases hsmall with h | h | h | h | h | h <;> try omega
  exact hno (avoidsThree_of_singleton_cube hp hn ha hb h (by omega))

/-- The prime-cube colouring supplies the three-quarter bound at every
singleton prime of exponent at most five. -/
theorem singleton_three_quarters_of_fifth {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (hs : ∀ p : ℕ, p.Prime →
      (vp p b = 0 → vp p c = 0 → vp p a ≤ 5) ∧
      (vp p a = 0 → vp p c = 0 → vp p b ≤ 5) ∧
      (vp p a = 0 → vp p b = 0 → vp p c ≤ 5)) : SingletonThreeQuarters a b c := by
  intro p hp
  obtain ⟨sa,sb,sc⟩ := hs p hp
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => slope_five hp hn hno x y (sc x y)⟩
  · exact slope_five hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) x y (sa x y)
  · exact slope_five hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h))
      x y (sb x y)

namespace SingletonPrimeFactors

/-- The number of coefficients divisible by a prime. -/
def support (p : ℕ) (a b c : ℤ) : ℕ :=
  (if vp p a = 0 then 0 else 1) + (if vp p b = 0 then 0 else 1) +
  (if vp p c = 0 then 0 else 1)

private def budget (p d s : ℕ) (a b c : ℤ) : Prop :=
  let Z := vp p a + vp p b + vp p c
  let D := vp p (a+b) + vp p (a+c) + vp p (b+c)
  let T := vp p (a+b+c)
  (3*d + 12*Z ≤ 9*D + 7*T) ∧ (d + 2*s + 4*Z ≤ 3*(D+T))

private theorem budget_of_unit {p d s : ℕ} {a b c : ℤ}
    (hp : p.Prime) (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (hs : SingletonThreeQuarters a b c) (ha : vp p a = 0)
    (hd : d ≤ if support p a b c = 2 then 1 else 0)
    (he : s ≤ if support p a b c = 1 then 1 else 0) : budget p d s a b c := by
  obtain ⟨_,sb,sc⟩ := hs p hp
  unfold budget
  dsimp only
  by_cases hb : vp p b = 0 <;> by_cases hc : vp p c = 0
  · simp [support, ha, hb, hc] at hd he
    omega
  · simp [support, ha, hb, hc] at hd he
    have H := sc ha hb
    have H' := min_le_vp_add hp hn.h₁₂ hn.h₃ hn.h₁₂₃
    omega
  · simp [support, ha, hb, hc] at hd he
    have H := sb ha hc
    have H' := min_le_vp_add hp hn.h₁₃ hn.h₂ (by simpa only [add_right_comm a c b] using hn.h₁₂₃)
    rw [add_right_comm a c b] at H'
    omega
  · simp [support, ha, hb, hc] at hd he
    have H := shared_valuation_bounds_of_not_avoids_11 hp
      (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) hb hc ha
    omega

theorem slope_swap_left {a b c : ℤ} (h : SingletonThreeQuarters a b c) :
    SingletonThreeQuarters b a c := by
  intro p hp
  obtain ⟨x,y,z⟩ := h p hp
  exact ⟨y,x,fun u v => by simpa [add_comm b a] using z v u⟩

theorem slope_swap_right {a b c : ℤ} (h : SingletonThreeQuarters a b c) :
    SingletonThreeQuarters a c b := by
  intro p hp
  obtain ⟨x,y,z⟩ := h p hp
  exact ⟨fun u v => by simpa [add_comm c b] using x v u,z,y⟩

private theorem local_budget {p d s : ℕ} {a b c : ℤ} (hp : p.Prime)
    (hn : NonRadoThree a b c) (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hs : SingletonThreeQuarters a b c)
    (hd : d ≤ if support p a b c = 2 then 1 else 0)
    (he : s ≤ if support p a b c = 1 then 1 else 0) : budget p d s a b c := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hgab := Nat.gcd_pos_of_pos_left b.natAbs ha
  have hmin := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd, Finsupp.inf_apply] at hmin
  have hlow : vp p a = 0 ∨ vp p b = 0 ∨ vp p c = 0 := by unfold vp; omega
  rcases hlow with h | h | h
  · exact budget_of_unit hp hn hno hs h hd he
  · have H := budget_of_unit hp (nonRadoThree_swap₁₂ hn) (fun hh => hno (avoidsThree_swap₁₂ hh))
      (slope_swap_left hs) h (d := d) (s := s)
      (by simpa only [support, add_comm, add_left_comm, add_assoc] using hd)
      (by simpa only [support, add_comm, add_left_comm, add_assoc] using he)
    simpa only [budget, add_comm, add_left_comm, add_assoc] using H
  · have H := budget_of_unit hp (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn))
      (fun hh => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ hh)))
      (slope_swap_left (slope_swap_right hs)) h (d := d) (s := s)
      (by simpa only [support, add_comm, add_left_comm, add_assoc] using hd)
      (by simpa only [support, add_comm, add_left_comm, add_assoc] using he)
    simpa only [budget, add_comm, add_left_comm, add_assoc] using H

/-- Multipliers supported on shared and singleton primes give two simultaneous divisibilities. -/
theorem factor_divisibilities {a b c : ℤ} {d s : ℕ}
    (hn : NonRadoThree a b c) (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hs : SingletonThreeQuarters a b c)
    (hd0 : 0 < d) (hs0 : 0 < s)
    (hd : ∀ p, p.Prime → d.factorization p ≤ if support p a b c = 2 then 1 else 0)
    (he : ∀ p, p.Prime → s.factorization p ≤ if support p a b c = 1 then 1 else 0) :
    let Z := a.natAbs*b.natAbs*c.natAbs
    let D := (a+b).natAbs*(a+c).natAbs*(b+c).natAbs
    let T := (a+b+c).natAbs
    d^3*Z^12 ∣ D^9*T^7 ∧ d*s^2*Z^4 ∣ (D*T)^3 := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have hbc := Int.natAbs_pos.mpr hn.h₂₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  dsimp only
  constructor <;> apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp <;> intro p
  all_goals by_cases hp : p.Prime
  all_goals try (have hnp : ¬ p.Prime := hp; simp [Nat.factorization_eq_zero_of_not_prime _ hnp])
  all_goals have H := local_budget hp hn hg hno hs (hd p hp) (he p hp)
  · simpa (disch := positivity) [budget, vp, Nat.factorization_mul, Nat.factorization_pow,
      Nat.mul_add, Nat.add_assoc] using H.1
  · simpa (disch := positivity) [budget, vp, Nat.factorization_mul, Nat.factorization_pow,
      Nat.mul_add, Nat.add_assoc] using H.2

private theorem prime_factor_apply {p : ℕ} (hp : p.Prime) (i : ℕ) :
    p.factorization i = if i = p then 1 else 0 := by
  by_cases h : i = p
  · subst i; simp [hp.factorization]
  · simp [hp.factorization, Finsupp.single_eq_of_ne h, h]

private theorem prime_indicator_bound {a b c : ℤ} {p k : ℕ} (hp : p.Prime)
    (hx : support p a b c = k) (i : ℕ) :
    p.factorization i ≤ if support i a b c = k then 1 else 0 := by
  rw [prime_factor_apply hp]
  split <;> rename_i h
  · subst i; simp [hx]
  · exact Nat.zero_le _

private theorem two_prime_indicator_bound {a b c : ℤ} {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hx : support p a b c = k) (hy : support q a b c = k) (i : ℕ) :
    (p*q).factorization i ≤ if support i a b c = k then 1 else 0 := by
  simp only [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, prime_factor_apply hp,
    prime_factor_apply hq]
  by_cases h : i = p <;> by_cases h' : i = q <;> simp_all

/-- The least product of three distinct primes is thirty. -/
theorem three_prime_product {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : 30 ≤ p*q*r := by
  by_contra! h
  have h7 (x y z : ℕ) (hy : 2 ≤ y) (hz : 2 ≤ z) (hh : x*y*z < 30) : x < 8 := by
    have := Nat.mul_le_mul_left x (Nat.mul_le_mul hy hz)
    rw [Nat.mul_assoc] at hh
    omega
  have h1 := h7 p q r hq.two_le hr.two_le h
  have h2 := h7 q p r hp.two_le hr.two_le (by simpa only [mul_comm q p] using h)
  have h3 := h7 r p q hp.two_le hq.two_le (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
  have small : ∀ i j k : Fin 8, i.val.Prime → j.val.Prime → k.val.Prime →
      i.val ≠ j.val → i.val ≠ k.val → j.val ≠ k.val → 30 ≤ i.val*j.val*k.val := by decide +kernel
  exact (not_le.mpr h) (small ⟨p,h1⟩ ⟨q,h2⟩ ⟨r,h3⟩ hp hq hr hpq hpr hqr)

/-- Three distinct shared primes supply the constant `30³`. -/
theorem three_shared_bound {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hs : SingletonThreeQuarters a b c)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx : support p a b c = 2) (hy : support q a b c = 2) (hz : support r a b c = 2) :
    27000*(a.natAbs*b.natAbs*c.natAbs)^12 ≤
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs)^9 * (a+b+c).natAbs^7 := by
  have H := factor_divisibilities (d := p*q*r) (s := 1) hn hg hno hs
    (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) (by decide) (fun i _ => ?_) (by simp)
  · have hab := Int.natAbs_pos.mpr hn.h₁₂
    have hac := Int.natAbs_pos.mpr hn.h₁₃
    have hbc := Int.natAbs_pos.mpr hn.h₂₃
    have ht := Int.natAbs_pos.mpr hn.h₁₂₃
    apply le_trans _ (Nat.le_of_dvd (by positivity) H.1)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (three_prime_product hp hq hr hpq hpr hqr) 3)
  · rw [Nat.factorization_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero, Finsupp.add_apply,
      prime_factor_apply hr]
    by_cases h : i = r
    · subst i
      simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, prime_factor_apply hp,
        prime_factor_apply hq, Ne.symm hpr, Ne.symm hqr, hz]
    · simpa [h] using two_prime_indicator_bound hp hq hpq hx hy i

/-- Two distinct shared primes and a singleton supply a factor of at least sixty. -/
theorem two_shared_singleton_bound {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hs : SingletonThreeQuarters a b c)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hx : support p a b c = 2) (hy : support q a b c = 2) (hz : support r a b c = 1) :
    60*(a.natAbs*b.natAbs*c.natAbs)^4 ≤
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  have H := factor_divisibilities (d := p*q) (s := r) hn hg hno hs
    (Nat.mul_pos hp.pos hq.pos) hr.pos (fun i _ => two_prime_indicator_bound hp hq hpq hx hy i)
    (fun i _ => prime_indicator_bound hr hz i)
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have hbc := Int.natAbs_pos.mpr hn.h₂₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  apply le_trans _ (Nat.le_of_dvd (by positivity) H.2)
  apply Nat.mul_le_mul_right
  rw [pow_two, ← Nat.mul_assoc]
  have hpr : p ≠ r := fun h => by subst r; omega
  have hqr : q ≠ r := fun h => by subst r; omega
  exact Nat.mul_le_mul (three_prime_product hp hq hr hpq hpr hqr) hr.two_le

end SingletonPrimeFactors
end TruthMines.RadoBoundedness
