module

public import TruthMines.Results.RadoBoundedness.SingletonFifthBound
public import TruthMines.Results.RadoBoundedness.EvenAngularColoring
public import TruthMines.Results.RadoBoundedness.FiniteAngularLifts
public import TruthMines.Results.RadoBoundedness.SparseAngularDigits

/-!
# Compensation between distinct primes

Each singleton prime either has order at most eight or must attain five sevenths
of that order in the opposite signed sum. Only the prime three can then
lose a factor in the product with the additional four powers of the total sum.
The coefficient height controls this sum in the cusp.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace SingletonCompensation

open SingletonPrimeFactors

/-- Bounds on prime powers dividing exactly one of three coefficients. -/
def BoundedSingletons (k : ℕ) (a b c : ℤ) : Prop := ∀ p : ℕ, p.Prime →
  (vp p b = 0 → vp p c = 0 → vp p a ≤ k) ∧
  (vp p a = 0 → vp p c = 0 → vp p b ≤ k) ∧
  (vp p a = 0 → vp p b = 0 → vp p c ≤ k)

/-- A prime confined to one coefficient has small order or a sufficiently
divisible opposite sum. Shared prime powers are unrestricted. -/
def SingletonFiveSevenths (a b c : ℤ) : Prop := ∀ p : ℕ, p.Prime →
  (vp p b = 0 → vp p c = 0 → vp p a ≤ 8 ∨ 5*vp p a ≤ 7*vp p (b+c)) ∧
  (vp p a = 0 → vp p c = 0 → vp p b ≤ 8 ∨ 5*vp p b ≤ 7*vp p (a+c)) ∧
  (vp p a = 0 → vp p b = 0 → vp p c ≤ 8 ∨ 5*vp p c ≤ 7*vp p (a+b))

private theorem bound_left {a b c : ℤ} (h : SingletonFiveSevenths a b c) :
    SingletonFiveSevenths b a c := by
  intro p hp
  obtain ⟨x,y,z⟩ := h p hp
  exact ⟨y,x,fun j i => by simpa only [add_comm b a] using z i j⟩

private theorem bound_right {a b c : ℤ} (h : SingletonFiveSevenths a b c) :
    SingletonFiveSevenths a c b := by
  intro p hp
  obtain ⟨x,y,z⟩ := h p hp
  exact ⟨fun j i => by simpa only [add_comm c b] using x i j,z,y⟩

private theorem slope {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a = 0) (hb : vp p b = 0) (hc : vp p c ≤ 8 ∨ 5*vp p c ≤ 7*vp p (a+b)) :
    5*vp p c ≤ 7*vp p (a+b) ∨ (p=3 ∧ vp p c=6 ∧ vp p (a+b)=4) := by
  by_cases hwide : 5*vp p c ≤ 7*vp p (a+b)
  · exact Or.inl hwide
  have hc : vp p c ≤ 8 := hc.resolve_right hwide
  by_contra! H
  have h5 : 5*vp p c < 8*vp p (a+b) := by
    by_contra! h
    exact hno (avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
      ha hb (by omega) h)
  have hcases : (vp p c = 3 ∧ vp p (a+b) = 2) ∨
      (vp p c = 6 ∧ vp p (a+b) = 4) := by
    have hh : vp p c=0 ∨ vp p c=1 ∨ vp p c=2 ∨ vp p c=3 ∨
        vp p c=4 ∨ vp p c=5 ∨ vp p c=6 ∨ vp p c=7 ∨ vp p c=8 := by omega
    rcases hh with h | h | h | h | h | h | h | h | h <;> omega
  rcases hcases with ⟨d,e⟩ | ⟨d,e⟩
  · exact hno (avoidsThree_of_singleton_cube hp hn ha hb d e)
  have h3 : p ≠ 3 := by intro h; exact H.2 h d e
  by_cases h11 : 11 ≤ p
  · obtain ⟨rules⟩ := SingletonTransversals.digitRules_of_prime_ge_11 hp h11
    exact hno (SingletonTransversals.avoids_of_digit_rules hp rules hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
      ha hb (by omega) (by omega))
  have small : p = 2 ∨ p = 5 ∨ p = 7 := by interval_cases p <;> norm_num at *
  rcases small with rfl | h
  · exact hno (avoidsThree_of_one_pos_two_adic (by decide : 4 ≤ 11) hn.h₁ hn.h₂ hn.h₃
      hn.h₁₂ ha hb (by omega) (by omega))
  · exact hno (SingletonTransversals.avoids_of_sixth_power_singleton h hn.h₁ hn.h₂ hn.h₃
      hn.h₁₂ ha hb d (by omega))

private def exceptional (p : ℕ) (a b c : ℤ) : ℕ :=
  if p = 3 ∧ support p a b c = 1 then 24 else 0

private def dyadicCompact (p : ℕ) (a b c : ℤ) : ℕ :=
  if p = 2 then (if support p a b c = 1 then 2 else 6) else 0

private def dyadicCusp (p : ℕ) (a b c : ℤ) : ℕ :=
  if p = 2 then (if support p a b c = 2 then 15 else 4) else 0

private def budget (p : ℕ) (a b c : ℤ) : Prop :=
  let Z := vp p a + vp p b + vp p c
  let D := vp p (a+b) + vp p (a+c) + vp p (b+c)
  let T := vp p (a+b+c)
  let d : ℕ := if support p a b c = 2 then 1 else 0
  (15*d + 5*dyadicCusp p a b c + 60*Z ≤ 45*D + 39*T + exceptional p a b c) ∧
    (d + dyadicCompact p a b c + 4*Z ≤ 3*(D+T))

/-- The sum of two dyadic units has positive valuation whenever it is nonzero. -/
theorem even_sum {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0)
    (va : vp 2 a = 0) (vb : vp 2 b = 0) : 1 ≤ vp 2 (a+b) := by
  have odd {x : ℤ} (hx : x ≠ 0) (h : vp 2 x = 0) : ¬ (2 : ℤ) ∣ x := by
    intro hdiv
    have hv := (pow_dvd_iff_le_vp (by decide : Nat.Prime 2) hx 1).mp (by simpa using hdiv)
    omega
  apply (pow_dvd_iff_le_vp (by decide) hab 1).mp
  have := odd ha va
  have := odd hb vb
  simp only [pow_one, Nat.cast_ofNat]
  omega

private theorem binary_credit {d e t : ℕ} (hd : 0 < d) (h : 3*d < 4*e) (ht : min e d ≤ t) :
    20 + 60*d ≤ 45*e + 39*t ∧ 2 + 4*d ≤ 3*(e+t) := by
  rcases le_total e d with hle | hle
  · rw [min_eq_left hle] at ht
    omega
  · rw [min_eq_right hle] at ht
    omega

private theorem dyadic_singleton_slope {a b c : ℤ} (hn : NonRadoThree a b c)
    (hno : ¬ AvoidsThree a b c 11) (ha : vp 2 a = 0) (hb : vp 2 b = 0) (hc : vp 2 c ≠ 0) :
    3*vp 2 c < 4*vp 2 (a+b) := by
  have h : 7*vp 2 c < 9*vp 2 (a+b) := by
    by_contra! h
    exact hno (avoidsThree_of_one_pos_two_adic (by decide : 4 ≤ 11)
      hn.h₁ hn.h₂ hn.h₃ hn.h₁₂ ha hb (by omega) (by omega))
  omega

private theorem unit_budget {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hno : ¬ AvoidsThree a b c 11) (hs : SingletonFiveSevenths a b c) (ha : vp p a = 0) :
    budget p a b c := by
  obtain ⟨_,sb,sc⟩ := hs p hp
  unfold budget exceptional dyadicCompact dyadicCusp
  dsimp only
  by_cases hb : vp p b = 0 <;> by_cases hc : vp p c = 0
  · by_cases H : p = 2
    · subst p
      have h1 := even_sum hn.h₁ hn.h₂ hn.h₁₂ ha hb
      have h2 := even_sum hn.h₁ hn.h₃ hn.h₁₃ ha hc
      simp [support,ha,hb,hc]
      omega
    · simp [support,ha,hb,hc,H]
  · have H := slope hp hn hno ha hb (sc ha hb)
    have T := min_le_vp_add hp hn.h₁₂ hn.h₃ hn.h₁₂₃
    have credit : p = 2 → 3*vp p c < 4*vp p (a+b) := by
      rintro rfl
      exact dyadic_singleton_slope hn hno ha hb hc
    have extra : p = 2 → 20 + 60*vp p c ≤ 45*vp p (a+b) + 39*vp p (a+b+c) ∧
        2 + 4*vp p c ≤ 3*(vp p (a+b)+vp p (a+b+c)) :=
      fun h => binary_credit (by omega) (credit h) T
    simp only [support,ha,hb,hc,ite_true,ite_false,Nat.zero_add] at *
    by_cases P : p = 2 <;> by_cases Q : p = 3 <;> simp [P,Q] at H T extra hc hb ⊢ <;> omega
  · have H := slope hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h)) ha hc (sb ha hc)
    have T := min_le_vp_add hp hn.h₁₃ hn.h₂ (by simpa only [add_right_comm a c b] using hn.h₁₂₃)
    rw [add_right_comm a c b] at T
    have credit : p = 2 → 3*vp p b < 4*vp p (a+c) := by
      rintro rfl
      exact dyadic_singleton_slope (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h)) ha hc hb
    have extra : p = 2 → 20 + 60*vp p b ≤ 45*vp p (a+c) + 39*vp p (a+b+c) ∧
        2 + 4*vp p b ≤ 3*(vp p (a+c)+vp p (a+b+c)) :=
      fun h => binary_credit (by omega) (credit h) T
    simp only [support,ha,hb,hc,ite_true,ite_false,Nat.zero_add,Nat.add_zero] at *
    by_cases P : p = 2 <;> by_cases Q : p = 3 <;> simp [P,Q] at H T extra hc hb ⊢ <;> omega
  · have hn' := nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn)
    have hno' : ¬ AvoidsThree b c a 11 := fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))
    obtain ⟨eq,lt⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn' hno' hb hc ha
    by_cases P : p = 2
    · subst p
      have hh : 9*vp 2 b < 2*vp 2 (b+c) := by
        by_contra! h
        exact hno' (avoidsThree_of_two_equal_two_adic (by decide : 4 ≤ 11)
          hn'.h₁ hn'.h₂ hn'.h₃ hn'.h₁₂ ha (by omega) eq (by omega))
      simp [support,ha,hb,hc]
      omega
    · simp [support,ha,hb,hc,P]
      omega

private theorem local_budget {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hs : SingletonFiveSevenths a b c) : budget p a b c := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hgab := Nat.gcd_pos_of_pos_left b.natAbs ha
  have hmin := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd, Finsupp.inf_apply] at hmin
  have hlow : vp p a = 0 ∨ vp p b = 0 ∨ vp p c = 0 := by unfold vp; omega
  rcases hlow with h | h | h
  · exact unit_budget hp hn hno hs h
  · have H := unit_budget hp (nonRadoThree_swap₁₂ hn) (fun hh => hno (avoidsThree_swap₁₂ hh))
      (bound_left hs) h
    simpa only [budget,exceptional,dyadicCusp,dyadicCompact,support,add_comm,add_left_comm,add_assoc] using H
  · have H := unit_budget hp (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn))
      (fun hh => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ hh))) (bound_left (bound_right hs)) h
    simpa only [budget,exceptional,dyadicCusp,dyadicCompact,support,add_comm,add_left_comm,add_assoc] using H

private theorem compact_divisor {a b c : ℤ} {m : ℕ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1) (hno : ¬ AvoidsThree a b c 11)
    (hs : SingletonFiveSevenths a b c) (hm : 0 < m)
    (hb : ∀ p, p.Prime → m.factorization p ≤
      (if support p a b c = 2 then 1 else 0) + dyadicCompact p a b c) :
    m*(a.natAbs*b.natAbs*c.natAbs)^4 ∣
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb' := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have hbc := Int.natAbs_pos.mpr hn.h₂₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have H := (local_budget hp hn hg hno hs).2
    have K := hb p hp
    simp (disch := positivity) only [Nat.factorization_mul, Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    unfold vp at H
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem cusp_divisor {a b c : ℤ} {m n : ℕ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1) (hno : ¬ AvoidsThree a b c 11)
    (hs : SingletonFiveSevenths a b c) (hm : 0 < m) (hn' : 0 < n)
    (hb : ∀ p, p.Prime → m.factorization p ≤
      15*(if support p a b c = 2 then 1 else 0) + 5*dyadicCusp p a b c)
    (he : ∀ p, p.Prime → exceptional p a b c ≤ n.factorization p) :
    m*(a.natAbs*b.natAbs*c.natAbs)^60 ∣
      (((a+b).natAbs*(a+c).natAbs*(b+c).natAbs)^45 * (a+b+c).natAbs^39)*n := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb' := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have hbc := Int.natAbs_pos.mpr hn.h₂₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have H := (local_budget hp hn hg hno hs).1
    have K := hb p hp
    have E := he p hp
    simp (disch := positivity) only [Nat.factorization_mul, Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    unfold vp at H
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem prime_val {q : ℕ} (hq : q.Prime) (p : ℕ) :
    q.factorization p = if p=q then 1 else 0 := by
  by_cases h : p=q
  · subst p; simp [hq.factorization]
  · simp [hq.factorization,Finsupp.single_eq_of_ne h,h]

private theorem compact_bound {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1) (hno : ¬ AvoidsThree a b c 11)
    (hs : SingletonFiveSevenths a b c)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (sq : support q a b c = 2) (sr : support r a b c = 2) :
    60*(a.natAbs*b.natAbs*c.natAbs)^4 ≤
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have hbc := Int.natAbs_pos.mpr hn.h₂₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  by_cases hs2 : support 2 a b c = 1
  · have hq2 : q ≠ 2 := by rintro rfl; omega
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have prod : 15 ≤ q*r := by
      have Q : 3 ≤ q := by have := hq.two_le; omega
      have R : 3 ≤ r := by have := hr.two_le; omega
      have hq4 : q ≠ 4 := by rintro rfl; norm_num at hq
      have hr4 : r ≠ 4 := by rintro rfl; norm_num at hr
      by_cases H : q=3
      · exact (by decide : 15 ≤ 3*5) |>.trans (Nat.mul_le_mul Q (by omega))
      · exact (by decide : 15 ≤ 5*3) |>.trans (Nat.mul_le_mul (by omega) R)
    have hd := compact_divisor hn hg hno hs (m := (2:ℕ)^2*(q*r)) (by have := hq.pos; have := hr.pos; positivity) (fun p _ => ?_)
    · apply le_trans _ (Nat.le_of_dvd (by positivity) hd)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 prod)
    · simp only [Nat.factorization_mul (by decide : (2:ℕ)^2 ≠ 0) (Nat.mul_ne_zero hq.ne_zero hr.ne_zero),
        Nat.factorization_mul hq.ne_zero hr.ne_zero,Nat.factorization_pow,Finsupp.add_apply,
        Finsupp.smul_apply,smul_eq_mul,prime_val hq,prime_val hr,prime_val (by decide : Nat.Prime 2)]
      unfold dyadicCompact
      by_cases P : p=2 <;> by_cases Q : p=q <;> by_cases R : p=r <;> simp_all
  · have hd := compact_divisor hn hg hno hs (m := (2:ℕ)^6) (by decide) (fun p _ => ?_)
    · apply le_trans _ (Nat.le_of_dvd (by positivity) hd)
      exact Nat.mul_le_mul_right _ (by decide)
    · simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,prime_val (by decide : Nat.Prime 2)]
      unfold dyadicCompact
      by_cases h : p=2 <;> simp_all

private theorem product_floor {p q r s t : ℕ} (dp : s ≤ p) (dq : s ≤ q) (dr : s ≤ r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (gp : p = s ∨ t ≤ p) (gq : q = s ∨ t ≤ q) (gr : r = s ∨ t ≤ r) :
    s*t*t ≤ p*q*r := by
  rcases gp with h | h
  · have Q : t ≤ q := by omega
    have R : t ≤ r := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul dp Q) R
  · rcases gq with H | H
    · have R : t ≤ r := by omega
      simpa only [Nat.mul_comm s t] using Nat.mul_le_mul (Nat.mul_le_mul h dq) R
    · calc s*t*t = t*t*s := by ring
           _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul h H) dr

private theorem absorb {A Z D T P B E : ℕ} (hZ : 0 < Z) (hA : 0 < A)
    (hg : T^4 ≤ 8^4*A^7)
    (hpay : 1245351^5*8^4*E < A^3*(P^3*B)^5)
    (hdiv : (P^3*B)^5*Z^60 ≤ (D^45*T^39)*E) :
    1245351*Z^12 < A^2*(D^9*T^7) := by
  by_contra! h
  have H := Nat.pow_le_pow_left h 5
  have mul := Nat.mul_le_mul H (Nat.mul_le_mul_right E hg)
  have start := Nat.mul_le_mul_left (A^10) hdiv
  have whole : A^10*((P^3*B)^5*Z^60) ≤ (1245351^5*8^4*E)*(A^7*Z^60) := calc
    _ ≤ _ := start
    _ = (A^2*(D^9*T^7))^5*(T^4*E) := by ring
    _ ≤ _ := mul
    _ = _ := by ring
  have impossible := Nat.mul_lt_mul_of_pos_right hpay (show 0 < A^7*Z^60 by positivity)
  exact (not_lt_of_ge whole) (by convert impossible using 1; ring)

private theorem cusp_bound {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1) (hno : ¬ AvoidsThree a b c 11)
    (hs : SingletonFiveSevenths a b c)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (sp : support p a b c = 2) (sq : support q a b c = 2) (sr : support r a b c = 2)
    (qa : vp q a ≠ 0) (ra : vp r a ≠ 0) (ha7 : 7 ≤ a.natAbs)
    (hgap : (a+b+c).natAbs^4 ≤ 8^4*a.natAbs^7) :
    1245351*(a.natAbs*b.natAbs*c.natAbs)^12 <
      a.natAbs^2 * (((a+b).natAbs*(a+c).natAbs*(b+c).natAbs)^9 * (a+b+c).natAbs^7) := by
  let P := p*q*r
  let B := (2:ℕ)^(dyadicCusp 2 a b c)
  let E := (3:ℕ)^(exceptional 3 a b c)
  have hB : 0 < B := pow_pos (by decide) _
  have hE : 0 < E := pow_pos (by decide) _
  have hP : 0 < P := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hrepr (i : ℕ) : P.factorization i =
      (if i=p then 1 else 0) + (if i=q then 1 else 0) + (if i=r then 1 else 0) := by
    simp [P,Nat.factorization_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.factorization_mul hp.ne_zero hq.ne_zero,prime_val hp,prime_val hq,prime_val hr]
  have hd := cusp_divisor hn hg hno hs (m := (P^3*B)^5) (n := E) (by positivity) hE
    (fun i _ => ?_) (fun i _ => ?_)
  · have hEmax : E ≤ 3^24 := by unfold E exceptional; split <;> decide
    have pay : 1245351^5*8^4*E < a.natAbs^3*(P^3*B)^5 := by
      by_cases haveTwo : support 2 a b c = 2
      · have Bv : B = 32768 := by simp [B,dyadicCusp,haveTwo]
        have plow : 30 ≤ P := SingletonPrimeFactors.three_prime_product hp hq hr hpq hpr hqr
        rw [Bv]
        have W := Nat.mul_le_mul (Nat.pow_le_pow_left ha7 3)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right 32768 (Nat.pow_le_pow_left plow 3)) 5)
        omega
      have Bv : B = 16 := by simp [B,dyadicCusp,haveTwo]
      rw [Bv]
      have odd {u : ℕ} (hu : u.Prime) (su : support u a b c = 2) : 3 ≤ u := by
        have := hu.two_le
        by_contra! h
        have : u=2 := by omega
        subst u
        contradiction
      by_cases haveThree : support 3 a b c = 1
      · have large {u : ℕ} (hu : u.Prime) (su : support u a b c = 2) : 5 ≤ u := by
          by_contra! h
          interval_cases u <;> norm_num at * <;> omega
        have dp := large hp sp
        have dq := large hq sq
        have dr := large hr sr
        have gap {u : ℕ} (hu : u.Prime) (s : 5 ≤ u) : u = 5 ∨ 7 ≤ u := by
          have : u ≠ 6 := by rintro rfl; norm_num at hu
          omega
        have plow : 245 ≤ P := product_floor dp dq dr hpq hpr hqr (gap hp dp) (gap hq dq)
          (gap hr dr)
        have dvd {u : ℕ} (hu : u.Prime) (v : vp u a ≠ 0) : u ∣ a.natAbs := by
          simpa using (hu.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn.h₁) (k := 1)).mpr
            (show 1 ≤ vp u a by omega)
        have hprod := ((Nat.coprime_primes hq hr).mpr hqr).mul_dvd_of_dvd_of_dvd (dvd hq qa) (dvd hr ra)
        have ha25 := (Nat.mul_le_mul dq dr).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn.h₁) hprod)
        have W := Nat.mul_le_mul (Nat.pow_le_pow_left ha25 3)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right 16 (Nat.pow_le_pow_left plow 3)) 5)
        omega
      · have Ev : E = 1 := by simp [E,exceptional,haveThree]
        have gap {u : ℕ} (hu : u.Prime) (s : 3 ≤ u) : u = 3 ∨ 5 ≤ u := by
          have : u ≠ 4 := by rintro rfl; norm_num at hu
          omega
        have dp := odd hp sp
        have dq := odd hq sq
        have dr := odd hr sr
        have plow : 75 ≤ P := product_floor dp dq dr hpq hpr hqr (gap hp dp) (gap hq dq)
          (gap hr dr)
        have W := Nat.mul_le_mul (Nat.pow_le_pow_left ha7 3)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right 16 (Nat.pow_le_pow_left plow 3)) 5)
        rw [Ev]
        omega
    have hab := Int.natAbs_pos.mpr hn.h₁₂
    have hac := Int.natAbs_pos.mpr hn.h₁₃
    have hbc := Int.natAbs_pos.mpr hn.h₂₃
    have ht := Int.natAbs_pos.mpr hn.h₁₂₃
    have ha := Int.natAbs_pos.mpr hn.h₁
    have hb := Int.natAbs_pos.mpr hn.h₂
    have hc := Int.natAbs_pos.mpr hn.h₃
    exact absorb (by positivity) ha hgap pay (Nat.le_of_dvd (by positivity) hd)
  · have F : P.factorization i ≤ if support i a b c = 2 then 1 else 0 := by
      rw [hrepr]
      by_cases H : i=p <;> by_cases K : i=q <;> by_cases L : i=r <;> simp_all
    have G : B.factorization i = dyadicCusp i a b c := by
      simp only [B,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,prime_val (by decide : Nat.Prime 2)]
      unfold dyadicCusp
      by_cases H : i=2 <;> simp [H]
    simp only [Nat.factorization_mul (pow_ne_zero _ hP.ne') hB.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,G]
    omega
  · simp only [E,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,prime_val (by decide : Nat.Prime 3)]
    unfold exceptional
    by_cases H : i=3 <;> simp [H]

private def condition (a b c : ℤ) : Prop :=
  Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1 ∧ SingletonFiveSevenths a b c

end SingletonCompensation

open SingletonCompensation in
/-- Eleven colours suffice when every singleton prime has order at most eight or
its opposite signed sum has valuation at least five sevenths of its order. -/
theorem minColours_le_11_of_singleton_five_sevenths (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hs : SingletonFiveSevenths (a 0) (a 1) (a 2)) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  apply avoidsThree_of_ordered_condition (P := condition) _ _ _ _ (nonRadoThree_of_not_radoCondition hn) ⟨hg,hs⟩
  · intro u v w h
    exact ⟨by simpa only [Nat.gcd_comm v.natAbs u.natAbs] using h.1,bound_left h.2⟩
  · intro u v w h
    exact ⟨by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using h.1,bound_right h.2⟩
  · intro u v w h
    simpa only [condition,SingletonFiveSevenths,← neg_add,Int.natAbs_neg,vp_neg] using h
  · intro u v w hu huv hw hN h
    apply avoidsThree_of_compact_and_cusp hu huv hw hN h.1
    · intro hno p q hp hq hpq sp sq
      exact compact_bound hN h.1 hno h.2 hp hq hpq sp sq
    · intro hno p q r hp hq hr hpq hpr hqr sp sq sr qa ra ha
      rcases compact_or_signed_sum_bound hu huv hw hN (by simpa using h.1) hno with hc | hg
      · have hb := compact_bound hN h.1 hno h.2 hp hq hpq sp sq
        simp only [Int.natAbs_neg, ← sub_eq_add_neg] at hb
        have h1 := Int.natAbs_pos.mpr hN.h₁
        have h2 := Int.natAbs_pos.mpr hN.h₂
        have h3 := Int.natAbs_pos.mpr (show w ≠ 0 by omega)
        have hz : 0 < (u.natAbs*v.natAbs*w.natAbs)^4 := by positivity
        exact False.elim ((by decide : ¬ 60 ≤ 59) ((Nat.mul_le_mul_right_iff hz).mp (hb.trans hc)))
      · exact cusp_bound hN h.1 hno h.2 hp hq hr hpq hpr hqr sp sq sr qa ra ha
          (by simpa only [sub_eq_add_neg] using hg)

open SingletonCompensation in
/-- A primitive triple admits eleven colours if all singleton exponents are at most eight. -/
theorem minColours_le_11_of_ninth_power_free_singletons (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hs : BoundedSingletons 8 (a 0) (a 1) (a 2)) : minColours a ≤ 11 := by
  apply minColours_le_11_of_singleton_five_sevenths a hn hg
  intro p hp
  obtain ⟨x,y,z⟩ := hs p hp
  exact ⟨fun u v => Or.inl (x u v),fun u v => Or.inl (y u v),fun u v => Or.inl (z u v)⟩

open SingletonCompensation in
/-- Eleven colours suffice if each singleton exponent is at most six. -/
theorem minColours_le_11_of_seventh_power_free_singletons (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hs : BoundedSingletons 6 (a 0) (a 1) (a 2)) : minColours a ≤ 11 := by
  apply minColours_le_11_of_ninth_power_free_singletons a hn hg
  intro p hp
  obtain ⟨x,y,z⟩ := hs p hp
  exact ⟨fun u v => (x u v).trans (by decide),fun u v => (y u v).trans (by decide),
    fun u v => (z u v).trans (by decide)⟩

end TruthMines.RadoBoundedness
