module

public import TruthMines.Results.RadoBoundedness.CoefficientHeight

/-!
# Eleven colours for a small minimum coefficient

The Archimedean coordinate caps give three strict integer tests, according to
the position of the right-hand coefficient. The height bound and the three
pair divisibilities then leave a finite calculation for each minimum.

For minimum `a = s`, fix the signed difference `d = b - c`. The product
`(b*c)^20` divides `R = s^20 * |s+d|^32 * |d|^15`. Rounding up each
prime exponent of `R` divided by twenty gives an integer `D` with
`R ∣ D^20`, so `b*c ∣ D`. Factoring `s`, `|d|`, and `|s+d|` (all below `19^2`)
by trial division over `{2,3,5,7,11,13,17}` yields `D` and its prime
factorization directly, and pruning divisors above the height bound `H`
leaves only a tiny finite check.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

private def capTest (a b c : ℤ) : Prop :=
  if c < a then (a - c) * b < a * c
  else if c < b then (b - c) ^ 2 * c < a * b ^ 2
  else c < a + b ∨ (c - a - b) ^ 2 < 4 * a * b

private instance (a b c : ℤ) : Decidable (capTest a b c) := by
  unfold capTest
  infer_instance

private theorem capTest_of_not_avoids {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hn : NonRadoThree a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) :
    capTest a b c := by
  have hac : a ≠ c := by have := hn.h₁₃; omega
  have hbc : b ≠ c := by have := hn.h₂₃; omega
  have h := arch_weight_cap_sum_of_not_avoids_11 ha (ha.trans_le hab) hc hac hbc hno
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  by_cases hca : c < a
  · simp only [capTest, hca, ↓reduceIte]
    have h₁ : ¬ (a : ℝ) < c := by exact_mod_cast not_lt.mpr hca.le
    have h₂ : ¬ (b : ℝ) < c := by exact_mod_cast not_lt.mpr (hca.le.trans hab)
    simp only [archWeightCap, h₁, h₂, ↓reduceIte] at h
    field_simp at h
    have h' : ((a : ℝ) - c) * b < a * c := by
      linarith
    exact_mod_cast h'
  · have hac' : (a : ℝ) < c := by exact_mod_cast (show a < c by omega)
    by_cases hcb : c < b
    · simp only [capTest, hca, hcb, ↓reduceIte]
      have hbc' : ¬ (b : ℝ) < c := by exact_mod_cast not_lt.mpr hcb.le
      simp only [archWeightCap, hac', hbc', ↓reduceIte] at h
      have hh := mul_lt_mul_of_pos_right h hb'
      rw [add_mul, div_mul_cancel₀ _ hb'.ne'] at hh
      have hlt : ((b : ℝ) - c) * c < Real.sqrt ((a : ℝ) * c) * b := by linarith
      have hnneg : 0 ≤ ((b : ℝ) - c) * c :=
        mul_nonneg (by exact_mod_cast sub_nonneg.mpr hcb.le) hc'.le
      have hsq := pow_lt_pow_left₀ hlt hnneg (by decide : 2 ≠ 0)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have h' : ((b : ℝ) - c) ^ 2 * c < a * b ^ 2 := by
        apply (mul_lt_mul_iff_right₀ hc').mp
        linarith
      exact_mod_cast h'
    · simp only [capTest, hca, hcb, ↓reduceIte]
      by_cases hs : c < a + b
      · exact Or.inl hs
      right
      have hbc' : (b : ℝ) < c := by exact_mod_cast (show b < c by omega)
      simp only [archWeightCap, hac', hbc', ↓reduceIte] at h
      have hsq := pow_lt_pow_left₀ h hc'.le (by decide : 2 ≠ 0)
      let x := Real.sqrt ((a : ℝ) * c)
      let y := Real.sqrt ((b : ℝ) * c)
      have hx : x ^ 2 = (a : ℝ) * c := Real.sq_sqrt (by positivity)
      have hy : y ^ 2 = (b : ℝ) * c := Real.sq_sqrt (by positivity)
      change (c : ℝ) ^ 2 < (x + y) ^ 2 at hsq
      have hlt : ((c : ℝ) - a - b) * c < 2 * x * y := by nlinarith
      have hlow : 0 ≤ ((c : ℝ) - a - b) * c :=
        mul_nonneg (by exact_mod_cast (show 0 ≤ c - a - b by omega)) hc'.le
      have hsq' := pow_lt_pow_left₀ hlt hlow (by decide : 2 ≠ 0)
      simp only [mul_pow, hx, hy] at hsq'
      have h' : ((c : ℝ) - a - b) ^ 2 < 4 * a * b := by
        apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hc')).mp
        linarith
      exact_mod_cast h'

private def dividesPair (x y z : ℤ) : Prop :=
  (x.natAbs * y.natAbs) ^ 20 ∣ z.natAbs ^ 20 * (x + y + z).natAbs ^ 32 * (x + y).natAbs ^ 15

private instance (x y z : ℤ) : Decidable (dividesPair x y z) := by
  unfold dividesPair
  infer_instance

private def possible (a b c : ℤ) : Prop :=
  0 < a ∧ a ≤ b ∧ 0 < c ∧ a ≠ c ∧ b ≠ c ∧ a + b ≠ c ∧
  Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 ∧ capTest a b c ∧
  dividesPair b (-c) a ∧ dividesPair a (-c) b ∧ dividesPair a b (-c)

private instance (a b c : ℤ) : Decidable (possible a b c) := by unfold possible; infer_instance

private theorem possible_of_not_avoids {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b (-c) 11) : possible a b c := by
  have hac := hn.h₁₃
  have hbc := hn.h₂₃
  have hsum := hn.h₁₂₃
  refine ⟨ha, hab, hc, by omega, by omega, by omega, hg,
    capTest_of_not_avoids ha hab hc hn hno, ?_, ?_, ?_⟩
  · apply pair_dvd_of_not_avoids_11 (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn)) _ _
    · simpa [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
    · exact fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))
  · apply pair_dvd_of_not_avoids_11 (nonRadoThree_swap₂₃ hn) _ _
    · simpa [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
    · exact fun h => hno (avoidsThree_swap₂₃ h)
  · apply pair_dvd_of_not_avoids_11 hn _ hno
    simpa using hg

/-- Balanced binary range check over `[lo, lo + len)`. -/
private def checkSpan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, 1 => f lo
  | lo, len + 2 =>
    let half := (len + 2) / 2
    checkSpan f lo half && checkSpan f (lo + half) (len + 2 - half)

private theorem checkSpan_sound {f : ℕ → Bool} {lo len i : ℕ}
    (ht : checkSpan f lo len = true) (hlo : lo ≤ i) (hhi : i < lo + len) : f i = true := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => omega
    | 1 =>
      have : i = lo := by omega
      subst this; simpa [checkSpan] using ht
    | len + 2 =>
      simp only [checkSpan, Bool.and_eq_true] at ht
      by_cases h : i < lo + (len + 2) / 2
      · exact ih ((len + 2) / 2) (by omega) ht.1 hlo h
      · exact ih (len + 2 - (len + 2) / 2) (by omega) ht.2 (by omega) (by omega)

private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorProduct fs

private def checkDivisorsLoop (H p : ℕ) (go : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, cur => if cur ≤ H then go cur else true
  | k + 1, cur => if cur ≤ H then go cur && checkDivisorsLoop H p go k (cur * p) else true

private def checkDivisorsLe (H : ℕ) : List (ℕ × ℕ) → ℕ → (ℕ → Bool) → Bool
  | [], n, f => if n ≤ H then f n else true
  | (p, e) :: fs, n, f => checkDivisorsLoop H p (fun cur => checkDivisorsLe H fs cur f) e n

private theorem checkDivisorsLoop_sound {H p : ℕ} {go : ℕ → Bool}
    {e k cur : ℕ} (hk : k ≤ e) (hle : cur * p ^ k ≤ H) (hp : 0 < p)
    (ht : checkDivisorsLoop H p go e cur = true) : go (cur * p ^ k) = true := by
  induction e generalizing k cur with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [pow_zero, mul_one] at hle ⊢
    simpa [checkDivisorsLoop, hle] using ht
  | succ e ih =>
    have hcur : cur ≤ H := by
      have : 1 ≤ p ^ k := Nat.one_le_pow k p hp
      nlinarith
    simp only [checkDivisorsLoop, hcur, ↓reduceIte, Bool.and_eq_true] at ht
    cases k with
    | zero => simpa using ht.1
    | succ k =>
      have hstep : cur * p ^ (k + 1) = (cur * p) * p ^ k := by
        rw [pow_succ, mul_assoc, mul_comm (p ^ k) p, ← mul_assoc]
      rw [hstep] at hle ⊢
      exact ih (by omega) hle ht.2

private theorem checkDivisorsLe_sound {H : ℕ} {fs : List (ℕ × ℕ)} {n m : ℕ} {f : ℕ → Bool}
    (hp : ∀ u ∈ fs, Nat.Prime u.1) (hm : m ∣ factorProduct fs) (hm0 : 0 < m)
    (hle : n * m ≤ H) (ht : checkDivisorsLe H fs n f = true) : f (n * m) = true := by
  induction fs generalizing n m with
  | nil =>
    have hm1 : m = 1 := Nat.dvd_one.mp (by simpa [factorProduct] using hm)
    subst hm1
    simp only [mul_one] at hle ⊢
    simpa [checkDivisorsLe, hle] using ht
  | cons u fs ih =>
    obtain ⟨p, e⟩ := u
    change m ∣ p ^ e * factorProduct fs at hm
    obtain ⟨m₁, m₂, hd₁, hd₂, hmul⟩ := exists_dvd_and_dvd_of_dvd_mul hm
    have hprime : Nat.Prime p := hp (p, e) (List.mem_cons_self ..)
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hprime).mp hd₁
    have hm₂0 : 0 < m₂ := by
      by_contra h0
      have : m₂ = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    have hcur_le : n * p ^ k ≤ H := by
      have h1 : n * p ^ k * 1 ≤ n * p ^ k * m₂ := Nat.mul_le_mul_left _ hm₂0
      rw [mul_one] at h1
      rw [hmul, he, ← mul_assoc] at hle
      exact h1.trans hle
    have hstep := checkDivisorsLoop_sound hk hcur_le hprime.pos ht
    have hnext := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)) hd₂ hm₂0
      (by rwa [hmul, he, ← mul_assoc] at hle) hstep
    simpa [hmul, he, mul_assoc] using hnext

/-- Divide out prime `p` at most `fuel` times. -/
private def divOut (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p == 0 then
      let (e, r) := divOut p fuel (n / p)
      (e + 1, r)
    else (0, n)

private theorem divOut_spec {p : ℕ} (_hp : 0 < p) (fuel n : ℕ) :
    p ^ (divOut p fuel n).1 * (divOut p fuel n).2 = n := by
  induction fuel generalizing n with
  | zero => simp [divOut]
  | succ fuel ih =>
    simp only [divOut]
    split
    · rename_i hmod
      have hdiv : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod))
      have := ih (n / p)
      dsimp only
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc, this, mul_comm, hdiv]
    · simp

private theorem divOut_le {p : ℕ} (hp : 0 < p) (fuel n : ℕ) :
    (divOut p fuel n).2 ≤ n := by
  have h := divOut_spec hp fuel n
  have hpow : 1 ≤ p ^ (divOut p fuel n).1 := Nat.one_le_pow _ _ hp
  calc (divOut p fuel n).2 = 1 * (divOut p fuel n).2 := (one_mul _).symm
    _ ≤ p ^ (divOut p fuel n).1 * (divOut p fuel n).2 := Nat.mul_le_mul_right _ hpow
    _ = n := h

private theorem divOut_not_dvd {p : ℕ} (hp : 2 ≤ p) {fuel n : ℕ} (hn : 0 < n) (hsmall : n < p ^ fuel) :
    ¬ p ∣ (divOut p fuel n).2 := by
  induction fuel generalizing n with
  | zero => simp at hsmall; omega
  | succ fuel ih =>
    simp only [divOut]
    split
    · rename_i hmod
      have hd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hlt : n / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hsmall
      exact ih hpos hlt
    · rename_i hmod
      intro hd
      exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))

private theorem prime_of_no_small_factor {r : ℕ} (hr1 : 1 < r) (hr : r < 361)
    (h2 : ¬ 2 ∣ r) (h3 : ¬ 3 ∣ r) (h5 : ¬ 5 ∣ r) (h7 : ¬ 7 ∣ r)
    (h11 : ¬ 11 ∣ r) (h13 : ¬ 13 ∣ r) (h17 : ¬ 17 ∣ r) : Nat.Prime r := by
  by_contra hnp
  have hp : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : r.minFac ∣ r := Nat.minFac_dvd r
  have hsq : r.minFac ^ 2 ≤ r := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hlt : r.minFac < 19 := by nlinarith
  have hcls : r.minFac = 2 ∨ r.minFac = 3 ∨ r.minFac = 5 ∨ r.minFac = 7 ∨
      r.minFac = 11 ∨ r.minFac = 13 ∨ r.minFac = 17 := by
    have : ∀ q : Fin 19, q.val.Prime →
        q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 ∨ q.val = 11 ∨ q.val = 13 ∨ q.val = 17 := by
      decide
    exact this ⟨r.minFac, hlt⟩ hp
  rcases hcls with h | h | h | h | h | h | h <;> rw [h] at hd <;> contradiction

private structure SmallFact where
  e2 : ℕ
  e3 : ℕ
  e5 : ℕ
  e7 : ℕ
  e11 : ℕ
  e13 : ℕ
  e17 : ℕ
  rem : ℕ

private def smallFactor (n : ℕ) : SmallFact :=
  let (e2, n) := divOut 2 9 n
  let (e3, n) := divOut 3 6 n
  let (e5, n) := divOut 5 4 n
  let (e7, n) := divOut 7 4 n
  let (e11, n) := divOut 11 3 n
  let (e13, n) := divOut 13 3 n
  let (e17, n) := divOut 17 3 n
  ⟨e2, e3, e5, e7, e11, e13, e17, n⟩

private def SmallFact.val (f : SmallFact) : ℕ :=
  2 ^ f.e2 * 3 ^ f.e3 * 5 ^ f.e5 * 7 ^ f.e7 * 11 ^ f.e11 * 13 ^ f.e13 * 17 ^ f.e17 * f.rem

private theorem smallFactor_spec {n : ℕ} (hn : 0 < n) (hlt : n < 361) :
    (smallFactor n).val = n ∧ ((smallFactor n).rem = 1 ∨ Nat.Prime (smallFactor n).rem) := by
  dsimp only [smallFactor, SmallFact.val]
  set r2 := (divOut 2 9 n).2; set e2 := (divOut 2 9 n).1
  have h2s : 2 ^ e2 * r2 = n := divOut_spec (by decide) 9 n
  have h2le : r2 ≤ n := divOut_le (by decide) 9 n
  have h2pos : 0 < r2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h2s; omega
  have h2nd : ¬ 2 ∣ r2 := divOut_not_dvd (by decide) hn (by omega)
  set r3 := (divOut 3 6 r2).2; set e3 := (divOut 3 6 r2).1
  have h3s : 3 ^ e3 * r3 = r2 := divOut_spec (by decide) 6 r2
  have h3le : r3 ≤ r2 := divOut_le (by decide) 6 r2
  have h3pos : 0 < r3 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h3s; omega
  have h3nd : ¬ 3 ∣ r3 := divOut_not_dvd (by decide) h2pos (by omega)
  set r5 := (divOut 5 4 r3).2; set e5 := (divOut 5 4 r3).1
  have h5s : 5 ^ e5 * r5 = r3 := divOut_spec (by decide) 4 r3
  have h5le : r5 ≤ r3 := divOut_le (by decide) 4 r3
  have h5pos : 0 < r5 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h5s; omega
  have h5nd : ¬ 5 ∣ r5 := divOut_not_dvd (by decide) h3pos (by omega)
  set r7 := (divOut 7 4 r5).2; set e7 := (divOut 7 4 r5).1
  have h7s : 7 ^ e7 * r7 = r5 := divOut_spec (by decide) 4 r5
  have h7le : r7 ≤ r5 := divOut_le (by decide) 4 r5
  have h7pos : 0 < r7 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h7s; omega
  have h7nd : ¬ 7 ∣ r7 := divOut_not_dvd (by decide) h5pos (by omega)
  set r11 := (divOut 11 3 r7).2; set e11 := (divOut 11 3 r7).1
  have h11s : 11 ^ e11 * r11 = r7 := divOut_spec (by decide) 3 r7
  have h11le : r11 ≤ r7 := divOut_le (by decide) 3 r7
  have h11pos : 0 < r11 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h11s; omega
  have h11nd : ¬ 11 ∣ r11 := divOut_not_dvd (by decide) h7pos (by omega)
  set r13 := (divOut 13 3 r11).2; set e13 := (divOut 13 3 r11).1
  have h13s : 13 ^ e13 * r13 = r11 := divOut_spec (by decide) 3 r11
  have h13le : r13 ≤ r11 := divOut_le (by decide) 3 r11
  have h13pos : 0 < r13 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h13s; omega
  have h13nd : ¬ 13 ∣ r13 := divOut_not_dvd (by decide) h11pos (by omega)
  set r17 := (divOut 17 3 r13).2; set e17 := (divOut 17 3 r13).1
  have h17s : 17 ^ e17 * r17 = r13 := divOut_spec (by decide) 3 r13
  have h17le : r17 ≤ r13 := divOut_le (by decide) 3 r13
  have h17pos : 0 < r17 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h17s; omega
  have h17nd : ¬ 17 ∣ r17 := divOut_not_dvd (by decide) h13pos (by omega)
  have hval : 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17 * r17 = n := by
    calc _ = 2 ^ e2 * (3 ^ e3 * (5 ^ e5 * (7 ^ e7 * (11 ^ e11 * (13 ^ e13 * (17 ^ e17 * r17)))))) := by ring
      _ = n := by rw [h17s, h13s, h11s, h7s, h5s, h3s, h2s]
  refine ⟨hval, ?_⟩
  by_cases h1 : r17 = 1
  · exact Or.inl h1
  right
  have hd17 : r17 ∣ r13 := ⟨17 ^ e17, by linarith [mul_comm (17 ^ e17) r17]⟩
  have hd13 : r17 ∣ r11 := dvd_trans hd17 ⟨13 ^ e13, by linarith [mul_comm (13 ^ e13) r13]⟩
  have hd11 : r17 ∣ r7 := dvd_trans hd13 ⟨11 ^ e11, by linarith [mul_comm (11 ^ e11) r11]⟩
  have hd7 : r17 ∣ r5 := dvd_trans hd11 ⟨7 ^ e7, by linarith [mul_comm (7 ^ e7) r7]⟩
  have hd5 : r17 ∣ r3 := dvd_trans hd7 ⟨5 ^ e5, by linarith [mul_comm (5 ^ e5) r5]⟩
  have hd3 : r17 ∣ r2 := dvd_trans hd5 ⟨3 ^ e3, by linarith [mul_comm (3 ^ e3) r3]⟩
  exact prime_of_no_small_factor (by omega) (by omega)
    (fun h => h2nd (dvd_trans h hd3)) (fun h => h3nd (dvd_trans h hd5))
    (fun h => h5nd (dvd_trans h hd7)) (fun h => h7nd (dvd_trans h hd11))
    (fun h => h11nd (dvd_trans h hd13)) (fun h => h13nd (dvd_trans h hd17)) h17nd

private def pushIfPos (p e : ℕ) (fs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if e = 0 then fs else (p, e) :: fs

private theorem factorProduct_pushIfPos (p e : ℕ) (fs : List (ℕ × ℕ)) :
    factorProduct (pushIfPos p e fs) = p ^ e * factorProduct fs := by
  unfold pushIfPos
  split
  · subst_vars; simp
  · rfl

private theorem primes_pushIfPos {p e : ℕ} {fs : List (ℕ × ℕ)} (hp : p.Prime)
    (hfs : ∀ u ∈ fs, u.1.Prime) : ∀ u ∈ pushIfPos p e fs, u.1.Prime := by
  unfold pushIfPos
  split
  · exact hfs
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hp
    · exact hfs u hu

private def ceil20 (a b c : ℕ) : ℕ := (20 * a + 15 * b + 32 * c + 19) / 20

private def enclosingFactors (s u t : ℕ) : List (ℕ × ℕ) :=
  let fs := smallFactor s
  let fu := smallFactor u
  let ft := smallFactor t
  let tail :=
    if fu.rem = 1 then
      if ft.rem = 1 then [] else [(ft.rem, 2)]
    else if ft.rem = 1 then
      [(fu.rem, 1)]
    else if fu.rem = ft.rem then
      [(fu.rem, 3)]
    else
      [(fu.rem, 1), (ft.rem, 2)]
  pushIfPos 2 (ceil20 fs.e2 fu.e2 ft.e2) <|
  pushIfPos 3 (ceil20 fs.e3 fu.e3 ft.e3) <|
  pushIfPos 5 (ceil20 fs.e5 fu.e5 ft.e5) <|
  pushIfPos 7 (ceil20 fs.e7 fu.e7 ft.e7) <|
  pushIfPos 11 (ceil20 fs.e11 fu.e11 ft.e11) <|
  pushIfPos 13 (ceil20 fs.e13 fu.e13 ft.e13) <|
  pushIfPos 17 (ceil20 fs.e17 fu.e17 ft.e17) tail

private theorem enclosingFactors_spec {s u t : ℕ} (hs : 0 < s) (hs' : s < 19)
    (hu : 0 < u) (hu' : u < 361) (ht : 0 < t) (ht' : t < 361) :
    (∀ f ∈ enclosingFactors s u t, Nat.Prime f.1) ∧
    s ^ 20 * t ^ 32 * u ^ 15 ∣ (factorProduct (enclosingFactors s u t)) ^ 20 := by
  obtain ⟨hsv, hsr⟩ := smallFactor_spec hs (by omega)
  obtain ⟨huv, hur⟩ := smallFactor_spec hu hu'
  obtain ⟨htv, htr⟩ := smallFactor_spec ht ht'
  have hsrem : (smallFactor s).rem = 1 := by
    have hfin : ∀ k : Fin 19, 0 < k.val → (smallFactor k.val).rem = 1 := by decide
    exact hfin ⟨s, hs'⟩ hs
  set fs := smallFactor s
  set fu := smallFactor u
  set ft := smallFactor t
  have htail_pr : ∀ f ∈ (if fu.rem = 1 then
      if ft.rem = 1 then [] else [(ft.rem, 2)]
    else if ft.rem = 1 then [(fu.rem, 1)]
    else if fu.rem = ft.rem then [(fu.rem, 3)]
    else [(fu.rem, 1), (ft.rem, 2)]), Nat.Prime f.1 := by
    split_ifs with h1 h2 h3 h4 <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
    · intro _ h; exact False.elim h
    · rintro f rfl; exact htr.resolve_left h2
    · rintro f rfl; exact hur.resolve_left h1
    · rintro f rfl; exact hur.resolve_left h1
    · rintro f (rfl | rfl)
      · exact hur.resolve_left h1
      · exact htr.resolve_left h3
  have htail_dvd : ft.rem ^ 32 * fu.rem ^ 15 ∣ (factorProduct (if fu.rem = 1 then
      if ft.rem = 1 then [] else [(ft.rem, 2)]
    else if ft.rem = 1 then [(fu.rem, 1)]
    else if fu.rem = ft.rem then [(fu.rem, 3)]
    else [(fu.rem, 1), (ft.rem, 2)])) ^ 20 := by
    split_ifs with h1 h2 h3 h4
    · simp [h1, h2, factorProduct]
    · simp only [h1, one_pow, mul_one, factorProduct, mul_one, ← pow_mul]
      exact Nat.pow_dvd_pow ft.rem (by decide : 32 ≤ 2 * 20)
    · simp only [h3, one_pow, one_mul, factorProduct, mul_one, ← pow_mul]
      exact Nat.pow_dvd_pow fu.rem (by decide : 15 ≤ 1 * 20)
    · simp only [← h4, ← pow_add, factorProduct, mul_one, ← pow_mul]
      exact Nat.pow_dvd_pow fu.rem (by decide : 32 + 15 ≤ 3 * 20)
    · simp only [factorProduct, mul_one, mul_pow, ← pow_mul]
      rw [mul_comm (ft.rem ^ 32)]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow fu.rem (by decide : 15 ≤ 1 * 20))
        (Nat.pow_dvd_pow ft.rem (by decide : 32 ≤ 2 * 20))
  constructor
  · unfold enclosingFactors
    exact primes_pushIfPos (by decide) (primes_pushIfPos (by decide) (primes_pushIfPos (by decide)
      (primes_pushIfPos (by decide) (primes_pushIfPos (by decide) (primes_pushIfPos (by decide)
      (primes_pushIfPos (by decide) htail_pr))))))
  · have hfp : factorProduct (enclosingFactors s u t) =
        2 ^ ceil20 fs.e2 fu.e2 ft.e2 * 3 ^ ceil20 fs.e3 fu.e3 ft.e3 *
        5 ^ ceil20 fs.e5 fu.e5 ft.e5 * 7 ^ ceil20 fs.e7 fu.e7 ft.e7 *
        11 ^ ceil20 fs.e11 fu.e11 ft.e11 * 13 ^ ceil20 fs.e13 fu.e13 ft.e13 *
        17 ^ ceil20 fs.e17 fu.e17 ft.e17 *
        factorProduct (if fu.rem = 1 then
          if ft.rem = 1 then [] else [(ft.rem, 2)]
        else if ft.rem = 1 then [(fu.rem, 1)]
        else if fu.rem = ft.rem then [(fu.rem, 3)]
        else [(fu.rem, 1), (ft.rem, 2)]) := by
      unfold enclosingFactors
      simp only [factorProduct_pushIfPos, mul_assoc]
      rfl
    rw [hfp, ← hsv, ← htv, ← huv]
    have hpd (p a b c : ℕ) : p ^ (20 * a + 32 * c + 15 * b) ∣ (p ^ ceil20 a b c) ^ 20 := by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by unfold ceil20; omega)
    have hprod_lhs : fs.val ^ 20 * ft.val ^ 32 * fu.val ^ 15 =
        2 ^ (20 * fs.e2 + 32 * ft.e2 + 15 * fu.e2) *
        3 ^ (20 * fs.e3 + 32 * ft.e3 + 15 * fu.e3) *
        5 ^ (20 * fs.e5 + 32 * ft.e5 + 15 * fu.e5) *
        7 ^ (20 * fs.e7 + 32 * ft.e7 + 15 * fu.e7) *
        11 ^ (20 * fs.e11 + 32 * ft.e11 + 15 * fu.e11) *
        13 ^ (20 * fs.e13 + 32 * ft.e13 + 15 * fu.e13) *
        17 ^ (20 * fs.e17 + 32 * ft.e17 + 15 * fu.e17) *
        (ft.rem ^ 32 * fu.rem ^ 15) := by
      simp only [SmallFact.val, hsrem, mul_one, mul_pow, ← pow_mul, pow_add]
      ring
    rw [hprod_lhs]
    simp only [mul_pow]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (hpd 2 fs.e2 fu.e2 ft.e2) (hpd 3 fs.e3 fu.e3 ft.e3))
        (hpd 5 fs.e5 fu.e5 ft.e5)) (hpd 7 fs.e7 fu.e7 ft.e7))
        (hpd 11 fs.e11 fu.e11 ft.e11)) (hpd 13 fs.e13 fu.e13 ft.e13))
        (hpd 17 fs.e17 fu.e17 ft.e17)) htail_dvd

private def capTestNat (s b c : ℕ) : Bool :=
  if c < b then (b - c) ^ 2 * c < s * b ^ 2
  else c < s + b || (c - s - b) ^ 2 < 4 * s * b

private def checkCandidate (s b c D : ℕ) : Bool :=
  if c < s || b < s || b == c || s == c || s + b == c then true
  else if D % (b * c) != 0 then true
  else if !capTestNat s b c then true
  else if Nat.gcd (Nat.gcd s b) c != 1 then true
  else decide (¬ possible s b c)

private def checkedGap (s H : ℕ) (d : ℤ) : Bool :=
  let u := d.natAbs
  let t := ((s : ℤ) + d).natAbs
  if u == 0 || t == 0 then true
  else
    let fs := enclosingFactors s u t
    let D := factorProduct fs
    checkDivisorsLe H fs 1 (fun b =>
      let c := (b : ℤ) - d
      if c < (s : ℤ) || (H : ℤ) < c then true
      else checkCandidate s b c.toNat D)

private theorem checkedGap_sound {s H b : ℕ} {c : ℤ} (hs0 : 0 < s) (hs19 : s < 19)
    (hs : (s : ℤ) ≤ c) (hbH : b ≤ H) (hcH : c ≤ H) (hdlt : (b - c).natAbs < 361)
    (htlt : ((s : ℤ) + (b - c)).natAbs < 361)
    (hp : possible s b c) (ht : checkedGap s H ((b : ℤ) - c) = true) : False := by
  have ⟨_, hab, _, hac, hbc, hsum, hgcd, hcap, hd, _, _⟩ := hp
  let d := (b : ℤ) - c
  have hd0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by dsimp [d]; omega)
  have ht0 : ((s : ℤ) + d).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by dsimp [d]; omega)
  change checkedGap s H d = true at ht
  simp only [checkedGap, Bool.or_eq_true, beq_iff_eq, hd0, ht0, or_self, ↓reduceIte] at ht
  obtain ⟨hpr, hroot⟩ := enclosingFactors_spec hs0 hs19 (Nat.pos_of_ne_zero hd0) hdlt
    (Nat.pos_of_ne_zero ht0) htlt
  set fs := enclosingFactors s d.natAbs ((s : ℤ) + d).natAbs
  have hdvd : (b * c.natAbs) ^ 20 ∣ s ^ 20 * ((s : ℤ) + d).natAbs ^ 32 * d.natAbs ^ 15 := by
    simpa [dividesPair, d, sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using hd
  have hd' : b * c.natAbs ∣ factorProduct fs :=
    (Nat.pow_dvd_pow_iff (by decide : 20 ≠ 0)).mp (hdvd.trans hroot)
  have hb' := dvd_trans (Nat.dvd_mul_right b c.natAbs) hd'
  have hbpos : 0 < b := by omega
  have htest := checkDivisorsLe_sound (H := H) (fs := fs) (n := 1) (m := b) hpr hb' hbpos
    (by simpa using hbH) ht
  have heq : (b : ℤ) - d = c := by dsimp [d]; omega
  have hc_toNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hc_abs : c.natAbs = c.toNat := by omega
  simp only [one_mul, heq, not_lt.mpr hs, not_lt.mpr hcH, or_self] at htest
  unfold checkCandidate at htest
  have hmod0 : factorProduct fs % (b * c.toNat) = 0 :=
    Nat.mod_eq_zero_of_dvd (by rwa [← hc_abs])
  have hcapN : capTestNat s b c.toNat = true := by
    unfold capTestNat
    unfold capTest at hcap
    have hns : ¬ c < (s : ℤ) := not_lt.mpr hs
    simp only [hns, ↓reduceIte] at hcap
    by_cases hcb : c.toNat < b
    · have hcbZ : c < (b : ℤ) := by omega
      simp only [hcb, ↓reduceIte]
      simp only [hcbZ, ↓reduceIte] at hcap
      exact decide_eq_true (by zify [le_of_lt hcb]; simpa [hc_toNat] using hcap)
    · have hcbZ : ¬ c < (b : ℤ) := by omega
      simp only [hcb, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      simp only [hcbZ, ↓reduceIte] at hcap
      rcases hcap with h1 | h2
      · left; omega
      · by_cases hsb : c.toNat < s + b
        · left; exact hsb
        · right
          zify [show s ≤ c.toNat by omega, show b ≤ c.toNat - s by omega]
          simpa [hc_toNat, sub_sub] using h2
  have hgcd' : Nat.gcd (Nat.gcd s b) c.toNat = 1 := by simpa [hc_abs] using hgcd
  have hskip : (c.toNat < s || b < s || b == c.toNat || s == c.toNat || s + b == c.toNat) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  simp only [hskip, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, hmod0, not_true_eq_false,
    hcapN, Bool.not_true, hgcd', ne_eq] at htest
  have hnotp := of_decide_eq_true htest
  exact hnotp (by simpa [hc_toNat] using hp)

private theorem gap_bound {a b c H D : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hac : a < c) (hbc : b ≠ c) (hH : max b c ≤ H) (hD : 10*a + 2*a^2 ≤ D)
    (hDs : a ≤ D) (hSq : 4*a*H ≤ (D-a)^2) (hcap : capTest a b c) :
    |b-c| ≤ D := by
  have hc := ha.trans hac
  have hb := ha.trans_le hab
  have hBH := (le_max_left b c).trans hH
  have hCH := (le_max_right b c).trans hH
  rcases lt_or_gt_of_ne hbc with h | h
  · rw [abs_of_nonpos (by omega)]
    simp only [capTest, not_lt.mpr hac.le, not_lt.mpr h.le, ↓reduceIte] at hcap
    rcases hcap with hsum | hpow
    · omega
    · by_contra! hg
      have hh := mul_le_mul_of_nonneg_left hBH (show 0 ≤ 4*a by omega)
      have hlt := sq_lt_sq₀ (a := D-a) (b := c-a-b) (by omega) (by omega)
      have := hlt.mpr (by omega)
      linarith
  · rw [abs_of_nonneg (by omega)]
    simp only [capTest, not_lt.mpr hac.le, h, ↓reduceIte] at hcap
    by_cases hfar : 4*a ≤ c
    · have hcomp : b < 2*c := by
        by_contra! hh
        have hsq := pow_le_pow_left₀ hb.le (show b ≤ 2*(b-c) by omega) 2
        have hl := mul_le_mul_of_nonneg_right hfar (sq_nonneg (b-c))
        nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
      have hsq := pow_lt_pow_left₀ hcomp hb.le (by decide : 2 ≠ 0)
      have hd : (b-c)^2 < 4*a*c := by
        apply (mul_lt_mul_iff_left₀ hc).mp
        nlinarith [mul_lt_mul_of_pos_left hsq ha]
      have hg := mul_le_mul_of_nonneg_left hCH (show 0 ≤ 4*a by omega)
      by_contra! hh
      have hlt := pow_lt_pow_left₀ (show D-a < b-c by omega) (show 0 ≤ D-a by omega)
        (by decide : 2 ≠ 0)
      linarith
    · have hprod : b * (c-a) < 2*c^2 := by
        apply (mul_lt_mul_iff_left₀ hb).mp
        nlinarith [pow_pos hc 3]
      have hw : 1 ≤ c-a := by omega
      have hsmall : b < 2*(c-a) + 4*a + 2*a^2 := by
        apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hac)).mp
        nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg a)]
      omega

private def checkedMinimum (s H D : ℕ) : Bool :=
  checkSpan (fun n => checkedGap s H n && checkedGap s H (-(n : ℤ))) 0 (D + 1) &&
    checkSpan (fun a => checkSpan (fun b => decide (¬ possible a b s)) 0 (s + s ^ 2 + 1)) 0 (s + s ^ 2 + 1)

private theorem checked_one : checkedMinimum 1 40 14 = true := by decide +kernel
private theorem checked_two : checkedMinimum 2 248 47 = true := by decide +kernel
private theorem checked_three : checkedMinimum 3 724 97 = true := by decide +kernel
private theorem checked_four : checkedMinimum 4 1546 162 = true := by decide +kernel
private theorem checked_five : checkedMinimum 5 2784 242 = true := by decide +kernel

private theorem checked_six_a :
    checkSpan (fun n => checkedGap 6 4503 n && checkedGap 6 4503 (-(n : ℤ))) 0 115 = true := by
  decide +kernel
private theorem checked_six_b :
    checkSpan (fun n => checkedGap 6 4503 n && checkedGap 6 4503 (-(n : ℤ))) 115 115 = true := by
  decide +kernel
private theorem checked_six_c :
    checkSpan (fun n => checkedGap 6 4503 n && checkedGap 6 4503 (-(n : ℤ))) 230 107 = true := by
  decide +kernel
private theorem checked_six_small :
    checkSpan (fun a => checkSpan (fun b => decide (¬ possible a b 6)) 0 (6 + 6 ^ 2 + 1)) 0 (6 + 6 ^ 2 + 1) = true := by
  decide +kernel

private theorem smallMinimum_of_checks {a b c : ℤ} {s H D : ℕ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c = s) (hs0 : 0 < s) (hs19 : s < 19) (hDlt : D + s < 361)
    (he : 40 ^ 11 * s ^ 29 < (H + 1) ^ 11)
    (hD : 10*s + 2*s^2 ≤ D) (hsD : s ≤ D) (hSq : 4*s*H ≤ (D-s)^2)
    (ht1 : ∀ n, n < D + 1 → (checkedGap s H n && checkedGap s H (-(n : ℤ))) = true)
    (ht2 : checkSpan (fun a => checkSpan (fun b => decide (¬ possible a b s)) 0 (s + s ^ 2 + 1))
      0 (s + s ^ 2 + 1) = true) : AvoidsThree a b (-c) 11 := by
  by_contra hno
  have hp := possible_of_not_avoids ha hab hc hn hg hno
  have hh := coefficient_height_of_not_avoids_11 ha hab hc hn hg hno
  rw [hs] at hh
  have he' : (40 : ℤ) ^ 11 * (s : ℤ) ^ 29 < ((H : ℤ) + 1) ^ 11 := by exact_mod_cast he
  have hm : max b c ≤ (H : ℤ) := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (show (0 : ℤ) ≤ ↑H + 1 by positivity)
      (show (H : ℤ) + 1 ≤ max b c by omega) 11
    omega
  have ea : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have eb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (ha.trans_le hab).le
  have hcap := capTest_of_not_avoids ha hab hc hn hno
  have hac := hn.h₁₃
  by_cases hca : c < a
  · rw [min_eq_right hca.le] at hs
    simp only [capTest, hca, ↓reduceIte] at hcap
    have hbnd : b < c + c ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ a - c - 1 by omega) (show 0 ≤ b - c by omega)]
    rw [hs] at hbnd
    have hbnd' : b.toNat < s + s ^ 2 + 1 := by
      exact_mod_cast (show (b.toNat : ℤ) < (s : ℤ) + (s : ℤ) ^ 2 + 1 by omega)
    have hab' : a.toNat < s + s ^ 2 + 1 := by omega
    have ht2a := checkSpan_sound (f := fun a => checkSpan (fun b => decide (¬ possible a b s)) 0 (s + s ^ 2 + 1))
      (i := a.toNat) ht2 (Nat.zero_le _) (by rw [Nat.zero_add]; exact hab')
    have hz := of_decide_eq_true
      (checkSpan_sound (f := fun b => decide (¬ possible a.toNat b s))
        (i := b.toNat) ht2a (Nat.zero_le _) (by rw [Nat.zero_add]; exact hbnd'))
    apply hz
    simpa [ea, eb, ← hs] using hp
  · rw [min_eq_left (le_of_not_gt hca)] at hs
    have hbc : b ≠ c := by have := hn.h₂₃; omega
    have hdI : 10*a + 2*a^2 ≤ (D : ℤ) := by rw [hs]; exact_mod_cast hD
    have hsdI : a ≤ (D : ℤ) := by omega
    have hsqI : 4*a*H ≤ ((D : ℤ) - a)^2 := by
      rw [hs, ← Nat.cast_sub hsD]
      exact_mod_cast hSq
    have hgap := gap_bound ha hab (by omega) hbc hm hdI hsdI hsqI hcap
    have hg' : (b - c).natAbs < D + 1 := by
      have heq := Int.natCast_natAbs (b - c)
      omega
    have hchecked := Bool.and_eq_true_iff.mp (ht1 (b - c).natAbs hg')
    have hd' : checkedGap s H (b - c) = true := by
      by_cases h : 0 ≤ b - c
      · simpa [Int.natCast_natAbs, abs_of_nonneg h] using hchecked.1
      · simpa [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h)] using hchecked.2
    have hbH : b.toNat ≤ H := by
      have := (le_max_left b c).trans hm
      omega
    have hcH : c ≤ H := (le_max_right b c).trans hm
    have hdlt : ((b.toNat : ℤ) - c).natAbs < 361 := by
      rw [eb]; omega
    have htlt : ((s : ℤ) + ((b.toNat : ℤ) - c)).natAbs < 361 := by
      rw [eb]; omega
    apply checkedGap_sound (s := s) (H := H) (b := b.toNat) (c := c) hs0 hs19 (by omega) hbH hcH hdlt htlt
    · simpa [eb, ← hs] using hp
    · simpa [eb] using hd'

private theorem smallMinimum_of_check {a b c : ℤ} {s H D : ℕ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c = s) (hs0 : 0 < s) (hs19 : s < 19) (hDlt : D + s < 361)
    (he : 40 ^ 11 * s ^ 29 < (H + 1) ^ 11)
    (hD : 10*s + 2*s^2 ≤ D) (hsD : s ≤ D) (hSq : 4*s*H ≤ (D-s)^2)
    (ht : checkedMinimum s H D = true) : AvoidsThree a b (-c) 11 := by
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
  exact smallMinimum_of_checks ha hab hc hn hg hs hs0 hs19 hDlt he hD hsD hSq
    (fun n hn => checkSpan_sound h1 (Nat.zero_le n) (by simpa using hn)) h2

/-- A primitive non-Rado equation `ax + by = cz` with minimum coefficient at
most six admits an avoiding eleven-colouring, regardless of coefficient height. -/
theorem avoidsThree_11_of_min_le_six {a b c : ℤ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c ≤ 6) : AvoidsThree a b (-c) 11 := by
  have hcases : min a c = 1 ∨ min a c = 2 ∨ min a c = 3 ∨
      min a c = 4 ∨ min a c = 5 ∨ min a c = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact smallMinimum_of_check (H := 40) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) checked_one
  · exact smallMinimum_of_check (H := 248) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) checked_two
  · exact smallMinimum_of_check (H := 724) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) checked_three
  · exact smallMinimum_of_check (H := 1546) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) checked_four
  · exact smallMinimum_of_check (H := 2784) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) checked_five
  · refine smallMinimum_of_checks (H := 4503) (D := 336) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ checked_six_small
    intro n hn
    by_cases h1 : n < 115
    · exact checkSpan_sound checked_six_a (Nat.zero_le n) (by omega)
    · by_cases h2 : n < 230
      · exact checkSpan_sound checked_six_b (by omega) (by omega)
      · exact checkSpan_sound checked_six_c (by omega) (by omega)

theorem minColours_le_11_of_min_le_six {a b c : ℤ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c ≤ 6) : minColours ![a,b,-c] ≤ 11 :=
  minColours_le_of_avoids ((avoidsColoring_iff_avoidsThree ..).mpr
    (avoidsThree_11_of_min_le_six ha hab hc hn hg hs))

end TruthMines.RadoBoundedness
