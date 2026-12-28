module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.Results.RadoBoundedness.SignedSectionArithmetic
public import TruthMines.Results.RadoBoundedness.SignedDigitTables

/-!
# A bounded angular digit for large primes

The first nonzero digit uses the signed section. On every higher digit we
use the same antisymmetric function supported at fourteen positions near
zero. Its bounded range reduces the two additional cancellation conditions
to linear inequalities on centered integer representatives.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

def centeredDigit (w x : ℤ) := if x ≤ w then x else x-(2*w+1)

def sparse (x : ℤ) : ℤ :=
  if x = 0 ∨ x = 1 then 5
  else if x = -1 ∨ x = -2 then -5
  else if x = 2 ∨ x = 3 ∨ x = 7 then -1
  else if x = -3 ∨ x = -4 ∨ x = -8 then 1
  else if x = 4 then -2 else if x = -5 then 2
  else if x = 5 then -3 else if x = -6 then 3 else 0

private lemma sparse_outside {x : ℤ} (hx : x < -8 ∨ 8 ≤ x) : sparse x = 0 := by
  unfold sparse
  split_ifs <;> omega

private lemma sparse_graph (x : ℤ) :
    ((x < -8 ∨ x = -7 ∨ x = 6 ∨ 8 ≤ x) ∧ sparse x = 0) ∨
    (0 ≤ x ∧ x ≤ 1) ∧ sparse x = 5 ∨ (-2 ≤ x ∧ x ≤ -1) ∧ sparse x = -5 ∨
    ((2 ≤ x ∧ x ≤ 3) ∨ x = 7) ∧ sparse x = -1 ∨
    ((-4 ≤ x ∧ x ≤ -3) ∨ x = -8) ∧ sparse x = 1 ∨
    x = 4 ∧ sparse x = -2 ∨ x = -5 ∧ sparse x = 2 ∨
    x = 5 ∧ sparse x = -3 ∨ x = -6 ∧ sparse x = 3 := by
  by_cases ho : x < -8 ∨ 8 ≤ x
  · exact Or.inl ⟨by omega, sparse_outside ho⟩
  have lo : -8 ≤ x := by omega
  have hi : x ≤ 7 := by omega
  interval_cases x <;> decide

private lemma sparse_bound (x : ℤ) : -5 ≤ sparse x ∧ sparse x ≤ 5 := by
  unfold sparse
  split_ifs <;> omega

private lemma high_bound (x : ℤ) : -1 ≤ highDigit x ∧ highDigit x ≤ 2 := by
  unfold highDigit
  split_ifs <;> omega

private lemma centered_spec {w x : ℤ} (hx : 0 ≤ x) (hxp : x < 2*w+1) :
    (-w ≤ centeredDigit w x ∧ centeredDigit w x ≤ w) ∧
    2*w+1 ∣ x-centeredDigit w x := by
  unfold centeredDigit
  split_ifs <;> exact ⟨⟨by omega, by omega⟩, by simp⟩

private lemma sparse_reflect (x : ℤ) : sparse x + sparse (-1-x) = 0 := by
  by_cases h : x < -8 ∨ 8 ≤ x
  · rw [sparse_outside h,sparse_outside (x := -1-x) (by omega)]
    decide
  · have h₀ : -8 ≤ x := by omega
    have h₁ : x ≤ 7 := by omega
    interval_cases x <;> decide

private lemma sparse_symmetric {w x : ℤ} (hw : 9 ≤ w) (hx : 0 ≤ x) (hxp : x < 2*w+1) :
    sparse (centeredDigit w x) + sparse (centeredDigit w (2*w-x)) = 0 := by
  by_cases he : x = w
  · subst x
    have hc : centeredDigit w w = w := by simp [centeredDigit]
    rw [show 2*w-w=w by omega,hc,sparse_outside (x := w) (by omega)]
    decide
  · have hc : centeredDigit w (2*w-x) = -1-centeredDigit w x := by
      unfold centeredDigit
      split_ifs <;> omega
    rw [hc]
    exact sparse_reflect _

private lemma short_carry {p x : ℤ} (hp : 0 < p) (hlo : -2*p < x)
    (hhi : x < 2*p) (hd : p ∣ x) : x = -p ∨ x = 0 ∨ x = p := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : 2 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left h hp.le
    omega
  by_cases h' : k ≤ -2
  · have := Int.mul_le_mul_of_nonneg_left h' hp.le
    omega
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> simp_all

private lemma sparse_summand {w x y z : ℤ} (hw : 9 ≤ w) (hx : -w ≤ x ∧ x ≤ w)
    (hy : -w ≤ y ∧ y ≤ w) (hz : -w ≤ z ∧ z ≤ w) (hn : z ≠ 0)
    (hs : 2*w+1 ∣ x+z-y) : ¬ 2*w+1 ∣ 1+y+sparse x+highDigit z-sparse y := by
  have hadd := short_carry (by omega) (by omega) (by omega) hs
  intro hd
  have sx := sparse_bound x
  have sy := sparse_bound y
  have sz := high_bound z
  have heq := short_carry (by omega) (by omega) (by omega) hd
  rcases heq with heq | heq | heq
  · -- The negative carry gives `y ≤ 9 - 2w`, so `y ≤ -8` and `sparse y ≤ 1`.
    -- Then `y ≤ 5 - 2w < -w`.
    have hsy : y ≤ -9 ∨ y = -8 := by omega
    rcases hsy with hy' | rfl
    · rw [sparse_outside (x := y) (by omega)] at heq; omega
    · have : sparse (-8) = 1 := by decide
      rw [this] at heq; omega
  · -- With no carry, `y = sparse y - 1 - sparse x - highDigit z`.
    by_cases hy0 : y < -8 ∨ 8 ≤ y
    · -- Here `sparse y = 0`, so `-8 ≤ y ≤ 5`, contradicting `hy0`.
      rw [sparse_outside hy0] at heq
      omega
    · rcases sparse_graph x with ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩ | ⟨_, ex⟩
      all_goals rw [ex] at heq
      all_goals rcases sparse_graph y with ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩ | ⟨_, ey⟩
      all_goals rw [ey] at heq
      all_goals unfold highDigit at heq
      all_goals split_ifs at heq <;> omega
  · -- The positive carry gives `y ≥ 2w - 12 ≥ 6`, so `sparse y ∈ {-1, 0}`.
    -- Then `y ≥ 2w - 8 > w`.
    by_cases hy' : 8 ≤ y
    · rw [sparse_outside (x := y) (by omega)] at heq; omega
    · have hy67 : y = 6 ∨ y = 7 := by omega
      rcases hy67 with rfl | rfl
      · have : sparse 6 = 0 := by decide
        rw [this] at heq; omega
      · have : sparse 7 = -1 := by decide
        rw [this] at heq; omega

private lemma sparse_sum {w x y z : ℤ} (hw : 9 ≤ w) (hx : -w ≤ x ∧ x ≤ w)
    (hy : -w ≤ y ∧ y ≤ w) (hz : -w ≤ z ∧ z ≤ w) (_hn : y ≠ 0)
    (hs : 2*w+1 ∣ x+z+1-y) : ¬ 2*w+1 ∣ y+sparse x+sparse z-highDigit y := by
  have hadd := short_carry (by omega) (by omega) (by omega) hs
  intro hd
  have sx := sparse_bound x
  have sz := sparse_bound z
  have sy := high_bound y
  have heq := short_carry (by omega) (by omega) (by omega) hd
  rcases heq with heq | heq | heq
  · -- The negative carry forces y ≤ 11 - 2*w ≤ -7, so highDigit y is 2.
    have hhy : highDigit y = 2 := by unfold highDigit; split_ifs <;> omega
    rw [hhy] at heq
    have hx_ran : ((-2 ≤ x ∧ x ≤ -1) ∧ sparse x = -5) ∨ (x = 5 ∧ sparse x = -3) := by
      rcases sparse_graph x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hz_ran : ((-2 ≤ z ∧ z ≤ -1) ∧ sparse z = -5) ∨ (z = 5 ∧ sparse z = -3) := by
      rcases sparse_graph z with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases hx_ran with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hz_ran with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · -- With no carry, `y = highDigit y - sparse x - sparse z`, so `-11 ≤ y ≤ 12`.
    -- Splitting on `highDigit y` and on the nonzero sparse terms leaves linear
    -- cases, which `omega` closes with `hadd`.
    by_cases hx0 : x < -8 ∨ 8 ≤ x
    · rw [sparse_outside hx0] at heq
      rcases sparse_graph z with ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩
      all_goals rw [ez] at heq
      all_goals unfold highDigit at heq
      all_goals split_ifs at heq <;> omega
    · by_cases hz0 : z < -8 ∨ 8 ≤ z
      · rw [sparse_outside hz0] at heq
        rcases sparse_graph x with ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩
        all_goals rw [ex] at heq
        all_goals unfold highDigit at heq
        all_goals split_ifs at heq <;> omega
      · -- Both `x` and `z` lie in `[-8, 7]`.
        unfold highDigit at heq
        split_ifs at heq
        all_goals
          rcases sparse_graph x with ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩
          all_goals rw [ex] at heq
          all_goals rcases sparse_graph z with ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩ | ⟨bz, ez⟩
          all_goals rw [ez] at heq
          all_goals omega
  · -- The positive carry gives `y ≥ 2w - 10 > 0`, so `highDigit y = -1` and
    -- `sparse x + sparse z = 2w - y ≥ w ≥ 9`. Hence both sparse terms are `5`.
    have hhy : highDigit y = -1 := by unfold highDigit; split_ifs <;> omega
    rw [hhy] at heq
    have hx_ran : (0 ≤ x ∧ x ≤ 1) ∧ sparse x = 5 := by
      rcases sparse_graph x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hz_ran : (0 ≤ z ∧ z ≤ 1) ∧ sparse z = 5 := by
      rcases sparse_graph z with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    omega

private lemma center_congruence {p x y z X Y Z t : ℤ}
    (hx : p ∣ x-X) (hy : p ∣ y-Y) (hz : p ∣ z-Z) (hs : p ∣ x+z+t-y) :
    p ∣ X+Z+t-Y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  obtain ⟨d,hd⟩ := hs
  exact ⟨d-a-c+b,by linear_combination hd-ha-hc+hb⟩

private lemma center_shift {p y Y T : ℤ} (hy : p ∣ y-Y) (h : p ∣ y+T) : p ∣ Y+T := by
  convert dvd_sub h hy using 1
  ring

private lemma centered_nonzero {w x : ℤ} (hx : 0 < x) (hp : x < 2*w+1) : centeredDigit w x ≠ 0 := by
  unfold centeredDigit
  split_ifs <;> omega

/-- The same bounded signed digit rules work at every odd modulus at least nineteen. -/
def digitRules_of_large_odd (w : ℤ) (hw : 9 ≤ w) : DigitRules (2*w+1) where
  f x := highDigit (centeredDigit w x)
  g x := sparse (centeredDigit w x)
  reflected x hx hp := by
    rw [show 2*w+1-1-x=2*w-x by omega]
    rw [sparse_symmetric hw hx hp]
    omega
  opposite x hx hp := by
    unfold centeredDigit highDigit
    split_ifs <;> omega
  triple x y z t hx hx' hy hy' hz hz' hs ht ht' := by
    obtain ⟨hX,hdX⟩ := centered_spec hx.le hx'
    obtain ⟨hY,hdY⟩ := centered_spec hy.le hy'
    obtain ⟨hZ,hdZ⟩ := centered_spec hz.le hz'
    have h0 := center_congruence (t := 0) hdX hdY hdZ (by simpa using hs)
    have ham := digit_sum_ne (by omega : 13 ≤ 2*w+1)
      (r := centeredDigit w y) (s := centeredDigit w x) (t := centeredDigit w z)
      (by omega) (by omega) (by omega) (centered_nonzero hy hy') (centered_nonzero hx hx')
      (centered_nonzero hz hz') (by simpa using h0) ⟨ht,ht'⟩
    intro hd
    apply ham
    convert center_shift (T := highDigit (centeredDigit w x)+highDigit (centeredDigit w z)-
      highDigit (centeredDigit w y)+t) hdY (by convert hd using 1; ring) using 1; ring
  upperSummand x y z hx hx' hy hy' hz hz' hs := by
    obtain ⟨hX,hdX⟩ := centered_spec hx hx'
    obtain ⟨hY,hdY⟩ := centered_spec hy hy'
    obtain ⟨hZ,hdZ⟩ := centered_spec hz.le hz'
    have h0 := center_congruence (t := 0) hdX hdY hdZ (by simpa using hs)
    intro hd
    apply sparse_summand hw hX hY hZ (centered_nonzero hz hz') (by simpa using h0)
    convert center_shift (T := 1+sparse (centeredDigit w x)+highDigit (centeredDigit w z)-
      sparse (centeredDigit w y)) hdY (by convert hd using 1; ring) using 1; ring
  upperSum x y z hx hx' hy hy' hz hz' hs := by
    obtain ⟨hX,hdX⟩ := centered_spec hx hx'
    obtain ⟨hY,hdY⟩ := centered_spec hy.le hy'
    obtain ⟨hZ,hdZ⟩ := centered_spec hz hz'
    have h0 := center_congruence (t := 1) hdX hdY hdZ hs
    intro hd
    apply sparse_sum hw hX hY hZ (centered_nonzero hy hy') h0
    convert center_shift (T := sparse (centeredDigit w x)+sparse (centeredDigit w z)-
      highDigit (centeredDigit w y)) hdY (by convert hd using 1; ring) using 1; ring

/-- Every prime of size at least eleven admits uniform rules at every digit. -/
theorem digitRules_of_prime_ge_11 {p : ℕ} (hp : p.Prime) (hle : 11 ≤ p) :
    Nonempty (DigitRules (p : ℤ)) := by
  by_cases h : p < 19
  · have : p = 11 ∨ p = 13 ∨ p = 17 := by
      interval_cases p <;> norm_num at *
    apply digitRules_of_small_prime
    omega
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  have he : (p : ℤ) = 2*(w : ℤ)+1 := by exact_mod_cast hw
  rw [he]
  exact ⟨digitRules_of_large_odd _ (by omega)⟩

/-- Every prime at least seven admits uniform angular digit rules. -/
theorem digitRules_of_prime_ge_seven {p : ℕ} (hp : p.Prime) (hle : 7 ≤ p) :
    Nonempty (DigitRules (p : ℤ)) := by
  by_cases H : 11 ≤ p
  · exact digitRules_of_prime_ge_11 hp H
  have E : p=7 := by interval_cases p <;> norm_num at *
  subst p
  exact ⟨digitRules_seven⟩

/-- At every prime at least seven, the two-thirds singleton criterion works
without any bound on the exponent. -/
theorem minColours_le_11_of_large_prime_singleton {p : ℕ} (hp : p.Prime) (hle : 7 ≤ p)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : 0 < vp p c)
    (hscale : 3 * vp p (a+b) ≤ 2 * vp p c) : minColours ![a,b,c] ≤ 11 := by
  obtain ⟨D⟩ := digitRules_of_prime_ge_seven hp hle
  exact minColours_le_of_avoids ((avoidsColoring_iff_avoidsThree a b c 11).mpr
    (avoids_of_digit_rules hp D ha hb hc hab hva hvb hvc hscale))

end TruthMines.RadoBoundedness.SingletonTransversals
