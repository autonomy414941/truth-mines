import TruthMines.RadoBoundedness.CoefficientHeight

/-!
# Eleven colours for a small minimum coefficient

The Archimedean coordinate caps give three strict integer tests, according to
the position of the right-hand coefficient. The height bound and the three
pair divisibilities then leave a finite calculation for each minimum.

For minimum `a = s`, fix the signed difference `d = b - c`. The product
`(b*c)^20` divides `R = s^20 * |s+d|^32 * |d|^15`. Rounding up each
prime exponent of `R` divided by twenty gives an integer `D` with
`R ∣ D^20`, so `b*c ∣ D`. Enumerating the divisors `b` of this much
smaller number determines `c = b - d`. Each row checks the primality
of its factors and `R ∣ D^20` before checking the resulting pairs.
-/

set_option autoImplicit false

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
  have h := arch_weight_cap_sum_of_not_avoids_eleven ha (ha.trans_le hab) hc hac hbc hno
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
  · apply pair_dvd_of_not_avoids_eleven (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn)) _ _
    · simpa [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
    · exact fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))
  · apply pair_dvd_of_not_avoids_eleven (nonRadoThree_swap₂₃ hn) _ _
    · simpa [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
    · exact fun h => hno (avoidsThree_swap₂₃ h)
  · apply pair_dvd_of_not_avoids_eleven hn _ hno
    simpa using hg


private def checkRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && checkRange n f

private theorem checkRange_sound {n i : ℕ} {f : ℕ → Bool} (ht : checkRange n f)
    (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := Bool.and_eq_true_iff.mp ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact ih hp.2 h
    · exact hp.1


private def factorProduct (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map (fun f => f.1 ^ f.2)).prod

private def checkDivisors : List (ℕ × ℕ) → ℕ → (ℕ → Bool) → Bool
  | [], n, f => f n
  | (p, e) :: fs, n, f =>
    checkRange (e + 1) (fun k => checkDivisors fs (n * p ^ k) f)

private theorem checkDivisors_sound {fs : List (ℕ × ℕ)} {n m : ℕ} {f : ℕ → Bool}
    (hp : ∀ u ∈ fs, Nat.Prime u.1) (hm : m ∣ factorProduct fs)
    (ht : checkDivisors fs n f) : f (n * m) := by
  induction fs generalizing n m with
  | nil =>
    have hm' : m ∣ 1 := by simpa [factorProduct] using hm
    have : m = 1 := Nat.dvd_one.mp hm'
    simpa [this, checkDivisors] using ht
  | cons u fs ih =>
    obtain ⟨p,e⟩ := u
    change m ∣ p ^ e * factorProduct fs at hm
    obtain ⟨m₁,m₂,hd₁,hd₂,hm⟩ := exists_dvd_and_dvd_of_dvd_mul hm
    have hprime : Nat.Prime p := hp (p,e) (List.mem_cons_self ..)
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hprime).mp hd₁
    have h := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)) hd₂
      (checkRange_sound ht (Nat.lt_succ_of_le hk))
    simpa [hm,he,Nat.mul_assoc] using h

private def enclosingFactors (s u t : ℕ) : List (ℕ × ℕ) :=
  let ls := s.primeFactorsList
  let lu := u.primeFactorsList
  let lt := t.primeFactorsList
  (ls ++ lu ++ lt).eraseDups.map fun p =>
    (p, (20 * ls.count p + 15 * lu.count p + 32 * lt.count p + 19) / 20)

private def checkedGap (s : ℕ) (d : ℤ) : Bool :=
  let u := d.natAbs
  let t := ((s : ℤ) + d).natAbs
  if u = 0 ∨ t = 0 then true
  else
    let fs := enclosingFactors s u t
    let D := factorProduct fs
    fs.all (fun f => decide f.1.Prime) &&
      decide (s ^ 20 * t ^ 32 * u ^ 15 ∣ D ^ 20) &&
      checkDivisors fs 1 (fun b =>
        let c := (b : ℤ) - d
        if c < s ∨ ¬ b * c.natAbs ∣ D then true else decide (¬ possible s b c))

private theorem checkedGap_sound {s b : ℕ} {c : ℤ} (hs : (s : ℤ) ≤ c)
    (hp : possible s b c) (ht : checkedGap s ((b : ℤ) - c) = true) : False := by
  obtain ⟨_,_,_,_,hbc,hsum,_,_,hd,_,_⟩ := (show possible s b c from hp)
  let d := (b : ℤ) - c
  have hd0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by dsimp [d]; omega)
  have ht0 : ((s : ℤ) + d).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by dsimp [d]; omega)
  change checkedGap s d = true at ht
  simp only [checkedGap, hd0, ht0, or_self, ↓reduceIte, Bool.and_eq_true_iff] at ht
  obtain ⟨⟨hpr, hroot⟩, hdiv⟩ := ht
  let fs := enclosingFactors s d.natAbs ((s : ℤ) + d).natAbs
  have hdvd : (b * c.natAbs) ^ 20 ∣ s ^ 20 * ((s : ℤ) + d).natAbs ^ 32 * d.natAbs ^ 15 := by
    simpa [dividesPair, d, sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using hd
  have hd' : b * c.natAbs ∣ factorProduct fs :=
    (Nat.pow_dvd_pow_iff (by decide : 20 ≠ 0)).mp (hdvd.trans (of_decide_eq_true hroot))
  have hb' := dvd_trans (Nat.dvd_mul_right b c.natAbs) hd'
  have htest := checkDivisors_sound (fs := fs) (n := 1) (m := b)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp hpr v hv)) hb' hdiv
  have heq : (b : ℤ) - d = c := by dsimp [d]; omega
  dsimp only [fs] at hd'
  simp only [one_mul, heq, not_lt.mpr hs, hd', not_true_eq_false, or_self, ↓reduceIte] at htest
  exact (of_decide_eq_true htest) hp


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

private def checkedMinimum (s D : ℕ) : Bool :=
  checkRange (D + 1) (fun n => checkedGap s n && checkedGap s (-(n : ℤ))) &&
    checkRange (s + s ^ 2 + 1) (fun a => checkRange (s + s ^ 2 + 1) (fun b =>
      decide (¬ possible a b s)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_one : checkedMinimum 1 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_two : checkedMinimum 2 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_three : checkedMinimum 3 97 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_four : checkedMinimum 4 162 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_five : checkedMinimum 5 242 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_six : checkedMinimum 6 336 = true := by decide +kernel

private theorem smallMinimum_of_check {a b c : ℤ} {s H D : ℕ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c = s) (he : 40 ^ 11 * s ^ 29 < (H + 1) ^ 11)
    (hD : 10*s + 2*s^2 ≤ D) (hsD : s ≤ D) (hSq : 4*s*H ≤ (D-s)^2)
    (ht : checkedMinimum s D = true) : AvoidsThree a b (-c) 11 := by
  by_contra hno
  have hp := possible_of_not_avoids ha hab hc hn hg hno
  have hh := coefficient_height_of_not_avoids_eleven ha hab hc hn hg hno
  rw [hs] at hh
  have he' : (40 : ℤ) ^ 11 * (s : ℤ) ^ 29 < ((H : ℤ) + 1) ^ 11 := by exact_mod_cast he
  have hm : max b c ≤ (H : ℤ) := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (show (0 : ℤ) ≤ ↑H + 1 by positivity)
      (show (H : ℤ) + 1 ≤ max b c by omega) 11
    omega
  have h₁ := (Bool.and_eq_true_iff.mp ht).1
  have h₂ := (Bool.and_eq_true_iff.mp ht).2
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
    have hz := of_decide_eq_true (checkRange_sound (checkRange_sound h₂ hab') hbnd')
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
    have hg' : (b-c).natAbs < D+1 := by
      have heq := Int.natCast_natAbs (b-c)
      omega
    have hchecked := Bool.and_eq_true_iff.mp (checkRange_sound h₁ hg')
    have hd' : checkedGap s (b-c) := by
      by_cases h : 0 ≤ b-c
      · simpa [Int.natCast_natAbs, abs_of_nonneg h] using hchecked.1
      · simpa [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h)] using hchecked.2
    apply checkedGap_sound (b := b.toNat) (c := c) (s := s) (by omega)
    · simpa [eb, ← hs] using hp
    · simpa [eb] using hd'


/-- A primitive non-Rado equation `ax + by = cz` with minimum coefficient at
most six admits an avoiding eleven-colouring, regardless of coefficient height. -/
theorem avoidsThree_eleven_of_min_le_six {a b c : ℤ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c ≤ 6) : AvoidsThree a b (-c) 11 := by
  have hcases : min a c = 1 ∨ min a c = 2 ∨ min a c = 3 ∨
      min a c = 4 ∨ min a c = 5 ∨ min a c = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact smallMinimum_of_check (H := 40) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) checked_one
  · exact smallMinimum_of_check (H := 248) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) checked_two
  · exact smallMinimum_of_check (H := 724) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) checked_three
  · exact smallMinimum_of_check (H := 1546) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) checked_four
  · exact smallMinimum_of_check (H := 2784) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) checked_five
  · exact smallMinimum_of_check (H := 4503) ha hab hc hn hg h
      (by decide) (by decide) (by decide) (by decide) checked_six

theorem minColours_le_eleven_of_min_le_six {a b c : ℤ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hs : min a c ≤ 6) : minColours ![a,b,-c] ≤ 11 :=
  minColours_le_of_avoids ((avoidsColoring_iff_avoidsThree ..).mpr
    (avoidsThree_eleven_of_min_le_six ha hab hc hn hg hs))

end TruthMines.RadoBoundedness
