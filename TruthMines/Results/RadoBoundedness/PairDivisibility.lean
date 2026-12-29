module

public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Pair divisibility for eleven colours

If a primitive triple has no avoiding eleven-colouring, the product of any
two coefficient magnitudes is constrained by their sum and the total sum.
-/

@[expose] public section

namespace TruthMines.RadoBoundedness

private theorem singleton_prime_bounds {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a = 0) (hb : vp p b = 0) (he : e ≤ 1) (hec : e ≤ vp p c) :
    5 * vp p c + e ≤ 8 * vp p (a + b) ∧ 5 * vp p c + e ≤ 8 * vp p (a + b + c) := by
  by_cases hc : vp p c = 0
  · omega
  have hs : 5 * vp p c < 8 * vp p (a + b) := by
    by_contra! hle
    exact hno (avoidsThree_of_one_pos_vp hp (by decide)
      hNR.h₁ hNR.h₂ hNR.h₃ hNR.h₁₂ ha hb (by omega) hle)
  have ht := min_le_vp_add hp hNR.h₁₂ hNR.h₃ hNR.h₁₂₃
  omega

/-- A prime dividing two coefficients in an eleven-colour obstruction divides them
to the same order, and divides their sum to more than eight thirds of that order. -/
theorem shared_valuation_bounds_of_not_avoids_11 {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a ≠ 0) (hb : vp p b ≠ 0) (hc : vp p c = 0) :
    vp p a = vp p b ∧ 8 * vp p a < 3 * vp p (a + b) := by
  have heq : vp p a = vp p b := by
    rcases lt_trichotomy (vp p a) (vp p b) with h | h | h
    · exact (hno (avoidsThree_swap₁₃ (avoidsThree_swap₂₃ (avoidsThree_mono
        (by decide : 4 ≤ 11) (avoidsThree_of_distinct_vp hp hNR.h₃ hNR.h₁ hNR.h₂
          hc (by omega) h))))).elim
    · exact h
    · exact (hno (avoidsThree_swap₁₃ (avoidsThree_mono (by decide : 4 ≤ 11)
        (avoidsThree_of_distinct_vp hp hNR.h₃ hNR.h₂ hNR.h₁ hc (by omega) h)))).elim
  have hs : 8 * vp p a < 3 * vp p (a + b) := by
    by_contra! hle
    exact hno (avoidsThree_of_two_equal_vp hp (by decide) hNR.h₁ hNR.h₂ hNR.h₃
      hNR.h₁₂ hc (by omega) heq hle)
  exact ⟨heq, hs⟩

private theorem valuation_bound_of_first_unit {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11) (ha : vp p a = 0) :
    20 * vp p b ≤ 20 * vp p c + 32 * vp p (a + b + c) := by
  by_cases hbc : vp p b ≤ vp p c
  · omega
  by_cases hc : vp p c = 0
  · have h := (singleton_prime_bounds hp (nonRadoThree_swap₂₃ hNR)
      (fun h => hno (avoidsThree_swap₂₃ h)) ha hc (e := 0) (by decide) (Nat.zero_le _)).2
    rw [show a + c + b = a + b + c by ring] at h
    omega
  · exact (hno (avoidsThree_swap₂₃ (avoidsThree_mono (by decide : 4 ≤ 11)
      (avoidsThree_of_distinct_vp hp hNR.h₁ hNR.h₃ hNR.h₂ ha
        (by omega) (by omega))))).elim

private theorem pair_valuation_bound {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) :
    20 * (vp p a + vp p b) ≤ 20 * vp p c + 32 * vp p (a + b + c) + 15 * vp p (a + b) := by
  by_cases ha : vp p a = 0
  · have := valuation_bound_of_first_unit hp hNR hno ha
    omega
  by_cases hb : vp p b = 0
  · have h := valuation_bound_of_first_unit hp (nonRadoThree_swap₁₂ hNR)
      (fun h => hno (avoidsThree_swap₁₂ h)) hb
    rw [add_comm b a] at h
    omega
  have dvd_of_pos {x : ℤ} (hx : x ≠ 0) (hv : vp p x ≠ 0) : p ∣ x.natAbs := by
    have h : p ^ 1 ∣ x.natAbs := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mpr
      (show 1 ≤ vp p x by omega)
    simpa using h
  have hc : vp p c = 0 := by
    by_contra hc
    have hd := Nat.dvd_gcd (Nat.dvd_gcd (dvd_of_pos hNR.h₁ ha) (dvd_of_pos hNR.h₂ hb))
      (dvd_of_pos hNR.h₃ hc)
    exact hp.not_dvd_one (hgcd ▸ hd)
  obtain ⟨heq, hs⟩ := shared_valuation_bounds_of_not_avoids_11 hp hNR hno ha hb hc
  omega

/-- The pair-product divisibility forced by failure of an eleven-colouring. -/
theorem pair_dvd_of_not_avoids_11 {a b c : ℤ} (hNR : NonRadoThree a b c)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) :
    (a.natAbs * b.natAbs) ^ 20 ∣ c.natAbs ^ 20 * (a + b + c).natAbs ^ 32 *
      (a + b).natAbs ^ 15 := by
  have ha := Int.natAbs_pos.mpr hNR.h₁
  have hb := Int.natAbs_pos.mpr hNR.h₂
  have hc := Int.natAbs_pos.mpr hNR.h₃
  have hab := Int.natAbs_pos.mpr hNR.h₁₂
  have ht := Int.natAbs_pos.mpr hNR.h₁₂₃
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have h := pair_valuation_bound hp hNR hgcd hno
    simpa (disch := positivity) [Nat.factorization_mul, Nat.factorization_pow, vp, Nat.mul_add] using h
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem coprime_pair_unit_bound {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11) (hc : vp p c = 0)
    (he : e ≤ 1) (hes : e ≤ vp p a + vp p b + vp p c) :
    e + (3 * vp p a + 5 * (vp p b + vp p c)) ≤
      3 * (vp p (a + b) + vp p (a + c)) + 5 * vp p (a + b + c) := by
  by_cases hb : vp p b = 0
  · have h := (singleton_prime_bounds hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hNR))
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) hb hc he (by omega)).2
    rw [show b + c + a = a + b + c by ring] at h
    omega
  by_cases ha : vp p a = 0
  · obtain ⟨hs, ht⟩ := singleton_prime_bounds hp (nonRadoThree_swap₂₃ hNR)
      (fun h => hno (avoidsThree_swap₂₃ h)) ha hc he (by omega)
    rw [show a + c + b = a + b + c by ring] at ht
    omega
  obtain ⟨heq, hs⟩ := shared_valuation_bounds_of_not_avoids_11 hp hNR hno ha hb hc
  omega

/-- The tenth power of the pair gcd accounts for all primes shared by the
second and third coefficients in the degree-thirteen pair estimate. -/
theorem pair_gcd_dvd_of_not_avoids_11 {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs = 1) (hno : ¬AvoidsThree a b c 11) :
    a.natAbs^3 * (b.natAbs*c.natAbs)^5 ∣
      (b.natAbs.gcd c.natAbs)^10 * (((a+b).natAbs*(a+c).natAbs)^3 * (a+b+c).natAbs^5) := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  have hgb := Nat.gcd_pos_of_pos_left c.natAbs hb
  have hga := Nat.gcd_pos_of_pos_left b.natAbs ha
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have H : 3*vp p a + 5*(vp p b+vp p c) ≤ 10*min (vp p b) (vp p c) +
        (3*(vp p (a+b)+vp p (a+c)) + 5*vp p (a+b+c)) := by
      by_cases hc0 : vp p c = 0
      · have := coprime_pair_unit_bound (e := 0) hp hn hno hc0 (by decide) (Nat.zero_le _)
        omega
      by_cases hb0 : vp p b = 0
      · have H := coprime_pair_unit_bound (e := 0) hp (nonRadoThree_swap₂₃ hn)
          (fun h => hno (avoidsThree_swap₂₃ h)) hb0 (by decide) (Nat.zero_le _)
        rw [show a+c+b = a+b+c by ring] at H
        omega
      have low := congrArg (fun k : ℕ => k.factorization p) hg
      simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
      have ha0 : vp p a = 0 := by unfold vp at *; omega
      have balance := (shared_valuation_bounds_of_not_avoids_11 hp
        (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) hb0 hc0 ha0).1
      omega
    simpa (disch := positivity) [vp,Nat.factorization_gcd,Finsupp.inf_apply,
      Nat.factorization_mul,Nat.factorization_pow,Nat.mul_add] using H
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem coprime_pair_dvd_with_bonus {a b c : ℤ} {d : ℕ}
    (hNR : NonRadoThree a b c) (hcop : b.natAbs.Coprime c.natAbs)
    (hno : ¬ AvoidsThree a b c 11) (hd : d ∣ a.natAbs * b.natAbs * c.natAbs)
    (hexp : ∀ p, d.factorization p ≤ 1) :
    d * (a.natAbs ^ 3 * (b.natAbs * c.natAbs) ^ 5) ∣
      ((a + b).natAbs * (a + c).natAbs) ^ 3 * (a + b + c).natAbs ^ 5 := by
  have ha := Int.natAbs_pos.mpr hNR.h₁
  have hb := Int.natAbs_pos.mpr hNR.h₂
  have hc := Int.natAbs_pos.mpr hNR.h₃
  have hab := Int.natAbs_pos.mpr hNR.h₁₂
  have hac := Int.natAbs_pos.mpr hNR.h₁₃
  have ht := Int.natAbs_pos.mpr hNR.h₁₂₃
  have hd0 := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hval := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have hes : d.factorization p ≤ vp p a + vp p b + vp p c := by
      simpa (disch := positivity) [vp, Nat.factorization_mul] using hval p
    have h : d.factorization p + (3 * vp p a + 5 * (vp p b + vp p c)) ≤
        3 * (vp p (a + b) + vp p (a + c)) + 5 * vp p (a + b + c) := by
      by_cases hc0 : vp p c = 0
      · exact coprime_pair_unit_bound hp hNR hno hc0 (hexp p) hes
      · have hb0 : vp p b = 0 := by
          have hcdiv := (hp.pow_dvd_iff_le_factorization
            (Int.natAbs_ne_zero.mpr hNR.h₃)).mpr (show 1 ≤ vp p c by omega)
          have hbdiv : ¬ p ∣ b.natAbs := fun h =>
            hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h (by simpa using hcdiv))
          exact Nat.factorization_eq_zero_of_not_dvd hbdiv
        have hu := coprime_pair_unit_bound hp (nonRadoThree_swap₂₃ hNR)
          (fun h => hno (avoidsThree_swap₂₃ h)) hb0 (hexp p) (by omega)
        simpa only [add_comm, add_left_comm, add_assoc] using hu
    simpa (disch := positivity) [Nat.factorization_mul, Nat.factorization_pow, vp, Nat.mul_add] using h
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- If the second and third coefficients are coprime, an eleven-colour
obstruction forces a degree-thirteen product to divide a degree-eleven product. -/
theorem coprime_pair_dvd_of_not_avoids_11 {a b c : ℤ} (hNR : NonRadoThree a b c)
    (hcop : b.natAbs.Coprime c.natAbs) (hno : ¬ AvoidsThree a b c 11) :
    a.natAbs ^ 3 * (b.natAbs * c.natAbs) ^ 5 ∣
      ((a + b).natAbs * (a + c).natAbs) ^ 3 * (a + b + c).natAbs ^ 5 := by
  simpa using coprime_pair_dvd_with_bonus (d := 1) hNR hcop hno (one_dvd _) (by simp)

/-- The local surplus gives one additional factor of any coefficient prime. -/
theorem prime_mul_coprime_pair_dvd_of_not_avoids_11 {a b c : ℤ} {p : ℕ}
    (hNR : NonRadoThree a b c) (hcop : b.natAbs.Coprime c.natAbs)
    (hno : ¬ AvoidsThree a b c 11) (hp : p.Prime) (hd : p ∣ a.natAbs * b.natAbs * c.natAbs) :
    p * (a.natAbs ^ 3 * (b.natAbs * c.natAbs) ^ 5) ∣
      ((a + b).natAbs * (a + c).natAbs) ^ 3 * (a + b + c).natAbs ^ 5 := by
  apply coprime_pair_dvd_with_bonus hNR hcop hno hd
  intro q
  by_cases h : p = q
  · subst q
    simp [hp.factorization]
  · simp [hp.factorization, Finsupp.single_eq_of_ne (Ne.symm h)]

end TruthMines.RadoBoundedness
