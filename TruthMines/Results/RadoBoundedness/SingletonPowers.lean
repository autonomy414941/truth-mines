module

public import TruthMines.Results.RadoBoundedness.PairDivisibility

/-!
# Singleton prime powers in an eleven-colour obstruction

A prime that divides just one coefficient is a singleton prime for the triple.
When all singleton prime powers have exponent at most two, the local
eleven-colour criteria force a divisibility of degree twelve by degree ten.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- Every prime dividing exactly one of the three coefficients occurs there
to exponent at most two. -/
def CubefreeSingletons (a b c : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (vp p b = 0 → vp p c = 0 → vp p a ≤ 2) ∧
    (vp p a = 0 → vp p c = 0 → vp p b ≤ 2) ∧
    (vp p a = 0 → vp p b = 0 → vp p c ≤ 2)

private def coveredAt (p e : ℕ) (a b c : ℤ) : Prop :=
  vp p a + vp p b + vp p c ≤ vp p (a+b) + vp p (a+c) + vp p (b+c) + e

private def valBudget (p e : ℕ) (a b c : ℤ) : Prop :=
  4 * (vp p a + vp p b + vp p c) ≤
    3 * (vp p (a+b) + vp p (a+c) + vp p (b+c)) + vp p (a+b+c) + 4*e

private theorem sorted_val_budget {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a = 0) (hbc : vp p b ≤ vp p c)
    (hsmall : vp p b = 0 → vp p c ≤ 2 ∨ coveredAt p e a b c) : valBudget p e a b c := by
  unfold valBudget
  by_cases hb : vp p b = 0
  · by_cases hc : vp p c = 0
    · omega
    have hsum : 5 * vp p c < 8 * vp p (a + b) := by
      by_contra! hn
      exact hno (avoidsThree_of_one_pos_vp hp (by decide)
        hNR.h₁ hNR.h₂ hNR.h₃ hNR.h₁₂ ha hb (by omega) hn)
    have ht := min_le_vp_add hp hNR.h₁₂ hNR.h₃ hNR.h₁₂₃
    have h1 := vp_add_eq_left hp hNR.h₁ hNR.h₃ (show vp p a < vp p c by omega)
    have h2 := vp_add_eq_left hp hNR.h₂ hNR.h₃ (show vp p b < vp p c by omega)
    rcases hsmall hb with h | h
    · omega
    · unfold coveredAt at h
      omega
  · by_cases he : vp p b = vp p c
    · have hsum : 8 * vp p b < 3 * vp p (b + c) := by
        by_contra! hn
        exact hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃
          (avoidsThree_of_two_equal_vp hp (by decide)
            hNR.h₂ hNR.h₃ hNR.h₁ hNR.h₂₃ ha (by omega) he hn)))
      omega
    · exact (hno (avoidsThree_mono (by decide : 4 ≤ 11)
        (avoidsThree_of_distinct_vp hp hNR.h₁ hNR.h₂ hNR.h₃ ha
          (by omega) (by omega)))).elim

private theorem val_budget {a b c : ℤ} {p e : ℕ} (hp : p.Prime)
    (hNR : NonRadoThree a b c)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hsmall : CubefreeSingletons a b c ∨ coveredAt p e a b c) :
    valBudget p e a b c := by
  have hlow : vp p a = 0 ∨ vp p b = 0 ∨ vp p c = 0 := by
    by_contra! hn
    have dvd_of_pos {x : ℤ} (hx : x ≠ 0) (hv : vp p x ≠ 0) : p ∣ x.natAbs := by
      have h : p ^ 1 ∣ x.natAbs := (hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr hx)).mpr (show 1 ≤ vp p x by omega)
      simpa using h
    have hd := Nat.dvd_gcd (Nat.dvd_gcd (dvd_of_pos hNR.h₁ hn.1)
      (dvd_of_pos hNR.h₂ hn.2.1)) (dvd_of_pos hNR.h₃ hn.2.2)
    exact hp.not_dvd_one (hgcd ▸ hd)
  obtain ⟨hsa, hsb, hsc⟩ :
      (vp p b = 0 → vp p c = 0 → vp p a ≤ 2 ∨ coveredAt p e a b c) ∧
      (vp p a = 0 → vp p c = 0 → vp p b ≤ 2 ∨ coveredAt p e a b c) ∧
      (vp p a = 0 → vp p b = 0 → vp p c ≤ 2 ∨ coveredAt p e a b c) := by
    rcases hsmall with h | h
    · obtain ⟨h1,h2,h3⟩ := h p hp
      exact ⟨fun x y => .inl (h1 x y), fun x y => .inl (h2 x y), fun x y => .inl (h3 x y)⟩
    · exact ⟨fun _ _ => .inr h, fun _ _ => .inr h, fun _ _ => .inr h⟩
  have unit {x y z : ℤ} (hnr : NonRadoThree x y z) (hn : ¬ AvoidsThree x y z 11)
      (hx : vp p x = 0) (hy : vp p z = 0 → vp p y ≤ 2 ∨ coveredAt p e x y z)
      (hz : vp p y = 0 → vp p z ≤ 2 ∨ coveredAt p e x y z) :
      valBudget p e x y z := by
    rcases le_total (vp p y) (vp p z) with h | h
    · exact sorted_val_budget hp hnr hn hx h hz
    · have hh := sorted_val_budget hp (nonRadoThree_swap₂₃ hnr)
        (fun h => hn (avoidsThree_swap₂₃ h)) hx h (by simpa only [coveredAt, add_comm, add_left_comm, add_assoc] using hy)
      simpa only [valBudget, add_comm, add_left_comm, add_assoc] using hh
  rcases hlow with ha | hb | hc
  · exact unit hNR hno ha (hsb ha) (hsc ha)
  · have h := unit (nonRadoThree_swap₁₂ hNR) (fun h => hno (avoidsThree_swap₁₂ h))
      hb (by simpa only [coveredAt, add_comm, add_left_comm, add_assoc] using hsa hb)
      (fun ha => by simpa only [coveredAt, add_comm, add_left_comm, add_assoc] using hsc ha hb)
    simpa only [valBudget, add_comm, add_left_comm, add_assoc] using h
  · have h := unit (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hNR))
      (fun h => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ h)))
      hc (fun hb => by simpa only [coveredAt, add_comm, add_left_comm, add_assoc] using hsa hb hc)
      (fun ha => by simpa only [coveredAt, add_comm, add_left_comm, add_assoc] using hsb ha hc)
    simpa only [valBudget, add_comm, add_left_comm, add_assoc] using h

/-- Failure of an eleven-colouring under the cubefree singleton assumption
forces the fourth power of the coefficient product to divide the product
of the cubed pair sums and the total sum, in absolute value. -/
theorem cubefree_singleton_dvd_of_not_avoids_11 {a b c : ℤ}
    (hNR : NonRadoThree a b c)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hsmall : CubefreeSingletons a b c) (hno : ¬ AvoidsThree a b c 11) :
    (a.natAbs * b.natAbs * c.natAbs)^4 ∣
      ((a+b).natAbs * (a+c).natAbs * (b+c).natAbs)^3 * (a+b+c).natAbs := by
  have ha := Int.natAbs_pos.mpr hNR.h₁
  have hb := Int.natAbs_pos.mpr hNR.h₂
  have hc := Int.natAbs_pos.mpr hNR.h₃
  have hab := Int.natAbs_pos.mpr hNR.h₁₂
  have hac := Int.natAbs_pos.mpr hNR.h₁₃
  have hbc := Int.natAbs_pos.mpr hNR.h₂₃
  have ht := Int.natAbs_pos.mpr hNR.h₁₂₃
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have h := val_budget (e := 0) hp hNR hgcd hno (.inl hsmall)
    simpa (disch := positivity) [valBudget, Nat.factorization_mul, Nat.factorization_pow, vp, Nat.mul_add] using h
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- If `E` clears the denominator of the pair-sum product divided by the
coefficient product, the fourth power of `E` clears the degree-ten obstruction. -/
theorem pair_sum_denominator_dvd_of_not_avoids_11 {a b c : ℤ} {E : ℕ}
    (hNR : NonRadoThree a b c)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hE : 0 < E) (hno : ¬ AvoidsThree a b c 11)
    (hcover : a.natAbs * b.natAbs * c.natAbs ∣
      (a+b).natAbs * (a+c).natAbs * (b+c).natAbs * E) :
    (a.natAbs * b.natAbs * c.natAbs)^4 ∣
      ((a+b).natAbs * (a+c).natAbs * (b+c).natAbs)^3 * (a+b+c).natAbs * E^4 := by
  have ha := Int.natAbs_pos.mpr hNR.h₁
  have hb := Int.natAbs_pos.mpr hNR.h₂
  have hc := Int.natAbs_pos.mpr hNR.h₃
  have hab := Int.natAbs_pos.mpr hNR.h₁₂
  have hac := Int.natAbs_pos.mpr hNR.h₁₃
  have hbc := Int.natAbs_pos.mpr hNR.h₂₃
  have ht := Int.natAbs_pos.mpr hNR.h₁₂₃
  have hlocal := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hcover
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have hcov : coveredAt p (E.factorization p) a b c := by
      simpa (disch := positivity) [coveredAt, vp, Nat.factorization_mul] using hlocal p
    have h := val_budget hp hNR hgcd hno (.inr hcov)
    simpa (disch := positivity) [valBudget, vp, Nat.factorization_pow, Nat.factorization_mul,
      Nat.mul_add] using h
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end TruthMines.RadoBoundedness
