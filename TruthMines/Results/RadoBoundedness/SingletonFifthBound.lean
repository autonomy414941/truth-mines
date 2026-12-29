module

public import TruthMines.Results.RadoBoundedness.SingletonFifthDivisibility
public import TruthMines.Results.RadoBoundedness.CoprimePairMinimum
public import TruthMines.Results.RadoBoundedness.SingletonFifthArch

/-!
# Eleven colours under a three-quarter bound at singleton primes

The shared-prime factors contradict the real bounds for an ordered mixed-sign
equation. The conclusions hold for any signs and for every permutation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

open SingletonPrimeFactors

private theorem shared_witness {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1) (h : ¬ a.natAbs.Coprime b.natAbs) :
    ∃ p : ℕ, p.Prime ∧ vp p a ≠ 0 ∧ vp p b ≠ 0 ∧ vp p c = 0 := by
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have h0 (x : ℤ) (hx : x ≠ 0) (hd : p ∣ x.natAbs) : vp p x ≠ 0 := by
    have hpos := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx) (k := 1)).mp (by simpa using hd)
    unfold vp; omega
  refine ⟨p,hp,h0 _ hn.h₁ ha,h0 _ hn.h₂ hb,Nat.factorization_eq_zero_of_not_dvd ?_⟩
  intro hc
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc)

private theorem singleton_witness {a b c : ℤ} (h : ¬ CubefreeSingletons a b c) :
    ∃ p : ℕ, p.Prime ∧ support p a b c = 1 := by
  by_contra! hw
  apply h
  intro p hp
  have H := hw p hp
  unfold support at H
  constructor
  · intro x y
    by_cases z : vp p a = 0
    · omega
    · simp [x,y,z] at H
  constructor
  · intro x y
    by_cases z : vp p b = 0
    · omega
    · simp [x,y,z] at H
  · intro x y
    by_cases z : vp p c = 0
    · omega
    · simp [x,y,z] at H

private theorem coprime_floor {u v w : ℤ} (hn : NonRadoThree u v w)
    (hno : ¬ AvoidsThree u v w 11) (hcop : v.natAbs.Coprime w.natAbs) (hu : 1 < u.natAbs) :
    2*(u.natAbs^3*(v.natAbs*w.natAbs)^5) ≤
      ((u+v).natAbs*(u+w).natAbs)^3*(u+v+w).natAbs^5 := by
  have hp := Nat.minFac_prime (show u.natAbs ≠ 1 by omega)
  have hd := prime_mul_coprime_pair_dvd_of_not_avoids_11 hn hcop hno hp
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.minFac_dvd u.natAbs) _) _)
  have h1 := Int.natAbs_pos.mpr hn.h₁₂
  have h2 := Int.natAbs_pos.mpr hn.h₁₃
  have h3 := Int.natAbs_pos.mpr hn.h₁₂₃
  exact (Nat.mul_le_mul_right _ hp.two_le).trans (Nat.le_of_dvd (by positivity) hd)

private theorem bounds_incompatible {A P Q x y : ℕ} (hy : 0 < y) (h : x*y ≤ Q)
    (hh : A*Q ≤ P*y) (hbig : P < A*x) : False := by
  have H := (Nat.mul_le_mul_left A h).trans hh
  rw [← Nat.mul_assoc] at H
  exact (not_le.mpr hbig) ((Nat.mul_le_mul_right_iff hy).mp H)

/-- The two real bounds reduce eleven-colour avoidance to integer inequalities
at two or three distinct shared primes, respectively. -/
theorem avoidsThree_of_compact_and_cusp {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hg : Nat.gcd (a.natAbs.gcd b.natAbs) (-c).natAbs = 1)
    (compact : ¬ AvoidsThree a b (-c) 11 → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      support p a b (-c) = 2 → support q a b (-c) = 2 →
      60*(a.natAbs*b.natAbs*(-c).natAbs)^4 ≤
        ((a+b).natAbs*(a+ -c).natAbs*(b+ -c).natAbs*(a+b+ -c).natAbs)^3)
    (cusp : ¬ AvoidsThree a b (-c) 11 → ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ≠ q → p ≠ r → q ≠ r → support p a b (-c) = 2 → support q a b (-c) = 2 →
      support r a b (-c) = 2 → vp q a ≠ 0 → vp r a ≠ 0 → 7 ≤ a.natAbs →
      1245351*(a.natAbs*b.natAbs*(-c).natAbs)^12 <
        a.natAbs^2 * (((a+b).natAbs*(a + -c).natAbs*(b + -c).natAbs)^9 * (a+b + -c).natAbs^7)) :
    AvoidsThree a b (-c) 11 := by
  by_contra hno
  have hlarge : 6 < min a c := by
    by_contra! h
    exact hno (avoidsThree_11_of_min_le_six ha hab hc hn (by simpa using hg) h)
  have ha7 : 7 ≤ a.natAbs := by omega
  have hb1 : 1 < b.natAbs := by omega
  have hc1 : 1 < (-c).natAbs := by omega
  have htop : ¬ LargestCoprimePair a b (-c) :=
    fun h => hno (avoidsThree_11_of_largest_coprime_pair ha hab hc hn h)
  have hnBC : ¬ b.natAbs.Coprime (-c).natAbs := fun h => htop (.inl ⟨h,by omega⟩)
  have hgBC : Nat.gcd (b.natAbs.gcd (-c).natAbs) a.natAbs = 1 := by
    simpa only [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
  have hgAC : Nat.gcd (a.natAbs.gcd (-c).natAbs) b.natAbs = 1 := by
    simpa only [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using hg
  obtain ⟨p,hp,pb,pc,pa⟩ := shared_witness (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn)) hgBC hnBC
  have sp : support p a b (-c) = 2 := by simp [support, pa,pb,pc]
  have abWitness := shared_witness hn hg
  have acWitness := shared_witness (nonRadoThree_swap₂₃ hn) hgAC
  have hapos : 0 < a.natAbs := Int.natAbs_pos.mpr hn.h₁
  have hbpos : 0 < b.natAbs := Int.natAbs_pos.mpr hn.h₂
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr (by omega)
  rcases singleton_fifth_arch ha hab hc hn hno with hcompact | ⟨hshared,hac,habb⟩
  · have hother : ∃ q, q.Prime ∧ p ≠ q ∧ support q a b (-c) = 2 := by
      by_cases ht : a.natAbs.Coprime b.natAbs
      · have hnAC : ¬ a.natAbs.Coprime (-c).natAbs := by
          intro h
          rcases le_total b.natAbs (-c).natAbs with H | H
          · exact htop (.inr (.inl ⟨h,H.trans (le_max_right _ _)⟩))
          · exact htop (.inr (.inr ⟨ht,H.trans (le_max_right _ _)⟩))
        obtain ⟨q,hq,qa,qc,qb⟩ := acWitness hnAC
        exact ⟨q,hq,fun he => by subst q; contradiction,by simp [support,qa,qc,qb]⟩
      · obtain ⟨q,hq,qa,qb,qc⟩ := abWitness ht
        exact ⟨q,hq,fun he => by subst q; contradiction,by simp [support,qa,qb,qc]⟩
    obtain ⟨q,hq,hpq,sq⟩ := hother
    have hd := compact hno p q hp hq hpq sp sq
    simp only [Int.natAbs_neg, ← sub_eq_add_neg] at hd
    have hbad := hd.trans hcompact
    have hz : 0 < (a.natAbs*b.natAbs*c.natAbs)^4 := by positivity
    exact (by decide : ¬ 60 ≤ 59) ((Nat.mul_le_mul_right_iff hz).mp hbad)
  · have ha49 : 49 ≤ a.natAbs^2 := Nat.pow_le_pow_left ha7 2
    by_cases Hac : a.natAbs.Coprime (-c).natAbs
    · have hd := coprime_floor (nonRadoThree_swap₁₂ hn) (fun h => hno (avoidsThree_swap₁₂ h))
        Hac hb1
      simp only [Int.natAbs_neg, add_comm b a, ← sub_eq_add_neg] at hd
      exact bounds_incompatible (A := a.natAbs^2) (P := 90) (by positivity) hd
        (by simpa only [Nat.mul_assoc] using hac) (by omega)
    by_cases Hab : a.natAbs.Coprime b.natAbs
    · have hd := coprime_floor (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn))
        (fun h => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ h))) Hab hc1
      rw [show -c+a=a-c by ring,show -c+b=b-c by ring,show a-c+b=a+b-c by ring] at hd
      simp only [Int.natAbs_neg] at hd
      exact bounds_incompatible (A := a.natAbs^2) (P := 90) (by positivity) hd
        (by simpa only [Nat.mul_assoc] using habb) (by omega)
    obtain ⟨q,hq,qa,qb,qc⟩ := abWitness Hab
    obtain ⟨r,hr,ra,rc,rb⟩ := acWitness Hac
    have sq : support q a b (-c) = 2 := by simp [support,qa,qb,qc]
    have sr : support r a b (-c) = 2 := by simp [support,ra,rb,rc]
    have hd := cusp hno p q r hp hq hr
      (by intro h; subst q; contradiction) (by intro h; subst r; contradiction)
      (by intro h; subst r; contradiction) sp sq sr qa ra ha7
    simp only [Int.natAbs_neg, ← sub_eq_add_neg] at hd
    exact (not_le.mpr hd) (by simpa only [Nat.mul_assoc] using hshared)

private theorem ordered {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hg : Nat.gcd (a.natAbs.gcd b.natAbs) (-c).natAbs = 1)
    (hs : SingletonThreeQuarters a b (-c)) : AvoidsThree a b (-c) 11 := by
  apply avoidsThree_of_compact_and_cusp ha hab hc hn hg
  · intro hno p q hp hq hpq sp sq
    have hlarge : 6 < min a c := by
      by_contra! h
      exact hno (avoidsThree_11_of_min_le_six ha hab hc hn (by simpa using hg) h)
    have hnCube : ¬ CubefreeSingletons a b (-c) := fun hh => (not_le.mpr hlarge)
      (minimum_le_six_of_cubefree_singletons ha hab hc hn (by simpa using hg) hh hno)
    obtain ⟨r,hr,sr⟩ := singleton_witness hnCube
    exact two_shared_singleton_bound hn hg hno hs hp hq hr hpq sp sq sr
  · intro hno p q r hp hq hr hpq hpr hqr sp sq sr _ _ ha7
    have hd := three_shared_bound hn hg hno hs hp hq hr hpq hpr hqr sp sq sr
    have h1 := Int.natAbs_pos.mpr hn.h₁
    have h2 := Int.natAbs_pos.mpr hn.h₂
    have h3 := Int.natAbs_pos.mpr hn.h₃
    have W := Nat.mul_le_mul (Nat.pow_le_pow_left ha7 2) hd
    have Z : 0 < (a.natAbs*b.natAbs*(-c).natAbs)^12 := by positivity
    have V := Nat.mul_lt_mul_of_pos_right (by decide : 1245351 < 7^2*27000) Z
    exact lt_of_lt_of_le (by simpa only [Nat.mul_assoc] using V) W

private def slopeCondition (a b c : ℤ) : Prop :=
  Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1 ∧ SingletonThreeQuarters a b c

private theorem slope_left {a b c : ℤ} (h : slopeCondition a b c) : slopeCondition b a c :=
  ⟨by simpa only [Nat.gcd_comm b.natAbs a.natAbs] using h.1, slope_swap_left h.2⟩

private theorem slope_right {a b c : ℤ} (h : slopeCondition a b c) : slopeCondition a c b :=
  ⟨by simpa only [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm] using h.1, slope_swap_right h.2⟩

private theorem slope_neg {a b c : ℤ} (h : slopeCondition a b c) : slopeCondition (-a) (-b) (-c) := by
  simpa only [slopeCondition, Int.natAbs_neg, SingletonThreeQuarters, ← neg_add, vp_neg] using h

/-- Coordinate permutations and sign reversal reduce an invariant sufficient condition
to ordered mixed-sign equations. -/
theorem avoidsThree_of_ordered_condition {P : ℤ → ℤ → ℤ → Prop}
    (left : ∀ {x y z}, P x y z → P y x z)
    (right : ∀ {x y z}, P x y z → P x z y)
    (neg : ∀ {x y z}, P x y z → P (-x) (-y) (-z))
    (ordered_case : ∀ {x y z : ℤ}, 0 < x → x ≤ y → 0 < z → NonRadoThree x y (-z) →
      P x y (-z) → AvoidsThree x y (-z) 11) {a b c : ℤ} (hn : NonRadoThree a b c) (hs : P a b c) :
    AvoidsThree a b c 11 := by
  have positive_ordered {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
      (hn : NonRadoThree a b c) (hs : P a b c) : AvoidsThree a b c 11 := by
    rcases le_total a b with hab | hba
    · simpa using ordered_case (z := -c) ha hab (by omega) (by simpa using hn)
        (by simpa using hs)
    · apply avoidsThree_swap₁₂
      have h' := left hs
      simpa using ordered_case (z := -c) hb hba (by omega) (by simpa using nonRadoThree_swap₁₂ hn)
        (by simpa using h')
  have base {x y z : ℤ} (hx : 0 < x) (hN : NonRadoThree x y z) (hC : P x y z) :
      AvoidsThree x y z 11 := by
    rcases lt_or_gt_of_ne hN.h₂ with hy | hy <;> rcases lt_or_gt_of_ne hN.h₃ with hz | hz
    · apply avoidsThree_neg
      apply avoidsThree_swap₁₃
      apply positive_ordered (by omega) (by omega) (by omega)
      · exact nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ (nonRadoThree_neg hN)))
      · exact left (right (left (neg hC)))
    · exact avoidsThree_swap₂₃ (positive_ordered hx hz hy (nonRadoThree_swap₂₃ hN) (right hC))
    · exact positive_ordered hx hy hz hN hC
    · exact avoidsThree_mono (by decide : 1 ≤ 11) (avoidsThree_of_pos hx hy hz)
  rcases lt_or_gt_of_ne hn.h₁ with ha | ha
  · exact avoidsThree_neg (base (neg_pos.mpr ha) (nonRadoThree_neg hn) (neg hs))
  · exact base ha hn hs

/-- Eleven colours suffice under the three-quarter bound on all singleton prime powers. -/
theorem minColours_le_11_of_singleton_three_quarters (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hs : SingletonThreeQuarters (a 0) (a 1) (a 2)) : minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree (avoidsThree_of_ordered_condition (P := slopeCondition) (a := a 0) (b := a 1) (c := a 2) slope_left slope_right slope_neg
    (fun h1 h2 h3 hN h => ordered h1 h2 h3 hN h.1 h.2) (nonRadoThree_of_not_radoCondition hn) ⟨hg,hs⟩))

/-- Eleven colours suffice when every prime dividing only one coefficient occurs
to exponent at most five. Shared prime exponents are unrestricted. -/
theorem minColours_le_11_of_sixth_power_free_singletons (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hs : ∀ p : ℕ, p.Prime →
      (vp p (a 1) = 0 → vp p (a 2) = 0 → vp p (a 0) ≤ 5) ∧
      (vp p (a 0) = 0 → vp p (a 2) = 0 → vp p (a 1) ≤ 5) ∧
      (vp p (a 0) = 0 → vp p (a 1) = 0 → vp p (a 2) ≤ 5)) : minColours a ≤ 11 := by
  by_contra hno
  apply hno
  apply minColours_le_11_of_singleton_three_quarters a hn hg
  apply singleton_three_quarters_of_fifth (nonRadoThree_of_not_radoCondition hn) _ hs
  exact fun h => hno (minColours_le_of_avoids (avoidsColoring_of_avoidsThree h))

end TruthMines.RadoBoundedness
