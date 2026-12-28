module

public import TruthMines.Results.RadoBoundedness.SmallMinimum
public import TruthMines.Results.RadoBoundedness.SingletonMinimum

/-!
# Eleven colours for primitive equations with restricted prime powers

The minimum-coefficient sieve applies to any sign pattern. It also closes the
case where every prime dividing just one coefficient occurs to exponent at
most two. Prime factors shared by two coefficients may occur to any exponent.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

private def covered (a b c : ℤ) : Prop :=
  Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 ∧
  (a.natAbs ≤ 6 ∨ b.natAbs ≤ 6 ∨ c.natAbs ≤ 6 ∨ CubefreeSingletons a b c ∨
    a.natAbs * b.natAbs * c.natAbs ∣ (a+b).natAbs * (a+c).natAbs * (b+c).natAbs)

private lemma covered_swap_left {a b c : ℤ} (h : covered a b c) : covered b a c := by
  rcases h with ⟨hg,h⟩
  refine ⟨by simpa only [Nat.gcd_comm a.natAbs b.natAbs] using hg, ?_⟩
  rcases h with h | h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr (.inl ?_)))
    intro p hp
    obtain ⟨x,y,z⟩ := h p hp
    exact ⟨y,x,fun u v => z v u⟩
  · exact .inr (.inr (.inr (.inr (by simpa only [add_comm b a, mul_comm,
      mul_left_comm, mul_assoc] using h))))

private lemma covered_swap_right {a b c : ℤ} (h : covered a b c) : covered a c b := by
  rcases h with ⟨hg,h⟩
  refine ⟨by simpa only [Nat.gcd_comm, Nat.gcd_left_comm, Nat.gcd_assoc] using hg, ?_⟩
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · refine .inr (.inr (.inr (.inl ?_)))
    intro p hp
    obtain ⟨x,y,z⟩ := h p hp
    exact ⟨fun u v => x v u,z,y⟩
  · exact .inr (.inr (.inr (.inr (by simpa only [add_comm c b, mul_comm,
      mul_left_comm, mul_assoc] using h))))

private lemma covered_neg {a b c : ℤ} (h : covered a b c) : covered (-a) (-b) (-c) := by
  simpa only [covered, CubefreeSingletons, vp_neg, ← neg_add, Int.natAbs_neg] using h

private theorem ordered {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (h : covered a b (-c)) : AvoidsThree a b (-c) 11 := by
  rcases h with ⟨hg, h⟩
  simp only [Int.natAbs_neg] at hg h
  by_contra hno
  apply hno
  apply avoidsThree_11_of_min_le_six ha hab hc hn hg
  by_contra! hbig
  rcases h with h | h | h | h | h
  · omega
  · omega
  · omega
  · exact (not_le_of_gt hbig) (minimum_le_six_of_cubefree_singletons ha hab hc hn hg h hno)
  · have hsq := minimum_sq_le_denominator_of_not_avoids_11 ha hab hc hn hg hno
    change a.natAbs * b.natAbs * c.natAbs ∣ (a+b).natAbs * (a-c).natAbs * (b-c).natAbs at h
    dsimp only at hsq
    have hZ : 0 < a.natAbs * b.natAbs * c.natAbs := Nat.mul_pos
      (Nat.mul_pos (Int.natAbs_pos.mpr (by omega)) (Int.natAbs_pos.mpr (by omega)))
      (Int.natAbs_pos.mpr (by omega))
    rw [Nat.gcd_eq_left h, Nat.div_self hZ] at hsq
    norm_num at hsq
    nlinarith [mul_nonneg (show 0 ≤ min a c - 7 by omega) (show 0 ≤ min a c + 7 by omega)]

private theorem pos_pos_neg {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hn : NonRadoThree a b c) (h : covered a b c) : AvoidsThree a b c 11 := by
  rcases le_total a b with hab | hba
  · simpa using ordered (c := -c) ha hab (by omega) (by simpa using hn) (by simpa using h)
  · apply avoidsThree_swap₁₂
    simpa using ordered (c := -c) hb hba (by omega) (by simpa using nonRadoThree_swap₁₂ hn)
      (by simpa using covered_swap_left h)

private theorem all_signs {a b c : ℤ} (hn : NonRadoThree a b c) (h : covered a b c) :
    AvoidsThree a b c 11 := by
  have base {x y z : ℤ} (hx : 0 < x) (hN : NonRadoThree x y z) (hC : covered x y z) :
      AvoidsThree x y z 11 := by
    rcases lt_or_gt_of_ne hN.h₂ with hy | hy <;> rcases lt_or_gt_of_ne hN.h₃ with hz | hz
    · apply avoidsThree_neg
      apply avoidsThree_swap₁₃
      apply pos_pos_neg (by omega) (by omega) (by omega)
      · exact nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ (nonRadoThree_neg hN)))
      · exact covered_swap_left (covered_swap_right (covered_swap_left (covered_neg hC)))
    · exact avoidsThree_swap₂₃ (pos_pos_neg hx hz hy (nonRadoThree_swap₂₃ hN) (covered_swap_right hC))
    · exact pos_pos_neg hx hy hz hN hC
    · exact avoidsThree_mono (by decide : 1 ≤ 11) (avoidsThree_of_pos hx hy hz)
  rcases lt_or_gt_of_ne hn.h₁ with ha | ha
  · exact avoidsThree_neg (base (neg_pos.mpr ha) (nonRadoThree_neg hn) (covered_neg h))
  · exact base ha hn h

/-- A coefficient of magnitude at most six suffices, with arbitrary other coefficients, in a primitive triple. -/
theorem minColours_le_11_of_small_coefficient (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs = 1)
    (hs : ∃ i, (a i).natAbs ≤ 6) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  apply all_signs (nonRadoThree_of_not_radoCondition hn)
  obtain ⟨i,h⟩ := hs
  refine ⟨hg, ?_⟩
  fin_cases i <;> aesop

/-- Eleven colours suffice when every prime dividing exactly one coefficient has exponent at most two. -/
theorem minColours_le_11_of_cubefree_singletons (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs = 1)
    (h : CubefreeSingletons (a 0) (a 1) (a 2)) : minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree (all_signs (nonRadoThree_of_not_radoCondition hn)
    ⟨hg, .inr (.inr (.inr (.inl h)))⟩))

/-- Eleven colours suffice when the coefficient product divides the product of the three pair sums. -/
theorem minColours_le_11_of_product_dvd_pair_sums (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs = 1)
    (h : (a 0).natAbs * (a 1).natAbs * (a 2).natAbs ∣
      (a 0 + a 1).natAbs * (a 0 + a 2).natAbs * (a 1 + a 2).natAbs) : minColours a ≤ 11 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree (all_signs (nonRadoThree_of_not_radoCondition hn)
    ⟨hg, .inr (.inr (.inr (.inr h)))⟩))

end TruthMines.RadoBoundedness
