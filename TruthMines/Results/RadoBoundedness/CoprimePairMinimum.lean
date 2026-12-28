module

public import TruthMines.Results.RadoBoundedness.CoprimePairArch
public import TruthMines.Results.RadoBoundedness.SmallMinimum
public import TruthMines.Results.RadoBoundedness.PairDivisibility

/-!
# Eleven colours from a coprime pair containing a largest coefficient

The strict local divisibility forces a factor of at least two. Together with
the real coefficient bound this puts any obstruction in the range of the
minimum-coefficient sieve.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- Some two coefficient magnitudes are coprime and their maximum dominates the third. -/
def LargestCoprimePair (a b c : ℤ) : Prop :=
  (b.natAbs.Coprime c.natAbs ∧ a.natAbs ≤ max b.natAbs c.natAbs) ∨
  (a.natAbs.Coprime c.natAbs ∧ b.natAbs ≤ max a.natAbs c.natAbs) ∨
  (a.natAbs.Coprime b.natAbs ∧ c.natAbs ≤ max a.natAbs b.natAbs)

private lemma coprimeAtTop_left {a b c : ℤ} (h : LargestCoprimePair a b c) : LargestCoprimePair b a c := by
  simpa only [LargestCoprimePair, Nat.coprime_comm, max_comm, or_assoc, or_left_comm, or_comm] using h

private lemma coprimeAtTop_right {a b c : ℤ} (h : LargestCoprimePair a b c) : LargestCoprimePair a c b := by
  simpa only [LargestCoprimePair, Nat.coprime_comm, max_comm, or_assoc, or_left_comm, or_comm] using h

private lemma coprimeAtTop_neg {a b c : ℤ} (h : LargestCoprimePair a b c) :
    LargestCoprimePair (-a) (-b) (-c) := by simpa only [LargestCoprimePair, Int.natAbs_neg] using h

private theorem no_large_minimum {a b c u v w : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hac : a ≠ c) (hbc : b ≠ c) (hcap : (c : ℝ) < archWeightCap a c + archWeightCap b c)
    (hn : NonRadoThree u v w) (hno : ¬ AvoidsThree u v w 11)
    (hcop : v.natAbs.Coprime w.natAbs) (hmax : u.natAbs ≤ max v.natAbs w.natAbs)
    (hperm : [(u:ℝ),(v:ℝ),(w:ℝ)].Perm [(a:ℝ),(b:ℝ),-(c:ℝ)])
    (hu : 1 < u.natAbs) : min a c ≤ 6 := by
  have hp := Nat.minFac_prime (show u.natAbs ≠ 1 by omega)
  have hd := prime_mul_coprime_pair_dvd_of_not_avoids_11 hn hcop hno hp
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.minFac_dvd u.natAbs) _) _)
  have hpair := Int.natAbs_pos.mpr hn.h₁₂
  have hother := Int.natAbs_pos.mpr hn.h₁₃
  have htotal := Int.natAbs_pos.mpr hn.h₁₂₃
  have hle := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right _ hp.two_le).trans
    (Nat.le_of_dvd (by positivity) hd))
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_ofNat, Int.cast_abs, Int.cast_add] at hle
  have hmaxR := (Nat.cast_le (α := ℝ)).mpr hmax
  simp only [Nat.cast_natAbs, Nat.cast_max, Int.cast_abs] at hmaxR
  have hr := coprime_pair_arch_bound (Int.cast_pos.mpr ha) (Int.cast_le.mpr hab) (Int.cast_pos.mpr hc)
    (by exact_mod_cast hac) (by exact_mod_cast hbc) hcap hperm hmaxR
  rw [abs_mul] at hr
  have hu0 : 0 < |(u:ℝ)| := abs_pos.mpr (by exact_mod_cast hn.h₁)
  have hv0 : 0 < |(v:ℝ)| := abs_pos.mpr (by exact_mod_cast hn.h₂)
  have hw0 : 0 < |(w:ℝ)| := abs_pos.mpr (by exact_mod_cast hn.h₃)
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (min (a:ℝ) c))
  have hmin : 2 * (min (a:ℝ) c)^2 ≤ 61 := by
    apply (mul_le_mul_iff_left₀ (show 0 < |(u:ℝ)|^3*(|(v:ℝ)| * |(w:ℝ)|)^5 by positivity)).mp
    linarith
  by_contra! hbad
  have hbadR : (7:ℝ) ≤ min (a:ℝ) c := by exact_mod_cast (show 7 ≤ min a c by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hbadR) (show 0 ≤ min (a:ℝ) c + 7 by linarith)]

/-- A positive equation with a coprime pair containing a largest coefficient admits eleven colours. -/
theorem avoidsThree_11_of_largest_coprime_pair {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (h : LargestCoprimePair a b (-c)) : AvoidsThree a b (-c) 11 := by
  by_contra hno
  have hac : a ≠ c := by have := hn.h₁₃; omega
  have hbc : b ≠ c := by have := hn.h₂₃; omega
  have hcap := arch_weight_cap_sum_of_not_avoids_11 ha (ha.trans_le hab) hc hac hbc hno
  apply hno
  apply avoidsThree_11_of_min_le_six ha hab hc hn
  · rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> try simp only [Int.natAbs_neg] at h
    · rw [Nat.gcd_assoc, h, Nat.gcd_one_right]
    · rw [Nat.gcd_comm a.natAbs b.natAbs, Nat.gcd_assoc, h, Nat.gcd_one_right]
    · rw [h, Nat.gcd_one_left]
  by_contra! hbig
  have ha' : 1 < a.natAbs := by omega
  have hb' : 1 < b.natAbs := by omega
  have hc' : 1 < (-c).natAbs := by omega
  rcases h with ⟨hc,m⟩ | ⟨hc,m⟩ | ⟨hc,m⟩
  · apply (not_le.mpr hbig) (no_large_minimum ha hab ‹0 < c› hac hbc hcap hn hno hc m _ ha')
    simp
  · apply (not_le.mpr hbig) (no_large_minimum ha hab ‹0 < c› hac hbc hcap
      (nonRadoThree_swap₁₂ hn) (fun h => hno (avoidsThree_swap₁₂ h)) hc m _ hb')
    simp only [Int.cast_neg]
    exact List.Perm.swap _ _ _
  · apply (not_le.mpr hbig) (no_large_minimum ha hab ‹0 < c› hac hbc hcap
      (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn))
      (fun h => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ h))) hc m _ hc')
    simp only [Int.cast_neg]
    exact (List.Perm.swap _ _ _).trans (.cons _ (List.Perm.swap _ _ _))

private theorem pos_pos_neg {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hn : NonRadoThree a b c) (h : LargestCoprimePair a b c) : AvoidsThree a b c 11 := by
  rcases le_total a b with hab | hba
  · simpa using avoidsThree_11_of_largest_coprime_pair (c := -c) ha hab (by omega) (by simpa using hn) (by simpa using h)
  · apply avoidsThree_swap₁₂
    simpa using avoidsThree_11_of_largest_coprime_pair (c := -c) hb hba (by omega) (by simpa using nonRadoThree_swap₁₂ hn)
      (by simpa using coprimeAtTop_left h)

private theorem all_signs {a b c : ℤ} (hn : NonRadoThree a b c) (h : LargestCoprimePair a b c) :
    AvoidsThree a b c 11 := by
  have base {x y z : ℤ} (hx : 0 < x) (hN : NonRadoThree x y z) (hC : LargestCoprimePair x y z) :
      AvoidsThree x y z 11 := by
    rcases lt_or_gt_of_ne hN.h₂ with hy | hy <;> rcases lt_or_gt_of_ne hN.h₃ with hz | hz
    · apply avoidsThree_neg
      apply avoidsThree_swap₁₃
      apply pos_pos_neg (by omega) (by omega) (by omega)
      · exact nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ (nonRadoThree_neg hN)))
      · exact coprimeAtTop_left (coprimeAtTop_right (coprimeAtTop_left (coprimeAtTop_neg hC)))
    · exact avoidsThree_swap₂₃ (pos_pos_neg hx hz hy (nonRadoThree_swap₂₃ hN) (coprimeAtTop_right hC))
    · exact pos_pos_neg hx hy hz hN hC
    · exact avoidsThree_mono (by decide : 1 ≤ 11) (avoidsThree_of_pos hx hy hz)
  rcases lt_or_gt_of_ne hn.h₁ with ha | ha
  · exact avoidsThree_neg (base (neg_pos.mpr ha) (nonRadoThree_neg hn) (coprimeAtTop_neg h))
  · exact base ha hn h

/-- Eleven colours suffice if a coprime pair contains a coefficient of largest magnitude. -/
theorem minColours_le_11_of_largest_coprime_pair (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (h : ∃ i j : Fin 3, i ≠ j ∧ (a i).natAbs.Coprime (a j).natAbs ∧
      ∀ k, (a k).natAbs ≤ max (a i).natAbs (a j).natAbs) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  apply all_signs (nonRadoThree_of_not_radoCondition hn)
  obtain ⟨i,j,hij,hcop,hm⟩ := h
  have hrev (k : Fin 3) : (a k).natAbs ≤ max (a j).natAbs (a i).natAbs := by
    rw [max_comm]
    exact hm k
  unfold LargestCoprimePair
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact .inl ⟨hcop, hm 0⟩
    | exact .inl ⟨hcop.symm, hrev 0⟩
    | exact .inr (.inl ⟨hcop, hm 1⟩)
    | exact .inr (.inl ⟨hcop.symm, hrev 1⟩)
    | exact .inr (.inr ⟨hcop, hm 2⟩)
    | exact .inr (.inr ⟨hcop.symm, hrev 2⟩)

end TruthMines.RadoBoundedness
