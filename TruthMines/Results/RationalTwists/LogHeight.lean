module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Rational
public import TruthMines.Results.RationalTwists.Support

/-!
# Logarithmic height of the cover

The primitive triple gives a reduced presentation up to sign. Passing
to the usual height of a rational number therefore loses at most log 2.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.Arith

private lemma peak_den {t : Signed} {z : ℚ} (ht : Primitive t)
    (hz : z = t.1 / (-(t.2.2 : ℚ))) :
    peak t ≤ 2 * max z.num.natAbs z.den := by
  obtain ⟨⟨hs,ha,_,hc⟩,hp⟩ := ht
  have he : t.1 + t.2.1 = -t.2.2 := by omega
  have hcop : IsCoprime t.1 (-t.2.2) := by
    rw [← he,add_comm]
    simpa using (Int.isCoprime_iff_nat_coprime.mpr hp).add_mul_right_right 1
  have hi : t.1 * (z.den : ℤ) = -t.2.2 * z.num := by
    apply Int.cast_injective (α := ℚ)
    have h := hz.symm.trans (Rat.num_div_den z).symm
    rw [div_eq_div_iff (neg_ne_zero.mpr (by exact_mod_cast hc)) (by positivity)] at h
    push_cast
    rw [h,mul_comm (z.num : ℚ)]
  have hn : z.num ≠ 0 := by
    intro e
    rw [e,mul_zero] at hi
    exact mul_ne_zero ha (by positivity) hi
  have hu : t.1.natAbs ≤ z.num.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (Int.natAbs_dvd_natAbs.mpr (hcop.dvd_of_dvd_mul_left (hi ▸ dvd_mul_right ..)))
  have hv : (-t.2.2).natAbs ≤ (z.den : ℤ).natAbs := Nat.le_of_dvd (by simp [z.den_pos])
    (Int.natAbs_dvd_natAbs.mpr (hcop.symm.dvd_of_dvd_mul_left (hi.symm ▸ dvd_mul_right ..)))
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at hv
  unfold peak
  omega

variable {F : ℤ[X]} (f : Pullback F) {p : Point}

lemma coverValue_good (hp : regular f p) : coverValue f p ≠ 0 ∧ coverValue f p ≠ 1 := by
  have ha : first f p ≠ 0 := (raw_solution f hp.1 hp.2).2.1
  have hb : last f p - first f p ≠ 0 := (raw_solution f hp.1 hp.2).2.2.1
  have hc : (last f p : ℚ) ≠ 0 := by exact_mod_cast last_ne f hp.1
  rw [coverValue_eq f hp]
  refine ⟨div_ne_zero (by exact_mod_cast ha) hc,fun he => ?_⟩
  rw [div_eq_iff hc,one_mul] at he
  exact sub_ne_zero.mp hb (by exact_mod_cast he.symm)

theorem log_lower :
    ∃ B : ℝ, ∀ p : Point, regular f p →
      (f.P.natDegree : ℝ) * log (ht p) ≤ height (coverValue f p) + B := by
  obtain ⟨C,hC,h⟩ := lower_peak f
  refine ⟨log (C*2),?_⟩
  intro p hp
  let z := coverValue f p
  have hh := peak_den (reg_primitive f hp) (value_reduced f hp)
  have ht' := zero_lt_one.trans_le (ht_one hp.1)
  have hu := (h p hp).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hC.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc] at hu
  have hl := log_le_log (by positivity) hu
  have hm : 0 < (max z.num.natAbs z.den : ℕ) := z.den_pos.trans_le (le_max_right ..)
  rw [log_pow,log_mul (by positivity) (by exact_mod_cast hm.ne')] at hl
  simpa only [height_rat_eq_log_max, add_comm] using hl

end RationalTwists
