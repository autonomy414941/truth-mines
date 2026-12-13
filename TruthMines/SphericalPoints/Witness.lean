import TruthMines.SphericalPoints.Campana
import TruthMines.DihedralPoints.Asymptotic

/-!
# Positive primitive points in every spherical signature

For a k-full summand use the Pythagorean triple from (2^k,1).
For a k-full sum use positivity of the dihedral asymptotic.
Three fixed triples suffice for all the exceptional signatures.
-/

open Filter Finset TruthMines.Core.NumberTheory.ABC.Effective
open DihedralPoints (Full)

namespace SphericalPoints

variable {p q r k : ℕ}

def Witness (p q r : ℕ) := ∃ t : RawTriple, Good p q r t

lemma Witness.swap (h : Witness p q r) : Witness q p r := by
  obtain ⟨⟨a,b,c⟩,⟨ha,hb,he,hc⟩,hx,hy,hz⟩ := h
  exact ⟨(b,a,c),⟨hb,ha,(add_comm b a).trans he,hc.symm⟩,hy,hx,hz⟩

lemma full_power {n : ℕ} (h : k ≤ n) (x : ℕ) : Full k (x^n) := by
  intro p hp hd
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _).trans (pow_dvd_pow x h)

lemma witness_sum (hk : 2 ≤ k) : Witness 2 2 k := by
  obtain ⟨B,hB⟩ := ((DihedralPoints.asymptotic hk).eventually
    (lt_mem_nhds (DihedralPoints.constant_pos hk))).exists
  have hn : (DihedralPoints.triples k B).Nonempty := by
    by_contra hl
    simp [not_nonempty_iff_eq_empty.mp hl] at hB
  obtain ⟨t,ht⟩ := hn
  exact ⟨t,(DihedralPoints.mem_triples.mp ht).1⟩

lemma witness_leg (hk : 2 ≤ k) : Witness k 2 2 := by
  let t := 2^k
  have ht : 1 < t := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have he : 2 ∣ t^2 := dvd_pow (dvd_pow_self 2 (by omega : k ≠ 0)) (by decide)
  have h2 : 1 < t^2 := one_lt_pow₀ ht (by decide)
  have ho : Odd (t^2-1) := Nat.odd_iff.mpr (by omega)
  have ha : 2^(2*(k+1)) = (2*t)^2 := by
    rw [mul_comm 2 (k+1),pow_mul,pow_succ' 2 k]
  refine ⟨(2^(2*(k+1)), (t^2-1)^2, (t^2+1)^2), ⟨by dsimp; positivity,
    by dsimp; exact pow_pos (by omega : 0 < t^2-1) _, ?_,
    (ho.coprime_two_left.pow_left _).pow_right _⟩,
    full_power (by omega : k ≤ 2*(k+1)) 2, full_power le_rfl _, full_power le_rfl _⟩
  dsimp only
  rw [ha]
  zify [h2.le]
  ring

lemma witness_23 (hk : k ≤ 5) : Witness 2 3 k :=
  ⟨(169,343,512),by decide,full_power le_rfl 13,full_power le_rfl 7,
    full_power (by omega : k ≤ 9) 2⟩

lemma witness_2k (hk : k ≤ 5) : Witness 2 k 3 :=
  ⟨(49,32,81),by decide,full_power le_rfl 7,full_power hk 2,
    full_power (by decide : 3 ≤ 4) 3⟩

lemma witness_3k (k : ℕ) : Witness 3 k 2 :=
  ⟨(8,1,9),by decide,full_power le_rfl 2,by simpa using full_power (le_refl k) 1,
    full_power le_rfl 3⟩

end SphericalPoints
