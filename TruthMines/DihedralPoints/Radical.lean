import TruthMines.DihedralPoints.Triples

/-!
# Radical saving from the residual coefficient

One factor of the coefficient is saved by raising the radical to
k(k+1). The saving has the same exponent for both squareful summands
after using their common upper bound.
-/

open Finset SquarefulTriples TruthMines.Core.NumberTheory ABC.Effective AbcCounting

namespace DihedralPoints

variable {k n : ℕ} {t : RawTriple}

def index (k : ℕ) := k * (k+1)

lemma index_pos (hk : 0 < k) : 0 < index k := Nat.mul_pos hk (Nat.succ_pos _)

lemma radical_power {m n u : ℕ} (h : ∀ p : ℕ, Nat.Prime p → p ∣ n → p^m ∣ u) :
    ABC.radical n ^ m ∣ u := by
  change (∏ p ∈ n.primeFactors, p)^m ∣ u
  rw [← prod_pow,← Int.natCast_dvd_natCast,Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro p hp q hq hne
    have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
    exact ((hc.pow_right m).pow_left m).isCoprime
  · intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Int.natCast_dvd_natCast.mpr (h p hp hd)

lemma radical_saving (hk : 0 < k) (hn : 0 < n) (h : Full k n) :
    coeff k n * ABC.radical n ^ index k ≤ n^(k+1) := by
  have he := decompose hk hn h
  have hm : ABC.radical n ^ (k+1) ∣ coeff k n * root k n ^ (k+1) := by
    refine radical_power fun p hp hd => ?_
    rw [← he] at hd
    rcases hp.dvd_mul.mp hd with ha|hx
    · exact dvd_mul_of_dvd_left ((coeff_residual k n).dvd (coeff_pos ..) hp ha) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hx) _) _
  have hh := Nat.le_of_dvd (Nat.mul_pos (coeff_pos ..) (pow_pos (root_pos ..) _)) hm
  rw [index,mul_comm k,pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh k)).trans_eq ?_
  conv_rhs => rw [← he]
  ring

lemma pair_saving (hk : 2 ≤ k) (ht : Good k t) :
    coeff 2 t.1 * coeff 2 t.2.1 * (ABC.radical t.1 * ABC.radical t.2.1)^index k ≤
      t.2.2 ^ index k := by
  have hh := ht.1.2.2.1
  let r := ABC.radical t.1 * ABC.radical t.2.1
  have hu : coeff 2 t.1 * coeff 2 t.2.1 * r^6 ≤ t.2.2 ^ 6 := by
    have ha := radical_saving (by decide : 0 < 2) ht.1.1 ht.2.1
    have hb := radical_saving (by decide : 0 < 2) ht.1.2.1 ht.2.2.1
    calc
      _ = coeff 2 t.1 * ABC.radical t.1 ^ 6 * (coeff 2 t.2.1 * ABC.radical t.2.1 ^ 6) := by
        dsimp [r]; ring
      _ ≤ t.1^3 * t.2.1^3 := Nat.mul_le_mul ha hb
      _ ≤ t.2.2^3 * t.2.2^3 := by gcongr <;> omega
      _ = _ := by ring
  have hr : r ≤ t.2.2 := (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (coeff_pos ..) (coeff_pos ..))).trans hu)
  have he : 6 ≤ index k := by unfold index; nlinarith
  rw [← Nat.sub_add_cancel he,pow_add,pow_add,mul_left_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hu

lemma rad_le (t : RawTriple) :
    rad t ≤ ABC.radical t.1 * ABC.radical t.2.1 * ABC.radical t.2.2 := by
  simp only [rad,ABC.radical_eq]
  open UniqueFactorizationMonoid in
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
      (Nat.radical_pos _)) (radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _))

theorem radical_weight (hk : 2 ≤ k) (ht : Good k t) :
    (label k t).weight * (rad t)^index k ≤ t.2.2 ^ index k * t.2.2^(k+1) := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rad_le t) _)).trans
  have he := radical_saving (show 0 < k by omega) (AbcCounting.sum_pos ht.1) ht.2.2.2
  rw [mul_pow]
  unfold Form.weight label
  dsimp only
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (pair_saving hk ht) he

end DihedralPoints
