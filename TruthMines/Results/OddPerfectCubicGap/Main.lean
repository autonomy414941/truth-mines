module

public import TruthMines.Results.OddPerfectCubicGap.Reduction

/-!
# A stretched exponential saving in the largest prime divisor bound

For every odd perfect number `N` and every prime divisor `q`, the cubic
ratio `N/q³` grows at least as a stretched exponential in the bit length
of `N`. The theorem below is in integer form. See the accompanying README
for the comparison with Acquaah and Konyagin and a guide to the proof.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open TruthMines.Results.OddPerfectPrimeMultiplicity

/-- An explicit saving beyond the cubic bound for odd perfect numbers.
One may take any whole number `k` up to the 31st root of the binary
logarithm of `N` divided by 512. -/
theorem prime_divisor_cubic_gap_proof {N q k : ℕ} (hN : IsOddPerfect N)
    (hq : q.Prime) (hd : q ∣ N) (hk : (512*k)^31 ≤ Nat.log 2 N) :
    q^3 * 2^k ≤ 8192*N := by
  let L := Nat.log 2 (8*N/q^3)
  let b := L + 10
  have hb : 10 ≤ b := by unfold b; omega
  have hp := pow_pos hq.pos 3
  have hu : 8*N/q^3 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 2*(8*N/q^3) ≤ 2^b := by
    refine (Nat.mul_le_mul_left 2 hu.le).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  obtain ⟨hpos,hq'⟩ := divisor_bits hN (Nat.mem_primeFactors.mpr ⟨hq,hd,oddPerfect_ne_zero hN⟩) hb h₂
  have hN' : N ≤ 2^((512*b)^31) := by
    have h₁ := (Nat.div_lt_iff_lt_mul hp).mp hu
    have h₃ : b ≤ (256*b)^31 := (show b ≤ 256*b by omega).trans
      (Nat.le_self_pow (by decide) _)
    calc
      _ ≤ 2^(L+1)*q^3 := by omega
      _ ≤ 2^b * (2^((256*b)^31))^3 := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by unfold b; omega)) (Nat.pow_le_pow_left hq' _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,show 512*b = 2*(256*b) by ring,mul_pow 2 (256*b)]
        apply Nat.pow_le_pow_right (by decide)
        omega
  have hlog := Nat.log_mono_right (b := 2) hN'
  rw [Nat.log_pow (by decide)] at hlog
  have hkb : k ≤ b := by
    by_contra! h
    exact (hk.trans hlog).not_gt
      ((Nat.pow_lt_pow_iff_left (by decide : 31 ≠ 0)).mpr (by omega))
  calc
    _ ≤ q^3 * 2^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hkb)
    _ = 1024*(q^3 * 2^L) := by unfold b; rw [pow_add]; ring
    _ ≤ 1024*(8*N) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hpos.ne')).trans (Nat.mul_div_le _ _))
    _ = _ := by ring

end TruthMines.Results.OddPerfectCubicGap
