module

public import TruthMines.Results.FourRendezvous.PowerScales
public import TruthMines.Results.FourRendezvous.ShortBalance

/-!
# Comparing determinant and price scales

The dimension is `n+1`. Its factorial fits below the two volume
budgets. The per-step loss remains small through a cubic reset, and
the amplification of the original discrepancy is still less than
the base price.
-/

@[expose] public section

namespace TruthMines.Results.FourRendezvous.Cover.Scale

variable {n N : ℕ} (s : Scale n N)
include s

lemma dimension : n+1 ≤ 8*N^33 := by
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 33))
  have := s.one (i := 33)
  omega

lemma volume :
    (↑(n+1:ℕ):ℝ)^(n+1) < ((2:ℝ)^(32*N))^(N^16*N^16) ∧
    (↑(n+1:ℕ):ℝ)^(n+1) < (2:ℝ)^(8*N^33-(n+1)) := by
  have hm : n+1 ≤ 2*N^32 := by have := s.size; have := s.one (i := 32); omega
  have he : 2*N*(n+1) ≤ 4*N^33 :=
    (Nat.mul_le_mul_left _ hm).trans (le_of_eq (by ring))
  have hn := s.pow_le (by decide : 32 ≤ 33)
  have hp := s.one (i := 33)
  have hv := pow_le_pow_left₀ (by positivity) (show (↑(n+1:ℕ):ℝ) ≤ 2^(2*N)
    by exact_mod_cast s.bits) (n+1)
  rw [← pow_mul] at hv
  rw [← pow_mul,show 32*N*(N^16*N^16) = 32*N^33 by ring]
  exact ⟨hv.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega)),
    hv.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))⟩

lemma amplification :
    4*(↑(n+1:ℕ):ℝ)^2*((2:ℝ)^(32*N))^(2*N^16)*(3*n^3*2) < 2^(128*N^17) := by
  have h : 4*(n+1)^2*((2:ℕ)^(32*N))^(2*N^16)*(3*n^3*2) < 2^(128*N^17) := by
    have h₀ := s.one (i := 17)
    have h₁ := s.pow_le (by decide : 1 ≤ 17)
    rw [pow_one] at h₁
    calc
      _ ≤ 4*(n+1)^2*((2:ℕ)^(32*N))^(2*N^16)*(4*(n+1)^3*2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
          (Nat.pow_le_pow_left (by omega) _)))
      _ = 2^5*(n+1)^5*((2:ℕ)^(32*N))^(2*N^16) := by ring
      _ ≤ 2^5*(2^(2*N))^5*((2:ℕ)^(32*N))^(2*N^16) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.bits _))
      _ < _ := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add,show 32*N*(2*N^16) = 64*N^17 by ring]
        exact pow_lt_pow_right₀ (by decide) (by omega)
  exact_mod_cast h

lemma reset_loss {t : ℕ} (ht : t ≤ n^3+n) :
    8*(↑(n+1:ℕ):ℝ)^4*((t:ℝ)+1) < (2:ℝ)^(32*N) := by
  have h : 8*(n+1)^4*(t+1) < 2^(32*N) := by
    have h₀ := s.pos
    have hh : t+1 ≤ 2*(n+1)^3 := by
      have := Nat.pow_le_pow_left (Nat.le_succ n) 3
      have h₁ := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 3)
      rw [pow_one] at h₁
      change n^3 ≤ (n+1)^3 at this
      change n+1 ≤ (n+1)^3 at h₁
      omega
    calc
      _ ≤ 8*(n+1)^4*(2*(n+1)^3) := Nat.mul_le_mul_left _ hh
      _ = 2^4*(n+1)^7 := by ring
      _ ≤ 2^4*(2^(2*N))^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.bits _)
      _ < _ := by
        rw [← pow_mul,← pow_add]
        exact pow_lt_pow_right₀ (by decide) (by omega)
  exact_mod_cast h

end TruthMines.Results.FourRendezvous.Cover.Scale
