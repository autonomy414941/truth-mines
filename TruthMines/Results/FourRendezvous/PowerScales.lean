module

public import TruthMines.Results.FourRendezvous.GrossDiscount
public import TruthMines.Results.FourRendezvous.TwoHorizons

/-!
# Scales for four-state rendezvous

Use an integer parameter `N` with `n ≤ N^32`. The two short-prefix
covers use the same discounted horizon and may have exponentially
large initial prices. All inequalities are finite.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
namespace TruthMines.Results.FourRendezvous.Cover

structure Scale (n N : ℕ) : Prop where
  large : 2^60 ≤ N
  size : n ≤ N^32
  four : 4 ≤ n

namespace Scale

variable {n N : ℕ} (s : Scale n N)
include s

lemma pos : 0 < N := by have := s.large; omega

lemma pow_le {i j : ℕ} (h : i ≤ j) : N^i ≤ N^j := Nat.pow_le_pow_right s.pos h

lemma absorb {i j c : ℕ} (hc : c ≤ 2^60) (h : i < j) : c*N^i ≤ N^j := by
  refine le_trans ?_ (s.pow_le h)
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (hc.trans s.large)

lemma one {i : ℕ} : 1 ≤ N^i := Nat.one_le_pow _ _ s.pos

lemma binary : N^32 ≤ 2^N := by
  have hh (k : ℕ) (hk : 10 ≤ k) : 32*(k+1) ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  have := s.large
  have he : N ≤ 2^(N/32) := le_trans (by omega) (hh _ (by omega))
  refine (Nat.pow_le_pow_left he 32).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma bits : n+1 ≤ 2^(2*N) := by
  have hp := s.pos
  exact (s.size.trans s.binary).trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))

lemma mark_length (t : ℕ)
    (ht : t^2 ≤ 74^2*n^3*(Nat.log 2 n+1)) : t+n ≤ 2^21*N^57 := by
  have hl : Nat.log 2 n+1 ≤ 2*N :=
    Nat.log_lt_of_lt_pow (by have := s.four; omega) s.bits
  have hs : t^2 ≤ (128*N^49)^2 := by
    calc
      _ ≤ _ := ht
      _ ≤ 74^2*(N^32)^3*(2*N) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.size _)) hl
      _ = 10952*N^97 := by ring
      _ ≤ 16384*N^98 := Nat.mul_le_mul (by decide) (s.pow_le (by decide))
      _ = _ := by ring
  have hh : t ≤ 128*N^49 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by simp) hs
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 57))
  have := s.pow_le (by decide : 49 ≤ 57)
  omega

lemma poly_price : (N:ℝ)^180 ≤ 2^(180*N) := by
  have he : (N:ℝ) ≤ 2^N := by
    have h := (s.pow_le (by decide : 1 ≤ 32)).trans s.binary
    rw [pow_one] at h
    exact_mod_cast h
  rw [mul_comm,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) he _

lemma high_price : (N:ℝ)^180 ≤ 2^(128*N^17) := by
  refine s.poly_price.trans (pow_le_pow_right₀ (by norm_num) ?_)
  have := s.absorb (by decide : 180 ≤ 2^60) (by decide : 1 < 17)
  rw [pow_one] at this
  omega

lemma heavy_small : 3*(n:ℝ)^3 * (2*(N:ℝ)^30+1) < (N:ℝ)^180 := by
  have h : 3*n^3*(2*N^30+1) < N^180 := by
    calc
      _ ≤ 3*(N^32)^3*(2*N^30+N^30) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.size _)) (Nat.add_le_add_left s.one _)
      _ = 9*N^126 := by ring
      _ < 10*N^126 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos s.pos)
      _ ≤ _ := s.absorb (by decide) (by decide)
  exact_mod_cast h

lemma discount_init {L : ℝ} (hl : L ≤ 2^(128*N^17)) :
    12*(((8*N^33:ℕ):ℝ))*L ≤ 2^(256*N^17) := by
  have h : 12*(8*N^33) ≤ (2:ℕ)^(128*N^17) := by
    have := s.absorb (by decide : 96 ≤ 2^60) (by decide : 33 < 180)
    have h' : N^180 ≤ (2:ℕ)^(128*N^17) := by exact_mod_cast s.high_price
    omega
  rw [show 256*N^17 = 128*N^17+128*N^17 by omega,pow_add]
  have hh : (12:ℝ)*↑(8*N^33:ℕ) ≤ 2^(128*N^17) := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))

lemma discount_time : (256*N^17+1)*(8*N^33) ≤ 3000*N^50 := by
  rw [show (256*N^17+1)*(8*N^33) = 2048*N^50+8*N^33 by ring]
  have := s.pow_le (by decide : 33 ≤ 50)
  omega

lemma first_time : 8*N^33 ≤ 3000*N^50 := by
  have := s.pow_le (by decide : 33 ≤ 50)
  omega

lemma gain : 3*(n:ℝ)^3 * 2 < (N:ℝ)^180 := by
  have h : (1:ℝ) ≤ (N:ℝ)^30 := by exact_mod_cast s.one (i := 30)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) s.heavy_small

end Scale
end TruthMines.Results.FourRendezvous.Cover
