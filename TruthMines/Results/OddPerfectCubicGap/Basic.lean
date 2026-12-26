module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.OddPerfectCubicGap.Simultaneous

/-!
# Geometric sums at the two central primes

Let `q` be the Euler prime, with exponent one, and choose a prime `r` with
`q ∣ σ(r^(D-1))`. The two cofactors `S` and `W` will account for all losses
from a cubic bound on `q`. A row records a further prime power contributing
`a` copies of `r`. The reduction from perfect numbers is proved separately.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset

/-- A geometric sum of length `d`. -/
def series (x d : ℕ) := ∑ i ∈ range d, x^i

@[simp] theorem series_zero (x : ℕ) : series x 0 = 0 := by simp [series]

theorem series_succ (x n : ℕ) : series x (n+1) = x * series x n + 1 :=
  geom_sum_succ

theorem series_pos (x : ℕ) {n : ℕ} (h : 0 < n) : 0 < series x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [series_succ]
  omega

theorem series_large (x : ℕ) {n : ℕ} (h : 0 < n) : x^n < series x (n+1) := by
  change _ < ∑ i ∈ range (n+1), x^i
  rw [geom_sum_succ']
  exact Nat.lt_add_of_pos_right (series_pos x h)

theorem series_le {x : ℕ} (hx : 2 ≤ x) (n : ℕ) : series x (n+1) < 2*x^n := by
  induction n with
  | zero => simp [series_succ]
  | succ n ih =>
    rw [series_succ, pow_succ]
    have := Nat.mul_le_mul_left x ih
    rw [Nat.mul_succ] at this
    nlinarith only [this,hx]

theorem series_eq {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    (x-1) * series x n + 1 = x^n := by
  rw [mul_comm]
  simpa only [Nat.sub_add_cancel hx,series] using geom_sum_mul_add (x-1) n

theorem series_mul {x : ℕ} (hx : 1 < x) (d n : ℕ) :
    series x (d*n) = series x d * series (x^d) n := by
  have hx' : 1 ≤ x^d := Nat.one_le_pow _ _ hx.le
  apply Nat.eq_of_mul_eq_mul_left (show 0 < x-1 by omega)
  apply Nat.add_right_cancel (m := 1)
  rw [series_eq hx.le, ← mul_assoc, pow_mul]
  have h : (x-1)*series x d = x^d-1 := by have := series_eq hx.le d; omega
  rw [h,series_eq hx']

theorem series_mod_one {x m : ℕ} (h : x ≡ 1 [MOD m]) (n : ℕ) :
    series x n ≡ n [MOD m] := by
  induction n with
  | zero => rw [series_zero]
  | succ n ih =>
    rw [series_succ]
    simpa only [one_mul] using (h.mul ih).add_right 1

theorem series_mod_self (x n : ℕ) : series x (n+1) ≡ 1 [MOD x] := by
  rw [series_succ]
  exact Nat.ModEq.modulus_mul_add

/-- The selected prime power and the bit budget for its two cofactors. -/
structure Frame where
  q : ℕ
  r : ℕ
  D : ℕ
  S : ℕ
  W : ℕ
  b : ℕ
  primeQ : q.Prime
  primeR : r.Prime
  r3 : 3 ≤ r
  length : 3 ≤ D
  oddD : Odd D
  hS : 0 < S
  hW : 0 < W
  b10 : 10 ≤ b
  budget : S*W ≤ 2^b
  equation : series r D = S*q

/-- A prime `p` of exponent `n` sending a positive number `a` of copies of
`r` through its geometric sum. -/
structure Row (F : Frame) where
  p : ℕ
  n : ℕ
  a : ℕ
  k : ℕ
  prime : p.Prime
  p3 : 3 ≤ p
  odd : Odd p
  n2 : 2 ≤ n
  ha : 0 < a
  haD : a < F.D
  hk : 0 < k
  hkW : k ≤ F.W
  reduced : ¬ F.r ∣ k
  eqn : series p (n+1) = k*F.r^a
  receives : p^n ∣ F.W * (series F.r F.D + F.S)

namespace Frame
variable (F : Frame)

theorem oddR : Odd F.r := F.primeR.odd_of_ne_two (by have := F.r3; omega)
theorem r2 : 1 < F.r := F.primeR.one_lt
theorem hD : 0 < F.D := by have := F.length; omega
theorem hb : 0 < F.b := by have := F.b10; omega
theorem S_le : F.S ≤ 2^F.b :=
  (Nat.le_mul_of_pos_right F.S F.hW).trans F.budget
theorem W_le : F.W ≤ 2^F.b :=
  (Nat.le_mul_of_pos_left F.W F.hS).trans F.budget

/-- The archimedean size of the prime, in whole bits. -/
def R := Nat.log 2 F.r
theorem Rpos : 1 ≤ F.R := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; exact F.r2)
theorem Rle : 2^F.R ≤ F.r := Nat.pow_log_le_self _ F.primeR.ne_zero
theorem r_lt : F.r < 2^(F.R+1) := Nat.lt_pow_succ_log_self (by decide) _

/-- The residue of the negative of the long power. -/
def A := F.S * (F.r-1) - 1

theorem A_eq : F.A+1 = F.S*(F.r-1) := Nat.sub_add_cancel (by
  have := Nat.le_mul_of_pos_left (F.r-1) F.hS
  have := F.r3
  omega)

theorem A_le : F.A ≤ 2^F.b * F.r :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul F.S_le (Nat.sub_le _ _))

theorem long_eq : (F.r-1) * (series F.r F.D + F.S) = F.r ^ F.D + F.A := by
  rw [mul_add,mul_comm (F.r-1) F.S]
  have h₁ := F.A_eq
  have h₂ := series_eq F.r2.le F.D
  omega

theorem linear_eq : F.S * F.r = F.S + 1 + F.A := by
  have := F.A_eq
  rw [Nat.mul_sub_one] at this
  have := Nat.le_mul_of_pos_right F.S F.primeR.pos
  omega

end Frame

namespace Row
variable {F : Frame} (P : Row F)

theorem p2 : 1 < P.p := P.prime.one_lt
theorem hn : 0 < P.n := by have := P.n2; omega
theorem lower : P.p^P.n < P.k * F.r^P.a := P.eqn ▸ series_large P.p P.hn
theorem upper : P.k * F.r^P.a < 2*P.p^P.n := P.eqn ▸ series_le P.p2 _
theorem upper' : F.r^P.a < 2*P.p^P.n :=
  (Nat.le_mul_of_pos_left _ P.hk).trans_lt P.upper

theorem pdvd : P.p ∣ P.p^P.n := dvd_pow_self _ P.hn.ne'
theorem long : P.p^P.n ∣ F.W * (F.r^F.D + F.A) := by
  rw [← F.long_eq, mul_left_comm]
  exact dvd_mul_of_dvd_right P.receives _

theorem step : F.W * (F.S + 1) ≡ F.W * (F.S*F.r + F.r^F.D) [MOD P.p^P.n] := by
  rw [F.linear_eq,add_assoc,add_comm F.A,mul_add F.W (F.S+1)]
  simpa only [add_zero] using
    ((Nat.modEq_zero_iff_dvd.mpr P.long).add_left (F.W*(F.S+1))).symm

theorem short : P.k * F.r^P.a ≡ 1 [MOD P.p] := by
  rw [← P.eqn]
  exact series_mod_self _ _

theorem short_lifted :
    ((P.k : ℤ)*(1-P.p)) * (F.r : ℤ)^P.a ≡ 1 [ZMOD (P.p^P.n : ℤ)] := by
  have h := series_eq P.p2.le (P.n+1)
  rw [P.eqn,pow_succ] at h
  have hp := P.p2
  zify [hp.le] at h
  rw [Int.modEq_iff_dvd]
  refine ⟨P.p, ?_⟩
  linear_combination h

end Row
end TruthMines.Results.OddPerfectCubicGap
