module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integral parameters for a simultaneous trace twist

The construction needs a positive integer Δ represented by both
NR² − T² and 5K² − H². Choosing the numerator by an integer square
root keeps Δ strictly positive. All congruences are then integral,
including those at primes dividing the squarefree parameter.
-/

@[expose] public section


namespace TruthMines.OddTrace


namespace Parameter

def a (N : ℕ) : ℤ := 5 * (N : ℤ) + 1
def n (N : ℕ) : ℤ := Nat.sqrt (5*N+2)
def R (N : ℕ) : ℤ := 2 * a N ^ 2
def K (N : ℕ) : ℤ := 2 * a N * (N : ℤ) * n N
def T (N : ℕ) : ℤ := ((N : ℤ)+1) * a N ^ 2 - 5 * ((N : ℤ) * n N)^2
def H (N : ℕ) : ℤ := T N - R N
def Δ (N : ℕ) : ℤ := (N : ℤ) * R N ^ 2 - T N ^ 2
def L (N : ℕ) : ℤ := 5 * K N - H N

theorem other_norm (N : ℕ) : Δ N = 5 * K N ^ 2 - H N ^ 2 := by
  unfold Δ H R T K
  ring

theorem n_pos (N : ℕ) : 0 < n N := by
  have h : 1 ≤ Nat.sqrt (5*N+2) := Nat.le_sqrt'.mpr (by omega)
  unfold n
  omega

theorem a_pos (N : ℕ) : 0 < a N := by unfold a; positivity

theorem R_pos (N : ℕ) : 0 < R N := by
  exact mul_pos (by decide) (pow_pos (a_pos N) 2)

theorem K_pos {N : ℕ} (hN : 0 < N) : 0 < K N :=
  mul_pos (mul_pos (mul_pos (by decide) (a_pos N)) (by exact_mod_cast hN)) (n_pos N)

theorem n_bounds (N : ℕ) :
    n N ^ 2 ≤ 5 * (N : ℤ) + 2 ∧ 5 * (N : ℤ) + 2 ≤ n N ^ 2 + 2*n N := by
  unfold n
  constructor
  · exact_mod_cast Nat.sqrt_le' (5*N+2)
  · have h := Nat.sqrt_le_add (5*N+2)
    rw [← sq] at h
    exact_mod_cast (show 5*N+2 ≤ Nat.sqrt (5*N+2)^2 + 2*Nat.sqrt (5*N+2) by omega)

private theorem error_bound (N : ℕ) :
    1 ≤ a N ^ 2 - 5*(N : ℤ) * n N ^ 2 ∧
      a N ^ 2 - 5*(N : ℤ) * n N ^ 2 ≤ 10*N*n N + 1 := by
  have h₀ : (0 : ℤ) ≤ N := Int.natCast_nonneg _
  obtain ⟨h₁,h₂⟩ := n_bounds N
  unfold a
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ h₀]
  · linarith only [mul_le_mul_of_nonneg_left h₂ h₀]

theorem T_bounds (N : ℕ) : 0 < T N ∧ 5*T N ≤ (n N + 3) * R N := by
  have h₀ : (0 : ℤ) ≤ N := Int.natCast_nonneg _
  have h₁ := n_pos N
  obtain ⟨he,he'⟩ := error_bound N
  unfold T R
  constructor
  · linarith only [sq_pos_of_pos (a_pos N),mul_le_mul_of_nonneg_left he h₀,h₀]
  · unfold a at *
    linarith only [mul_le_mul_of_nonneg_left he' h₀, sq_nonneg (N : ℤ), h₀, h₁,
      mul_nonneg h₀ h₁.le]

theorem Δ_pos {N : ℕ} (hN : 0 < N) : 0 < Δ N := by
  by_cases h : N = 1
  · subst N
    have hn : n 1 = 2 := by
      have hl : 2 ≤ Nat.sqrt (5*1+2) := Nat.le_sqrt'.mpr (by decide)
      have hh : ¬3 ≤ Nat.sqrt (5*1+2) := mt Nat.le_sqrt'.mp (by decide)
      unfold n
      omega
    norm_num [Δ,R,T,a,hn]
  have h₂ : (2 : ℤ) ≤ N := by omega
  have he : (n N + 3)^2 < 25*(N : ℤ) := by
    linarith only [h₂, (n_bounds N).1, sq_nonneg (n N - 3)]
  obtain ⟨hp,ht⟩ := T_bounds N
  have hs := pow_le_pow_left₀ (mul_pos (show (0 : ℤ) < 5 by decide) hp).le ht 2
  have hi := mul_lt_mul_of_pos_right he (pow_pos (R_pos N) 2)
  unfold Δ
  linarith only [hs,hi]

theorem L_pos {N : ℕ} (hN : 0 < N) : 0 < L N := by
  have h := Δ_pos hN
  rw [other_norm] at h
  unfold L
  by_contra! he
  have h' := pow_le_pow_left₀ (mul_pos (show (0 : ℤ) < 5 by decide) (K_pos hN)).le (sub_nonpos.mp he) 2
  linarith [sq_nonneg (K N)]

end Parameter

end TruthMines.OddTrace
