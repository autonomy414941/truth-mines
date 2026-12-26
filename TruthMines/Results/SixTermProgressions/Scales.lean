module

public import TruthMines.Results.SixTermProgressions.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit choices of dimensions and bases

Use 27n linear digits and 4n pairs of quadratic digits. The quadratic
base is a fixed multiple of 2^(8n). The free linear scale is exactly
the square root of the interval for the quadratic construction.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions

def numerator : ℤ := 300000^27 * (5760000^2)^4 * 2^16
def denominator : ℤ := 199997^27 * count^4
def overhead (n : ℕ) : ℤ := 2 * fee (27*n) * quadFee (4*n)

theorem overhead_pos (n : ℕ) : 0 < overhead n := by
  exact mul_pos (mul_pos (by decide) (fee_pos _)) (quadFee_pos _)

theorem price : numerator^5 ≤ 2^238 * denominator^5 := by decide +kernel

private theorem capacity {K : ℤ} (hK : 0 < K) (n : ℕ) :
    (2 : ℤ)^(864*n^3) ≤ (300000*(K*2^(8*n))^(4*n))^(27*n) := by
  have h : (2 : ℤ)^(8*n) ≤ (K*2^(8*n)) := by
    exact le_mul_of_one_le_left (by positivity) (by omega)
  calc
    _ = (((2 : ℤ)^(8*n))^(4*n))^(27*n) := by rw [←pow_mul,←pow_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h _).trans
      (le_mul_of_one_le_left (pow_nonneg (by positivity : 0 ≤ K*2^(8*n)) _) (by decide))) _

/-- Transfer a family of quadratic sets on the paired scale to sets
avoiding progressions of length m+5. -/
theorem finite_of_stage {m : ℕ} {K L : ℤ} {F : ℕ → ℤ}
    (hK : 0 < K) (hL : 0 < L) (hF : ∀ d, 0 < F d)
    (stage : ∀ {B : ℤ}, 0 < B → ∀ d : ℕ, ∃ S : Finset ℤ,
      S ⊆ Ico 0 ((K*B)^(2*d)) ∧ SafeAt m S ∧
      L^d * (K*B)^(2*d) ≤ ((K^2)^d * B^2 * F d) * #S)
    {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : (N : ℤ) ≤ 2^(864*n^3)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < m+5 → a + i * r ∈ S) → r = 0) ∧
      (199997^27 * L^4)^n * N ≤
        (300000^27 * (K^2)^4 * 2^16)^n * (2 * fee (27*n) * F (4*n)) * #S := by
  let B : ℤ := 2^(8*n)
  have h : 0 < B := by unfold B; positivity
  have hf := hF (4*n)
  have hl := fee_pos (27*n)
  obtain ⟨A,hA,ha,hr⟩ := stage h (4*n)
  have E : ((K*B)^(4*n))^2 = (K*B)^(2*(4*n)) := by
    rw [←pow_mul, mul_comm (4*n)]
  obtain ⟨C,hC,hc',hr'⟩ := linear_stage (n := m) (by positivity) (27*n) E.le
    (R := L^(4*n)) (T := (K^2)^(4*n)*B^2*F (4*n))
    (by positivity) (by positivity) hA ha hr
  obtain ⟨S,hS,hs,hS'⟩ := finish (n := m) hN (hn.trans (capacity hK n))
    (R := 199997^(27*n)*L^(4*n))
    (T := 300000^(27*n)*((K^2)^(4*n)*B^2*F (4*n))*fee (27*n))
    (by positivity) hC hc' hr'
  refine ⟨S,hS,hs,?_⟩
  have D : (199997^27 * L^4)^n = 199997^(27*n)*L^(4*n) := by
    rw [mul_pow,←pow_mul,←pow_mul]
  have C' : (300000^27 * (K^2)^4 * 2^16)^n * (2 * fee (27*n) * F (4*n)) =
      2*(300000^(27*n)*((K^2)^(4*n)*B^2*F (4*n))*fee (27*n)) := by
    have HB : B^2 = (2:ℤ)^(16*n) := by unfold B; rw [←pow_mul]; ring_nf
    rw [mul_pow,mul_pow,←pow_mul (300000 : ℤ),←pow_mul ((K:ℤ)^2),←pow_mul (2:ℤ),HB]
    ring
  rwa [D,C']

theorem finite_bound {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : (N : ℤ) ≤ 2^(864*n^3)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 6 → a + i * r ∈ S) → r = 0) ∧
      denominator^n * N ≤ numerator^n * overhead n * #S := by
  exact finite_of_stage (m := 1) (K := 5760000) (L := count) (by decide) (by decide)
    quadFee_pos quadratic_stage hN n hn

end TruthMines.Results.SixTermProgressions
