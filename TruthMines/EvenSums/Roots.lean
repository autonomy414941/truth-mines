module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.LinearCombination

/-!
# A finite phase grid and its central moment
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

open scoped ComplexConjugate

abbrev Grid (s : ℕ) := Fin (2*s+1)

def root (s : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / (2*s+1:ℕ))

def ζ {s : ℕ} (j : Grid s) : ℂ := root s ^ j.val

variable {s : ℕ}

theorem primitive (s : ℕ) : IsPrimitiveRoot (root s) (2*s+1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem norm_ζ (j : Grid s) : ‖ζ j‖ = 1 := by
  rw [ζ, norm_pow, (primitive s).norm'_eq_one (by omega), one_pow]

theorem conj_pair (z : ℂ) : z * conj z = (‖z‖ : ℂ)^2 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]

theorem ζ_conj (j : Grid s) : ζ j * conj (ζ j) = 1 := by
  rw [conj_pair, norm_ζ]
  norm_num

theorem orthogonal {i k : ℕ} (hi : i ≤ 2*s) (hk : k ≤ 2*s) :
    ∑ j : Grid s, ζ j ^ i * conj (ζ j ^ k) = if i = k then ((2*s+1:ℕ):ℂ) else 0 := by
  split
  · subst k
    simp only [conj_pair, norm_pow, norm_ζ, one_pow, Complex.ofReal_one]
    simp [Grid]
  · rename_i h
    let x := root s ^ i * conj (root s ^ k)
    have hx : x ≠ 1 := by
      intro he
      apply h
      apply (primitive s).pow_inj (by omega : i < 2*s+1) (by omega : k < 2*s+1)
      have hn : ‖root s ^ k‖ = 1 := by rw [norm_pow, (primitive s).norm'_eq_one (by omega), one_pow]
      calc
        _ = root s ^ i * (root s ^ k * conj (root s ^ k)) := by rw [conj_pair, hn]; simp
        _ = x * root s ^ k := by unfold x; ring
        _ = _ := by rw [he, one_mul]
    have hn : x ^ (2*s+1) = 1 := by
      unfold x
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm i, Nat.mul_comm k, pow_mul, pow_mul, (primitive s).pow_eq_one]
      simp
    have e (j : Grid s) : ζ j ^ i * conj (ζ j ^ k) = x ^ j.val := by
      unfold ζ x
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm j.val i, Nat.mul_comm j.val k]
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ x^j)]
    apply (mul_eq_zero.mp ((geom_sum_mul x (2*s+1)).trans
      (by rw [hn, sub_self]))).resolve_right (sub_ne_zero.mpr hx)

theorem central (s : ℕ) :
    ∑ j : Grid s, ‖ζ j + 1‖ ^ (2*s) =
    (2*s+1:ℕ) * ((2*s).choose s : ℝ) := by
  have he (j : Grid s) : (‖ζ j + 1‖ : ℂ) ^ (2*s) =
      ∑ i ∈ range (2*s+1), (ζ j ^ i * conj (ζ j ^ s)) * ((2*s).choose i : ℂ) := by
    have hh : (‖ζ j + 1‖ : ℂ)^2 = (ζ j + 1)^2 * conj (ζ j) := by
      rw [← conj_pair, map_add, map_one, sq (ζ j + 1), mul_assoc]
      congr 1
      rw [add_mul, ζ_conj, one_mul, add_comm 1]
    rw [pow_mul, hh, mul_pow, ← pow_mul, add_pow, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, map_pow]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_pow, he]
  rw [sum_comm]
  rw [sum_eq_single_of_mem s (mem_range.mpr (by omega))]
  · rw [← sum_mul, orthogonal (by omega) (by omega), ite_eq_left rfl]
  · intro i hi hne
    rw [← sum_mul, orthogonal (Nat.le_of_lt_succ (mem_range.mp hi)) (by omega), ite_eq_right hne, zero_mul]

end TruthMines.EvenSums
