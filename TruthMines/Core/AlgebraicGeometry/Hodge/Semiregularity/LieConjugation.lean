module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Coefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Conjugation modulo a Lie ideal

If a subspace is stable under commutators with all powers of b, it
contains [b,y] b^n whenever it contains y. This allows arbitrary
unipotent changes of frame without assuming an associative ideal.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

private theorem mem_of_differences (S : Submodule K A) (n : ℕ) (f : ℕ → A)
    (hs : ∑ i ∈ Finset.range (n+1), f i ∈ S)
    (hd : ∀ i < n, f (i+1) - f i ∈ S) (i : ℕ) (hi : i ≤ n) : f i ∈ S := by
  have he (j : ℕ) (hj : j ≤ n) : f j - f 0 ∈ S := by
    induction j with
    | zero => rw [sub_self]; exact S.zero_mem
    | succ j ih =>
      simpa only [sub_add_sub_cancel] using S.add_mem (hd j hj) (ih (by omega))
  have hm := S.sub_mem hs (S.sum_mem (t := Finset.range (n+1))
    (fun j hj => he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  rw [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul K] at hm
  have h₀ := S.smul_mem ((↑(n+1 : ℕ) : K)⁻¹) hm
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))] at h₀
  simpa only [sub_add_cancel] using S.add_mem (he i hi) h₀

private theorem commutator_mul_pow_mem (S : Submodule K A) {b : A}
    (h : ∀ n : ℕ, ∀ z ∈ S, b^n * z - z * b^n ∈ S)
    {y : A} (hy : y ∈ S) (n : ℕ) : (b*y-y*b)*b^n ∈ S := by
  suffices ∀ n : ℕ, ∀ a ∈ S, ∀ i ≤ n, b^i * (b*a-a*b) * b^(n-i) ∈ S by
    simpa using this n y hy 0 (Nat.zero_le n)
  intro r
  induction r with
  | zero =>
    intro a ha i hi
    obtain rfl : i = 0 := by omega
    simpa using h 1 a ha
  | succ r ih =>
    intro a ha
    let f := fun i : ℕ => b^i * (b*a-a*b) * b^(r+1-i)
    apply mem_of_differences S (r+1) f
    · let g := fun i : ℕ => b^i * a * b^(r+2-i)
      have eq (i : ℕ) (hi : i ∈ Finset.range (r+1+1)) : f i = g (i+1) - g i := by
        rw [Finset.mem_range] at hi
        unfold f g
        rw [show r+2-(i+1) = r+1-i by omega, show r+2-i = r+1-i+1 by omega,
          pow_succ b i, pow_succ' b (r+1-i)]
        noncomm_ring
      rw [Finset.sum_congr rfl eq, Finset.sum_range_sub]
      simpa [g] using h (r+2) a ha
    · intro i hi
      have he : b*a-a*b ∈ S := by simpa using h 1 a ha
      have hh := ih (b*a-a*b) he i (by omega)
      unfold f
      rw [show r+1-(i+1) = r-i by omega, show r+1-i = r-i+1 by omega, pow_succ b i,
        pow_succ' b (r-i)]
      convert hh using 1
      noncomm_ring

/-- Cancellation by a unipotent element on the right of a difference
of curvatures. The error on the right is a commutator. -/
theorem difference_of_intertwining (S : Submodule K A) {b x y : A}
    (h : ∀ n : ℕ, ∀ z ∈ S, b^n * z - z * b^n ∈ S)
    (hy : y ∈ S) (he : x + x*b = b*y-y*b) (hn : IsNilpotent b) : x ∈ S := by
  have step (i : ℕ) : x * b^i ∈ S → x ∈ S := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro H
      apply ih
      have e := S.sub_mem (commutator_mul_pow_mem S h hy i) H
      rwa [← he, add_mul, mul_assoc, ← pow_succ', add_sub_cancel_right] at e
  obtain ⟨n,hn⟩ := hn
  apply step n
  rw [hn, mul_zero]
  exact S.zero_mem

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
