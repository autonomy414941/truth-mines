module

public import TruthMines.Results.PositiveTwists.ArchOrder

/-! # Right half-plane bounds on the native L-functions and the pole-clearing factor -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

def coefficient (q : ℕ) := 2*(2*(q:ℝ)+1)

theorem coefficient_ge (q : ℕ) : 1 ≤ coefficient q := by
  unfold coefficient
  linarith [Nat.cast_nonneg (α := ℝ) q]

theorem character_bound [NeZero q] (χ : DirichletCharacter ℂ q)
    (hs : 1/2 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖χ.LFunction s‖ ≤ coefficient q * (1+‖s‖)^2 := by
  have hp : 0 < s.re := by linarith
  have h := norm_poleFreeLFunction_le_of_re χ hp (coefficient_ge q)
    (by unfold coefficient; nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)])
  rw [add_comm ‖s‖] at h
  apply le_trans _ h
  unfold poleFreeLFunction
  split
  · next he =>
    have hx : 1 ≤ ‖s-1‖ :=
      (show 1 ≤ |(s-1).im| by simpa only [sub_im, one_im, sub_zero] using ht).trans (abs_im_le_norm _)
    have hn : s ≠ 1 := by rintro rfl; norm_num at ht
    rw [he, LFunctionTrivChar₁, Function.update_of_ne hn, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hx
  · exact le_rfl

def charge (i : Idx ℓ) := coefficient (ℓ.val * i.2.q) + coefficient i.2.q

theorem charge_pos (i : Idx ℓ) : 0 < charge i := by unfold charge coefficient; positivity

theorem source_size (Q : Quadratic ℓ) (i : Idx ℓ) (hs : 1/2 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖Local.sourceL Q i s‖ ≤ charge i * (1+‖s‖)^2 := by
  have h₁ := coefficient_ge (ℓ.val * i.2.q)
  have h₂ := coefficient_ge i.2.q
  unfold Local.sourceL charge
  cases i.1
  · exact (character_bound (joint Q.χ i.2.η) hs ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (character_bound i.2.η hs ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [norm_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))

theorem clear_le (i : Idx ℓ) (s : ℂ) : ‖i.1.clear i.2 s‖ ≤ (1+‖s‖)^2 := by
  unfold Test.clear
  split
  · rw [norm_mul, sq]
    have h := norm_sub_le (1:ℂ) s
    rw [norm_one] at h
    exact mul_le_mul (by linarith) h (norm_nonneg _) (by positivity)
  rw [norm_one]
  exact one_le_pow₀ (by simp)

end Growth

end TruthMines.Results.PositiveTwists
