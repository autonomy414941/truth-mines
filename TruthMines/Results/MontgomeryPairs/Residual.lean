module

public import TruthMines.Results.MontgomeryPairs.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer inequality for every cluster size

The detector used to count multiple zeros has to pay for each other
index, even at centres that have more than one close neighbour.
The first nontrivial constraint on the coefficient of Q comes from two
other indices. A coefficient just above 2 (√2 − 1) suffices.
-/

@[expose] public section

noncomputable section

open Finset

namespace TruthMines.Results.MontgomeryPairs

def residual (D Q : ℂ) : ℝ :=
  (1 - D.re - 0.83*Q.re)^2 + (D.im + 0.83*Q.im)^2

theorem residual_nn (D Q : ℂ) : 0 ≤ residual D Q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem cluster_integer (k : ℕ) (hk : k ≠ 0) {q : ℝ}
    (h : (k+1 : ℝ) * 0.999999 ≤ 2 - 2*q + 0.000001) :
    (k : ℝ) ≤ 1.00001 * (1-0.83*q)^2 := by
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hk) with he | he
  · subst k
    norm_num at h ⊢
    have hu : 0.999998 ≤ 1-0.83*q := by linarith
    nlinarith only [hu]
  · have hm : (2:ℝ) ≤ k := by exact_mod_cast he
    have hl : 1.4149 + 0.4149*(k-2:ℝ) ≤ 1-0.83*q := by linarith
    have hs := pow_le_pow_left₀ (show 0 ≤ 1.4149 + 0.4149*(k-2:ℝ) by linarith) hl 2
    nlinarith only [hm,hs,sq_nonneg ((k:ℝ)-2)]

theorem cluster_bound (D Q : ℂ) (k : ℕ) (hk : k ≠ 0)
    (h : (k+1 : ℝ) * 0.999999 ≤ 2 - 2*Q.re + 0.000001) :
    (k : ℝ) ≤ 1.0002 * residual D Q + 20000 * D.re^2 := by
  apply (cluster_integer k hk h).trans
  unfold residual
  linarith only [sq_nonneg (1-D.re-0.83*Q.re-10000*D.re), sq_nonneg (1-D.re-0.83*Q.re),
    sq_nonneg D.re, sq_nonneg (D.im+0.83*Q.im)]

private theorem expand (D Q : ℂ) :
    residual D Q = 1 - 2*D.re - 1.66*Q.re + Complex.normSq D +
      1.66*(D.re*Q.re+D.im*Q.im) + 0.6889*Complex.normSq Q := by
  rw [residual, Complex.normSq_apply, Complex.normSq_apply]
  ring

variable {z : Spectrum} {K : ℝ → ℝ} {C X : ℝ} {d : Data}

theorem Window.residual_sum (h : Window z K C X d) :
    sample z X d (fun i => residual (d.D i) (d.Q i)) ≤ 0.29274 * mainTerm X := by
  have eq : sample z X d (fun i => residual (d.D i) (d.Q i)) =
      sample z X d (fun _ => 1) - 2 * sample z X d (fun i => (d.D i).re) -
      1.66 * sample z X d (fun i => (d.Q i).re) +
      sample z X d (fun i => Complex.normSq (d.D i)) +
      1.66 * sample z X d (fun i => (d.D i).re * (d.Q i).re + (d.D i).im * (d.Q i).im) +
      0.6889 * sample z X d (fun i => Complex.normSq (d.Q i)) := by
    simp only [sample, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [expand]
    ring
  obtain ⟨hm,h₁,h₂,h₃,h₄,h₅⟩ := h.moments
  have hp : 0 ≤ sample z X d (fun _ => 1) :=
    sum_nonneg (fun i _ => mul_nonneg (h.nonneg i) zero_le_one)
  linarith only [eq,hp,hm,h₁,h₂,h₃,h₄,h₅]

end TruthMines.Results.MontgomeryPairs
