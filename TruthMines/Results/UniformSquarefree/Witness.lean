module

public import TruthMines.Results.UniformSquarefree.Regular
public import TruthMines.Results.UniformSquarefree.RegularPrimes

/-! # A common witness for the two uses of the discriminant -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

structure Input (f : ℤ[X]) (d N : ℕ) (H : ℝ) : Prop where
  degree : f.natDegree ≤ d
  simple : Squarefree (rat f)
  bounded : Bounded f H
  pos : 0 < N
  fits : 2 * (N : ℝ) ≤ H

def Witness (f : ℤ[X]) (k N : ℕ) (H ε : ℝ) (L : ℕ) (C : ℝ) :=
  ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ C * H^L ∧ Thin f k D ∧
    (#(many f k N D) : ℝ) ≤ C * window k N * H ^ ε

variable {f : ℤ[X]} {d N k L : ℕ} {H ε C : ℝ}

lemma Input.one (h : Input f d N H) : 1 ≤ H := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast h.pos
  exact le_trans (by linarith : (1 : ℝ) ≤ 2 * N) h.fits

lemma Input.ne_zero (h : Input f d N H) : f ≠ 0 := by
  intro hf
  exact h.simple.ne_zero (by simp [hf,rat])

lemma Witness.mono (hw : Witness f k N H ε L C) (hN : 0 < N) (hH : 1 ≤ H)
    (hC : 0 < C) {L' : ℕ} {C' : ℝ} (hl : L ≤ L') (hc : C ≤ C') :
    Witness f k N H ε L' C' := by
  obtain ⟨D,hd,hs,ht,hb⟩ := hw
  have hp := zero_lt_one.trans_le hH
  exact ⟨D,hd,hs.trans (mul_le_mul hc (pow_le_pow_right₀ hH hl) (by positivity)
    (hC.le.trans hc)),ht,hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (window_pos hN _).le) (by positivity))⟩

end UniformSquarefree
