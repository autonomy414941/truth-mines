module

public import TruthMines.Results.OddFuglede.Products

/-!
# Rigidity below the row sum bound
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma no_fixed {k : ℕ} (X Y : Matrix I I ℂ)
    (hx : ∀ i j, ‖X i j‖ ≤ (R : ℝ)) (hlt : Fintype.card I * R < k)
    (he : X * Y = (k : ℂ) • Y) : Y = 0 := by
  ext i j
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun t => ‖Y t j‖) ⟨i, mem_univ _⟩
  have hm := ha i (mem_univ i)
  by_contra hn
  change Y i j ≠ 0 at hn
  have hp := (norm_pos_iff.mpr hn).trans_le hm
  have hlt' : (Fintype.card I : ℝ) * R < k := by exact_mod_cast hlt
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hlt' hp))
  calc
    _ = ‖(X*Y) a j‖ := by rw [he, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ t, (R : ℝ) * ‖Y a j‖ := by
      rw [Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun t ht => ?_
      rw [norm_mul]
      exact mul_le_mul (hx a t) (ha _ ht) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

lemma third_digit [NeZero p] (hp : 2 < p) (t s : ZMod p) :
    ∃ r : ZMod p, r ≠ t ∧ r ≠ s := by
  have hh : ({t,s} : Finset (ZMod p)).card ≤ 2 :=
    (card_insert_le t {s}).trans (by simp)
  obtain ⟨r, _, he⟩ := exists_mem_notMem_of_card_lt_card
    (hh.trans_lt (show 2 < (univ : Finset (ZMod p)).card by rwa [card_univ, ZMod.card]))
  exact ⟨r, by simpa using he⟩

lemma rigidity [NeZero p] {k : ℕ} (hp : 2 < p)
    (W : ZMod p → Matrix I I ℂ) (Z : Matrix I I ℂ)
    (hdef : ∀ t, W t * W t + Z = (k : ℂ) • W t)
    (hmix : ∀ t s, t ≠ s → W t * W s + Z = (p : ℂ) • (W t * W s))
    (hW : ∀ t i j, ‖W t i j‖ ≤ (R : ℝ)) (hlt : Fintype.card I * R < k)
    (t s : ZMod p) : W t = W s := by
  by_cases e : t = s
  · rw [e]
  have hprod (a b : ZMod p) (h : a ≠ b) : ((p : ℂ)-1) • (W a * W b) = Z := by
    rw [sub_smul, one_smul, ← hmix a b h, add_sub_cancel_left]
  have eq (a b c d : ZMod p) (hab : a ≠ b) (hcd : c ≠ d) :
      W a * W b = W c * W d := by
    have hn : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show p ≠ 1 by omega))
    exact smul_right_injective _ hn ((hprod a b hab).trans (hprod c d hcd).symm)
  obtain ⟨r, hrt, hrs⟩ := third_digit hp t s
  have hz : Z * (W t - W s) = 0 := by
    rw [← hprod t r hrt.symm, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_sub,
      eq r t r s hrt hrs, sub_self, Matrix.mul_zero, smul_zero]
  have hh (a : ZMod p) : W a * (W t - W s) = 0 := by
    apply no_fixed (W a) _ (hW a) hlt
    rw [← Matrix.mul_assoc, eq_sub_of_add_eq (hdef a), Matrix.sub_mul,
      Matrix.smul_mul, hz, sub_zero]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hlt).ne'
  apply smul_right_injective _ hk
  change (k : ℂ) • W t = (k : ℂ) • W s
  rw [← hdef, ← hdef]
  have ht := hh t
  have hs := hh s
  rw [Matrix.mul_sub, sub_eq_zero] at ht hs
  rw [ht, eq t s s t e (Ne.symm e), hs]

end TruthMines.Results.OddFuglede
