import TruthMines.CubicMoment.Mix

/-! # The unmixed sixth moment dominates every choice of coefficients -/

open Finset Filter Real
open scoped Classical
noncomputable section
namespace CubicMoment

private lemma coupled {x y u v z : ℝ} (hz : 0 ≤ z)
    (hu : x ≤ √u * √y) (hv : y ≤ √x * √v) (ha : u ≤ z) (hb : v ≤ z) :
    x ≤ z := by
  let t := max x y
  have ht : t ≤ √z * √t := by
    refine max_le (hu.trans ?_) (hv.trans ?_)
    · exact mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt (le_max_right x y))
        (sqrt_nonneg _) (sqrt_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul (sqrt_le_sqrt hb) (sqrt_le_sqrt (le_max_left x y))
        (sqrt_nonneg _) (sqrt_nonneg _)
  apply (le_max_left x y).trans
  by_contra! h
  have hp := hz.trans_lt h
  have hh := pow_le_pow_left₀ hp.le ht 2
  rw [mul_pow,sq_sqrt hz,sq_sqrt hp.le,sq] at hh
  exact (mul_lt_mul_of_pos_right h hp).not_ge hh

lemma double_form (B : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    E B a a b ≤ energy cubes (triples B) :=
  coupled (energy_nn _ _) (mix_back B a a b) (mix_front B a b b)
    (mono_form B ha) (mono_form B hb)

lemma repeated_root {x y z : ℝ} (hz : 0 ≤ z) (hx : x ≤ z) (hy : y ≤ z) :
    √x * √y ≤ z :=
  (mul_le_mul (sqrt_le_sqrt hx) (sqrt_le_sqrt hy) (sqrt_nonneg _) (sqrt_nonneg _)).trans
    (by rw [← sq,sq_sqrt hz])

lemma mixed_form (B : ℕ) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    E B a b c ≤ energy cubes (triples B) :=
  (mix_front B a b c).trans (repeated_root (energy_nn _ _)
    (double_form B ha hc) (double_form B hb hc))

lemma mixed_bound (B : ℕ) {a b c d e f : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (r : ℤ) :
    (#(pairSet (form a b c) (triples B) (fun y => r - form d e f y) (triples B)) : ℝ) ≤
      energy cubes (triples B) := by
  apply (cross _ _ _ _).trans
  have h : energy (fun y => r - form d e f y) (triples B) = E B d e f := by
    simp [E,energy,pairSet]
  rw [h]
  exact repeated_root (energy_nn _ _) (mixed_form B ha hb hc) (mixed_form B hd he hf)

end CubicMoment
