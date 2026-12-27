module

public import TruthMines.Results.PowerMoment.Mix

/-! # The unmixed sixth moment dominates every choice of coefficients -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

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

lemma double_form (ℓ B : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    E ℓ B a a b ≤ energy (sumPow ℓ) (triples B) :=
  coupled (energy_nn _ _) (mix_back ℓ B a a b) (mix_front ℓ B a b b)
    (mono_form ℓ B ha) (mono_form ℓ B hb)

lemma repeated_root {x y z : ℝ} (hz : 0 ≤ z) (hx : x ≤ z) (hy : y ≤ z) :
    √x * √y ≤ z :=
  (mul_le_mul (sqrt_le_sqrt hx) (sqrt_le_sqrt hy) (sqrt_nonneg _) (sqrt_nonneg _)).trans
    (by rw [← sq,sq_sqrt hz])

lemma mixed_form (ℓ B : ℕ) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    E ℓ B a b c ≤ energy (sumPow ℓ) (triples B) :=
  (mix_front ℓ B a b c).trans (repeated_root (energy_nn _ _)
    (double_form ℓ B ha hc) (double_form ℓ B hb hc))

lemma mixed_bound (ℓ B : ℕ) {a b c d e f : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (r : ℤ) :
    (#(pairSet (form ℓ a b c) (triples B) (fun y => r - form ℓ d e f y) (triples B)) : ℝ) ≤
      energy (sumPow ℓ) (triples B) := by
  apply (cross _ _ _ _).trans
  have h : energy (fun y => r - form ℓ d e f y) (triples B) = E ℓ B d e f := by
    simp [E,energy,pairSet]
  rw [h]
  exact repeated_root (energy_nn _ _) (mixed_form ℓ B ha hb hc) (mixed_form ℓ B hd he hf)

end PowerMoment
