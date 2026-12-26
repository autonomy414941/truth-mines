module

public import TruthMines.Results.ManyAdder.Binomial
public import TruthMines.Results.ManyAdder.Reflection

/-!
# Pairing the two tails of a finite count distribution
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

variable {h : ℕ}

theorem count_le (k : Count h) : (k.val:ℝ) ≤ h := by
  exact_mod_cast Nat.le_of_lt_succ k.isLt

theorem rev_cast (k : Count h) : (k.rev.val:ℝ) = h - k.val := by
  rw [rev_val, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]

def Upper (w : Count h → ℝ) :=
  ∀ k : Count h, (h:ℝ)/2 ≤ k.val → w k.rev ≤ w k

private theorem paired_nonneg (w : Count h → ℝ) (hw : ∀ k, 0 ≤ w k) (hu : Upper w)
    (f : ℝ → ℝ) (hf : ∀ x : ℝ, (h:ℝ)/2 ≤ x → x ≤ h → 0 ≤ f x)
    (hp : ∀ x : ℝ, 0 ≤ x → x ≤ h → 0 ≤ f x + f (h-x)) :
    0 ≤ ∑ k, w k * f k.val := by
  let g (k : Count h) := w k * f k.val
  have he (k : Count h) (hk : (h:ℝ)/2 ≤ k.val) : 0 ≤ g k + g k.rev := by
    unfold g
    rw [rev_cast]
    linarith only [mul_nonneg (sub_nonneg.mpr (hu k hk)) (hf _ hk (count_le k)),
      mul_nonneg (hw k.rev) (hp k.val (by positivity) (count_le k))]
  have hh : 0 ≤ ∑ k, (g k + g k.rev) := by
    apply sum_nonneg
    intro k _
    rcases le_total ((h:ℝ)/2) k.val with hl|hl
    · exact he k hl
    have := he k.rev (by rw [rev_cast]; linarith)
    rwa [Fin.rev_rev, add_comm] at this
  have heq : ∑ k : Count h, g k.rev = ∑ k, g k := Equiv.sum_comp Fin.revPerm g
  rw [sum_add_distrib, heq] at hh
  change 0 ≤ ∑ k, g k
  linarith

theorem mean_ge_half {w : Count h → ℝ} (hw : ∀ k, 0 ≤ w k) (hu : Upper w) :
    (h:ℝ)/2 * ∑ k, w k ≤ ∑ k, w k * k.val := by
  have ht := paired_nonneg w hw hu (fun x ↦ x - (h:ℝ)/2) (fun _ hx _ ↦ sub_nonneg.mpr hx)
    (fun _ _ _ ↦ by linarith)
  rw [mul_comm]
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, sub_nonneg] using ht

theorem reflected_moment {w : Count h → ℝ} (hw : ∀ k, 0 ≤ w k) (hu : Upper w)
    {a m : ℝ} (ha : 0 < a) (hb : a < 1) (hh : 0 < (h:ℝ))
    (hm : (h:ℝ)/2 ≤ m) (ht : m < h) (hmean : ∑ k, w k * k.val = (∑ k, w k) * m) :
    (∑ k, w k * ((h:ℝ) - k.val) ^ a) / ((h:ℝ) - m) ^ a ≤
    (∑ k, w k * (k.val : ℝ) ^ a) / m ^ a := by
  let g := Reflection.grad a h m m
  have hpos := paired_nonneg w hw hu
    (fun x ↦ Reflection.gap a h m x - (x-m) * g)
    (fun _ hx hy ↦ sub_nonneg.mpr (by rw [mul_comm]; exact Reflection.tangent ha hb hh hm ht hx hy))
    (fun x hx hy ↦ by
      have hpair := Reflection.pair ha hb hh hm ht hx hy
      have hmid := Reflection.tangent ha hb hh hm ht (le_refl _) (by linarith)
      unfold g
      linarith)
  have he : ∑ k, w k * ((k.val - m) * g) = 0 := by
    simp only [← mul_assoc, mul_sub, sum_sub_distrib, ← sum_mul, hmean, sub_self, zero_mul]
  simp only [mul_sub (w _) (Reflection.gap _ _ _ _), sum_sub_distrib, he, sub_zero] at hpos
  simpa only [Reflection.gap, mul_sub, sum_sub_distrib, div_eq_mul_inv, ← mul_assoc, ← sum_mul,
    sub_nonneg] using hpos

end TruthMines.Results.ManyAdder
