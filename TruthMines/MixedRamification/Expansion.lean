module

public import TruthMines.MixedRamification.Period
public import Mathlib.Data.Finset.Max

/-!
# Rational monodromy has no nonzero finite orbit

The first two involutions have hyperbolic product at the distinguished
place. Applying the first projection also after the two other
involutions recovers all six rational coordinates.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open Matrix
open scoped Matrix

def delta : Sq 6 := 1 - local1

def leading (x : Six) : ℝ := 2 * (x 0 : ℝ) + (1 + t) * x 1

theorem leading_rm (x : Six) : leading (sqrtFive x) = t * leading x := by
  have a : sqrtFive x 0 = -x 0 + 2*x 1 := by
    norm_num [sqrtFive, action, mulVec, dotProduct, scalar_apply, Fin.sum_univ_succ,
      radical, unitTwice, Entries.read, Matrix.one_apply]
  have b : sqrtFive x 1 = 2*x 0 + x 1 := by
    norm_num [sqrtFive, action, mulVec, dotProduct, scalar_apply, Fin.sum_univ_succ,
      radical, unitTwice, Entries.read, Matrix.one_apply]
  rw [leading, leading, a, b]
  push_cast
  linear_combination -(x 1 : ℝ) * t_square

theorem leading_zero {x : Six} (h : leading x = 0) : x 0 = 0 ∧ x 1 = 0 := by
  unfold leading at h
  have e : x 1 = 0 := by
    by_contra hn
    have ht : Irrational t := by
      simpa only [t, Nat.cast_ofNat] using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    apply ht.ne_rat ((-2*x 0-x 1)/x 1)
    rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hn)]
    push_cast
    linarith
  rw [e, Rat.cast_zero, mul_zero, add_zero] at h
  exact ⟨Rat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)),e⟩

theorem action_add (A B : Sq 6) (x : Six) :
    action (A + B) x = action A x + action B x := by
  rw [action, mulVecLin_apply, scalar, map_add, add_mulVec]
  rfl

def expanding (x : Six) := leading (action delta x)

theorem recurrence (x : Six) :
    expanding (action local1 (action local2 x)) +
      expanding (action local2 (action local1 x)) = (7 + 3*t) * expanding x := by
  have eq : delta * (local1 * local2) + delta * (local2 * local1) =
      factor 7 3 * delta := by
    apply Entries.ext
    rw [Entries.add_eval, Entries.product_eval, Entries.product_eval, Entries.product_eval]
    decide +kernel
  have e (x y : Six) : leading (x + y) = leading x + leading y := by
    simp only [leading, Pi.add_apply, Rat.cast_add]
    ring
  unfold expanding
  rw [← e, ← action_mul local1 local2, ← action_mul local2 local1, ← action_mul delta,
    ← action_mul delta, ← action_add, eq, action_mul, factor, action_expansion]
  generalize action delta x = y
  have h := leading_rm y
  simp only [leading, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul,
    Int.cast_ofNat, Rat.cast_ofNat, sqrtFive] at h ⊢
  linear_combination 3 * h

theorem expanding_zero {S : Set Six} (hs : S.Finite)
    (h₁ : ∀ v ∈ S, action local1 v ∈ S) (h₂ : ∀ v ∈ S, action local2 v ∈ S)
    (v : Six) (hv : v ∈ S) : expanding v = 0 := by
  classical
  obtain ⟨x,hx,hm⟩ := hs.toFinset.exists_max_image (fun w => |expanding w|)
    ⟨v, hs.mem_toFinset.mpr hv⟩
  have h (w) (hw : w ∈ S) : |expanding w| ≤ |expanding x| := hm w (hs.mem_toFinset.mpr hw)
  have hxx := hs.mem_toFinset.mp hx
  have he : |7+3*t| * |expanding x| ≤ 2 * |expanding x| := by
    rw [← abs_mul, ← recurrence, two_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (h _ (h₁ _ (h₂ x hxx))) (h _ (h₂ _ (h₁ x hxx))))
  have hh : 2 < |7+3*t| := lt_of_lt_of_le (by linarith [t_bounds.1]) (le_abs_self _)
  have hz : |expanding x| ≤ 0 :=
    le_of_not_gt (fun ht => (mul_lt_mul_of_pos_right hh ht).not_ge he)
  exact abs_nonpos_iff.mp ((h v hv).trans hz)

end Family

end

end TruthMines.MixedRamification
