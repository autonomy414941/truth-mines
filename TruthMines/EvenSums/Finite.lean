module

public import TruthMines.EvenSums.Lower
public import TruthMines.EvenSums.Gaussian
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# A finite two-block inequality for every even subset size
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} [Fintype A] {a b s : ℕ} {t : ℝ}

theorem base_gt (hs : 2 ≤ s) : 1 < base s := by
  apply (one_lt_div (Nat.cast_pos.mpr (Nat.choose_pos (by omega)) :
    0 < ((2*s).choose s : ℝ))).mpr
  exact_mod_cast Nat.choose_lt_two_pow (2*s) s (by omega)

theorem mass_ge (s : ℕ) (ht : 0 ≤ t) : 1 ≤ mass s t := by
  let i : Grid s := ⟨s,by omega⟩
  refine le_trans ?_ (single_le_sum (f := @weight s t)
    (fun j _ ↦ (exp_pos _).le) (mem_univ i))
  simp only [i, weight, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_le_exp_iff]
  positivity

theorem labels_nonneg (s : ℕ) : 0 ≤ labels s := Nat.cast_nonneg _

theorem positive_root {x y z d : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x^2 ≤ d * (y + z * x)) : x ≤ y + d * (1 + z) := by
  rcases le_total x d with he|he
  · linarith [mul_nonneg hd hz]
  by_contra! h'
  have hx : 0 < x := by linarith [mul_nonneg hd hz]
  linarith [mul_lt_mul_of_pos_right h' hx, mul_le_mul_of_nonneg_right he hy, mul_nonneg hd hx.le]

def coeff (s b : ℕ) (t : ℝ) := 2 * loss s b t * ((2*s:ℕ):ℝ)^2

theorem finite_bound (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word a} {g : A → Word b}
    (hc : Blocks s f g) :
    (Fintype.card A : ℝ)^s ≤
      2 * labels s * mass s t ^ b + base s ^ a * (1 + coeff s b t ^ s) := by
  apply positive_root (pow_nonneg (base_pos s).le _)
    (mul_nonneg (mul_nonneg (by norm_num) (labels_nonneg _)) (pow_nonneg (mass_pos s t).le _))
    (by unfold coeff loss; positivity)
  have he := (lower s f).trans (mul_le_mul_of_nonneg_left (energy_bound hs ht hc)
    (pow_nonneg (base_pos s).le _))
  rwa [← pow_mul, Nat.mul_comm s 2, ← mul_pow]

theorem design_bound (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word (a+b)}
    (hc : Design s f) :
    (Fintype.card A : ℝ)^s ≤
      2 * labels s * mass s t ^ b + base s ^ a * (1 + coeff s b t ^ s) :=
  finite_bound hs ht hc.blocks

end TruthMines.EvenSums
