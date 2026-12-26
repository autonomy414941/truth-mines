module

public import TruthMines.Results.EvenSums.Finite
public import TruthMines.Results.BinarySidon.Typical

/-!
# Rounding the prefix length and controlling the polynomial factor
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.EvenSums

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

open Filter

variable {A : Type} [Fintype A] {s : ℕ} {t R p : ℝ}

def constant (s : ℕ) (t : ℝ) :=
  2 * labels s * mass s t + (1 + coeff s 1 t ^ s)

theorem constant_pos (s : ℕ) (ht : 0 ≤ t) : 0 < constant s t := by
  have := labels_nonneg s
  have := mass_pos s t
  unfold constant coeff loss
  positivity

theorem poly_bound {b n : ℕ} (ht : 0 ≤ t) (hb : b ≤ n) :
    2 * labels s * mass s t + (1 + coeff s b t ^ s) ≤ constant s t * ((n:ℝ)+1)^s := by
  have h : coeff s b t ≤ coeff s 1 t * ((n:ℝ)+1) := by
    unfold coeff loss
    conv_rhs => rw [mul_right_comm]
    have hn : (b:ℝ) ≤ n := by exact_mod_cast hb
    have hl := mul_le_mul_of_nonneg_right hn (show 0 ≤ t * s by positivity)
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [show 0 ≤ (n:ℝ) by positivity, show 0 ≤ t*s by positivity]
  have hh := pow_le_pow_left₀ (by unfold coeff loss; positivity) h s
  rw [mul_pow] at hh
  have hn := one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n := s)
  have := labels_nonneg s
  have := mass_pos s t
  unfold constant
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * labels s * mass s t + 1 by positivity)]

theorem round_costs {X Y : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log X ≤ s * R) (h2 : (1-p)*log Y ≤ s * R) (n : ℕ) :
    ∃ a b : ℕ, n = a+b ∧ X ^ a ≤ exp (n*(s*R)) ∧
      Y ^ b ≤ Y * exp (n*(s*R)) := by
  let a := ⌊(n:ℝ)*p⌋₊
  have ha : (a:ℝ) ≤ n*p := Nat.floor_le (by positivity)
  have han : a ≤ n := by
    exact_mod_cast ha.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hp')
  let b := n-a
  have he : n = a+b := (Nat.add_sub_of_le han).symm
  have hb : (b:ℝ) ≤ n*(1-p)+1 := by
    have hh : (n:ℝ) = a+b := by exact_mod_cast he
    linarith [show (n:ℝ)*p < a+1 from Nat.lt_floor_add_one _]
  have hma := zero_lt_one.trans_le hy
  refine ⟨a,b,he,?_,?_⟩
  · rw [← log_le_iff_le_exp (pow_pos (zero_lt_one.trans_le hx) _), log_pow]
    linarith [mul_le_mul_of_nonneg_right ha (log_nonneg hx),
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
  · apply (log_le_log_iff (pow_pos hma _) (mul_pos hma (exp_pos _))).mp
    rw [log_mul hma.ne' (exp_pos _).ne', log_pow, log_exp]
    linarith [mul_le_mul_of_nonneg_right hb (log_nonneg hy),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

theorem round_blocks (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (mass s t) ≤ s * R) (n : ℕ) :
    ∃ a b : ℕ, n = a+b ∧ base s ^ a ≤ exp (n*(s*R)) ∧
      mass s t ^ b ≤ mass s t * exp (n*(s*R)) :=
  round_costs (base_gt hs).le (mass_ge s ht) hp hp' h1 h2 n

theorem scale (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (mass s t) ≤ s * R) {n : ℕ}
    {f : A → Word n} (hc : Design s f) :
    (Fintype.card A : ℝ)^s ≤ constant s t * ((n:ℝ)+1)^s * exp (n*(s*R)) := by
  obtain ⟨a,b,rfl,h3,h4⟩ := round_blocks hs ht hp hp' h1 h2 n
  have h := design_bound hs ht hc
  have hl := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (labels_nonneg s))
  have hr := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1+coeff s b t ^ s by
    unfold coeff loss; positivity)
  refine (h.trans (add_le_add hl hr)).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (poly_bound (s := s) ht (Nat.le_add_left b a)) (exp_pos _).le)

end TruthMines.Results.EvenSums
