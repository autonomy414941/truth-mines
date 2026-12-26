module

public import TruthMines.Results.CircularTheta.Mean
public import TruthMines.Results.CircularTheta.Right
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-!
## Rates along Farey neighbors

On the left, the unnormalized last difference stays bounded below
and the normalization sum is sublinear. On the right, the differences
are reciprocals of the products, so their sum grows superlinearly.
-/

namespace Grid
variable (g G : Grid)

theorem reciprocal_sum (hu : G.u = -(g.q : ℤ)) (a : ℝ) :
    2 * a * G.p ≤ a^2 * g.total G + G.mass := by
  have hn : G.u ≠ (g.q : ℤ) := by have := g.hq; omega
  have he (j : ℕ) (hj : j ∈ range G.p) :
      2*a ≤ a^2 * g.product G j + G.d j := by
    have hp := G.d_pos (mem_range.mp hj)
    rw [product, ite_eq_right hn, ← div_eq_mul_inv]
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith only [sq_nonneg (a - G.d j)]
  have hh := sum_le_sum he
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm, sum_add_distrib, ← mul_sum] at hh
  exact hh

theorem size_right (h : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q) :
    (G.q : ℝ) ≤ ((g.q : ℝ)+1) * G.p := by
  have he := mul_le_mul_of_nonneg_right (by have := g.hp; omega : (1 : ℤ) ≤ g.p) G.hq'.le
  have := G.hp
  rw [one_mul] at he
  exact_mod_cast (show (G.q : ℤ) ≤ ((g.q : ℤ)+1)*G.p by rw [add_mul, one_mul]; omega)

theorem left_rate {A : ℝ} (hA : 0 < A) :
    ∃ N : ℕ, ∀ G : Grid, g.q < G.q → N ≤ G.q → G.u = (g.q : ℤ) →
      (g.q : ℤ)*G.p = (g.p : ℤ)*G.q + 1 →
      A ≤ G.q * (theta g.p g.q - theta G.p G.q) := by
  have hb := zero_lt_one.trans_le g.budget_one
  have hc := g.scale_pos
  obtain ⟨N,hN⟩ := g.small_mean (show 0 < g.scale / (A*g.budget) by positivity)
  refine ⟨N, fun G hl hn hu hd => ?_⟩
  have ht : g.Near G := ⟨hl, .inl hu, .inl hd⟩
  have hm := hN G ht hn
  have he := ht.last_lower
  simp only [product, total, hu, ↓reduceIte] at hm he
  have hm' : G.mass ≤ g.scale / (A*g.budget) * G.q := hm
  have hp := G.mass_pos
  have hq : (0 : ℝ) < G.q := by exact_mod_cast G.hq
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.left_theta G hd) hq.le)
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hp]
  calc
    _ ≤ A * (g.scale / (A*g.budget) * G.q) := mul_le_mul_of_nonneg_left hm' hA.le
    _ = G.q * (g.scale * (1/g.budget)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc.le) hq.le

theorem large_mass {A : ℝ} (hA : 0 < A) :
    ∃ N : ℕ, ∀ G : Grid, g.q < G.q → N ≤ G.q → G.u = -(g.q : ℤ) →
      (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q → A * G.q ≤ G.mass := by
  let a := A * ((g.q : ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N,hN⟩ := g.small_mean (show 0 < A / a^2 by positivity)
  refine ⟨N, fun G hl hn hu hd => ?_⟩
  have ht : g.Near G := ⟨hl, .inr hu, .inr hd⟩
  have hh : a^2 * g.total G ≤ A * G.q := by
    apply (mul_le_mul_of_nonneg_left (hN G ht hn) (sq_nonneg _)).trans
    exact le_of_eq (by field_simp)
  have he : A * G.q ≤ a * G.p := by
    rw [show a = A * (g.q + 1 : ℝ) from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g.size_right G hd) hA.le
  linarith only [hh, he, g.reciprocal_sum G hu a]

theorem right_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ G : Grid, g.q < G.q → N ≤ G.q → G.u = -(g.q : ℤ) →
      (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q →
      G.q * (theta G.p G.q - theta g.p g.q) ≤ ε := by
  obtain ⟨N,hN⟩ := g.large_mass (div_pos g.coefficient_pos hε)
  refine ⟨N, fun G hl hn hu hd => ?_⟩
  have hh := hN G hl hn hu hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hh
  apply (mul_le_mul_of_nonneg_left (g.right_theta G hd) (by positivity : 0 ≤ (G.q : ℝ))).trans
  rw [← mul_div_assoc, div_le_iff₀ G.mass_pos, mul_comm _ g.coefficient, mul_comm ε]
  exact hh

end Grid

end TruthMines.Results.CircularTheta
