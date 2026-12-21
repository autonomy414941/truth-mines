module

public import TruthMines.EvenSums.Scale

/-!
# A rate bound for all even numbers of distinct summands
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

open Filter

variable {s : ℕ} {t R p r : ℝ}

theorem eventual (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (mass s t) ≤ s * R)
    (hr : R < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design s f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  have hc := constant_pos s ht
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay s (mul_pos hsp (sub_pos.mpr hr))
    (inv_pos.mpr hc)] with n hn
  intro A _ f hf
  have he := scale hs ht hp hp' h1 h2 hf
  have hh : constant s t * ((n:ℝ)+1)^s ≤ exp (n * (s * (r-R))) := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at hn
    exact hn
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine he.trans ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_)
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

/-- Upper rate in nats, with an arbitrary nonnegative Gaussian parameter t. -/
def bound (s : ℕ) (t : ℝ) : ℝ :=
  log (base s) * log (mass s t) / ((log (base s) + log (mass s t)) * s)

/-- For every fixed even subset size 2s ≥ 4, every rate strictly above
the stated bound is eventually impossible. Each column represents one
item. Observations count the selected items in each binary test. -/
theorem even_design_rate (hs : 2 ≤ s) (ht : 0 ≤ t) (hr : bound s t < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design s f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  let X := log (base s)
  let Y := log (mass s t)
  have hx : 0 < X := log_pos (base_gt hs)
  have hy : 0 ≤ Y := log_nonneg (mass_ge s ht)
  have hz : 0 < X+Y := by positivity
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have he : (s:ℝ)*bound s t = X * Y / (X+Y) := by
    change (s:ℝ) * (X*Y / ((X+Y)*s)) = _
    field_simp
  refine eventual hs ht (div_nonneg hy hz.le) ((div_le_one hz).mpr (by linarith)) ?_ ?_ hr
  · rw [he]
    change Y/(X+Y) * X ≤ _
    exact le_of_eq (by ring)
  · rw [he]
    change (1-Y/(X+Y)) * Y ≤ _
    exact le_of_eq (by field_simp; ring)

end TruthMines.EvenSums
