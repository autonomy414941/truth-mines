module

public import TruthMines.Results.ManyAdder.Tilt
public import TruthMines.Results.ManyAdder.Minkowski
public import Mathlib.Analysis.MeanInequalities

/-!
# Normalizing the tilted input laws and averaging the first-bit means
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

variable {h n : ℕ} {a : ℝ}

/-- The inductive bound in ℓᵃ, temporarily allowing nonnormalized inputs. -/
theorem normalize {B : ℝ} (ha : 0 < a)
    (ih : ∀ q : Weights h n, Valid q → lp a (mass q) ≤ B)
    (p : Weights h n) (hp : ∀ i w, 0 ≤ p i w) (hs : ∀ i, 0 < ∑ w, p i w) :
    lp a (mass p) ≤ (∏ i, ∑ w, p i w) * B := by
  let r (i) := ∑ w, p i w
  let q (i w) := p i w / r i
  have hq : Valid q := by
    refine ⟨fun i w ↦ div_nonneg (hp i w) (hs i).le, fun i ↦ ?_⟩
    unfold q
    rw [← sum_div]
    exact div_self (hs i).ne'
  have he : mass p = fun s ↦ (∏ i, r i) * mass q s := by
    have hh : p = fun i w ↦ r i * q i w := by
      exact funext fun i ↦ funext fun w ↦ (mul_div_cancel₀ _ (hs i).ne').symm
    funext s
    exact (congrArg (fun u ↦ mass u s) hh).trans (mass_scale q r s)
  have hr : 0 ≤ ∏ i, r i := prod_nonneg fun i _ ↦ (hs i).le
  rw [he, lp_scale ha (mass_nonneg hq) hr]
  exact mul_le_mul_of_nonneg_left (ih q hq) hr

variable {p : Weights h (n+1)}

def average (p : Weights h (n+1)) : ℝ := (∑ i, chance p i) / h

theorem average_mem (hh : 0 < h) (hp : Valid p) :
    0 ≤ average p ∧ average p ≤ 1 := by
  have hc : (0:ℝ) < h := by exact_mod_cast hh
  refine ⟨div_nonneg (sum_nonneg fun i _ ↦ chance_nonneg hp i) hc.le, ?_⟩
  apply (div_le_one hc).mpr
  simpa using sum_le_sum (s := univ) (fun i _ ↦ chance_le hp i)

theorem tilt_product (hh : 0 < h) (hp : Valid p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∏ i, ∑ w, tilt p x y i w) ≤ (average p * x + (1 - average p) * y) ^ h := by
  have hc : (0:ℝ) < h := by exact_mod_cast hh
  let z (i) := ∑ w, tilt p x y i w
  have he : (∑ i, z i) / h = average p * x + (1 - average p) * y := by
    simp only [z, tilt_total hp, sum_add_distrib, ← sum_mul, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, average]
    field_simp
  have hn (i) : 0 ≤ z i := (tilt_pos hp hx hy i).le
  have hsum : ∑ _i : Fin h, (1:ℝ) = h := by simp
  have hg := geom_mean_le_arith_mean univ (fun _ ↦ 1) z (fun _ _ ↦ zero_le_one)
    (hsum.symm ▸ hc) (fun i _ ↦ hn i)
  simp only [hsum, rpow_one, one_mul, he] at hg
  have ht := rpow_le_rpow (rpow_nonneg (prod_nonneg fun i _ ↦ hn i) _)
    hg hc.le
  rwa [rpow_inv_rpow (prod_nonneg fun i _ ↦ hn i) hc.ne', rpow_natCast] at ht

end TruthMines.Results.ManyAdder
