module

public import TruthMines.Results.ManyAdder.Moments

/-!
# Fractional powers of the factorial are moment sequences
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

open Filter Topology

namespace Moment

variable {ι : Type} [Fintype ι] {n : ι → ℕ}

private theorem product {α : Type} (S : Finset α) (w : α → ι → ℝ)
    (hw : ∀ j, Moment n (w j)) :
    Moment n (fun i ↦ ∏ j ∈ S, w j i) := by
  induction S using Finset.induction_on with
  | empty => simpa using point n (show (0:ℝ) < 1 by norm_num)
  | @insert j S hj ih =>
    simp only [prod_insert hj]
    exact (hw j).mul ih

private def approx (m k : ℕ) : ℝ :=
  (m:ℝ)^k * ∏ j ∈ range m, ((j:ℝ) + 1) / (j + 1 + k)

private theorem approx_moment (n : ι → ℕ) {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 0 < m) :
    Moment n (fun i ↦ approx m (n i) ^ b) := by
  have hp (j : ℕ) : Moment n
      (fun i ↦ (((j:ℝ) + 1) / (j + 1 + n i)) ^ b) := by
    have h := (laplace n hb (r := (j:ℝ)+1) (by positivity)).const_mul
      (r := ((j:ℝ)+1)^b) (by positivity)
    convert h using 1
    funext i
    rw [← mul_rpow (by positivity) (by positivity), mul_one_div]
  have h := (point n (x := (m:ℝ)^b) (by positivity)).mul (product (range m) _ hp)
  convert h using 1
  funext i
  rw [approx, mul_rpow (by positivity) (prod_nonneg fun _ _ ↦ by positivity),
    ← rpow_natCast_mul (by positivity), mul_comm ((n i):ℝ),
    rpow_mul_natCast (by positivity), finsetProd_rpow _ _ (by intros; positivity)]

private theorem approx_eq (m k : ℕ) :
    approx m k = k.factorial * ∏ j ∈ range k, (m:ℝ) / (m + 1 + j) := by
  have hp (u v : ℕ) : ∏ j ∈ range v, ((u:ℝ) + 1 + j) = ((u+1).ascFactorial v : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  have ha : ∏ j ∈ range m, ((j:ℝ) + 1 + k) = ((k+1).ascFactorial m : ℝ) := by
    rw [← hp]
    exact prod_congr rfl fun _ _ ↦ by ring
  have hc : ∏ j ∈ range m, ((j:ℝ) + 1) = m.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  have he : (m.factorial:ℝ) * (m+1).ascFactorial k =
      (k.factorial:ℝ) * (k+1).ascFactorial m := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial m k).trans
      ((Nat.add_comm m k) ▸ (Nat.factorial_mul_ascFactorial k m).symm)
  rw [approx, prod_div_distrib, prod_div_distrib, ha, hp, hc, prod_const, card_range]
  have h1 : (0:ℝ) < (m+1).ascFactorial k := by exact_mod_cast Nat.ascFactorial_pos m k
  have h2 : (0:ℝ) < (k+1).ascFactorial m := by exact_mod_cast Nat.ascFactorial_pos k m
  field_simp
  linear_combination (m:ℝ)^k * he

private theorem approx_tendsto (k : ℕ) :
    Tendsto (fun m ↦ approx m k) atTop (𝓝 (k.factorial : ℝ)) := by
  have h (j : ℕ) : Tendsto (fun m : ℕ ↦ (m:ℝ) / (m + 1 + j)) atTop (𝓝 1) := by
    have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1 + j)
    have ht := (tendsto_const_nhds (x := (1:ℝ))).div
      (hc.const_add 1) (by norm_num)
    simp only [add_zero, div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Pi.div_apply]
    field_simp
    ring
  simp only [approx_eq]
  simpa using (tendsto_finsetProd (range k) (fun j _ ↦ h j)).const_mul (k.factorial : ℝ)

/-- No representing measure has to be chosen. Laplace transforms of shifted
powers, finite products and a pointwise limit suffice. -/
theorem factorial (n : ι → ℕ) {b : ℝ} (hb : 0 < b) :
    Moment n (fun i ↦ ((n i).factorial : ℝ) ^ b) :=
  lim (f := fun m i ↦ approx m (n i) ^ b)
    ((eventually_gt_atTop 0).mono fun _ hm ↦ approx_moment n hb hm)
    (fun i ↦ (approx_tendsto (n i)).rpow_const (.inr hb.le))

end Moment

end TruthMines.Results.ManyAdder
