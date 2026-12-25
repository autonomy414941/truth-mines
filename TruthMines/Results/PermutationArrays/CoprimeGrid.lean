module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elementary supply of coprime pairs

The constant here is chosen to keep the slope count effective and elementary.
The bad pairs in the positive D by D square are covered by the subgrids
of multiples of integers from 2 to D.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.PermutationArrays

def grid (D : ℕ) := Icc 1 D ×ˢ Icc 1 D

private lemma grid_card (D : ℕ) : #(grid D) = D ^ 2 := by
  simp [grid, Nat.card_Icc, sq]

/-- Ordered coprime pairs with both entries in `[1,D]`. -/
def coprimeGrid (D : ℕ) := (grid D).filter fun z => z.1.Coprime z.2

theorem mem_coprimeGrid {D : ℕ} {z : ℕ × ℕ} :
    z ∈ coprimeGrid D ↔ (1 ≤ z.1 ∧ z.1 ≤ D) ∧ (1 ≤ z.2 ∧ z.2 ≤ D) ∧ z.1.Coprime z.2 := by
  simp [coprimeGrid, grid, and_assoc]

private lemma cover_bad (D : ℕ) :
    #{z ∈ grid D | ¬ z.1.Coprime z.2} ≤ ∑ j ∈ range (D - 1), (D / (j + 2)) ^ 2 := by
  let multiples (j : ℕ) := (grid (D / (j + 2))).image fun z => ((j+2)*z.1, (j+2)*z.2)
  have sub : {z ∈ grid D | ¬ z.1.Coprime z.2} ⊆ (range (D - 1)).biUnion multiples := by
    rintro ⟨x, y⟩ h
    simp only [mem_filter, grid, mem_product, mem_Icc, Nat.Coprime] at h
    obtain ⟨⟨⟨hx, hxD⟩, ⟨hy, hyD⟩⟩, ne⟩ := h
    let d := x.gcd y
    have pos : 0 < d := Nat.gcd_pos_of_pos_left _ hx
    have le : d ≤ x := Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)
    have hd : 2 ≤ d := by change d ≠ 1 at ne; omega
    refine mem_biUnion.mpr ⟨d - 2, mem_range.mpr (by omega), ?_⟩
    unfold multiples
    rw [Nat.sub_add_cancel hd]
    have div {a : ℕ} (ha : 1 ≤ a) (hD : a ≤ D) (dvd : d ∣ a) : a / d ∈ Icc 1 (D / d) :=
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha dvd) pos, Nat.div_le_div_right hD⟩
    refine mem_image.mpr ⟨(x / d, y / d), mem_product.mpr
      ⟨div hx hxD (Nat.gcd_dvd_left x y), div hy hyD (Nat.gcd_dvd_right x y)⟩, ?_⟩
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y))
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  exact card_image_le.trans (grid_card _).le

/-- After the term at 2, use `1/d² ≤ 1/(d-1) - 1/d`. Keep the tail
term in the induction invariant and clear denominators throughout. -/
private lemma tail_estimate (D n : ℕ) (hn : 1 ≤ n) :
    4 * (n + 1) * (∑ j ∈ range n, (D / (j + 2)) ^ 2) + 4 * D ^ 2 ≤
      3 * (n + 1) * D ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [sum_range_one, zero_add]
    nlinarith [Nat.pow_le_pow_left (Nat.mul_div_le D 2) 2]
  | succ n _ ih =>
    rw [sum_range_succ]
    have term : (n + 1) * (n + 2) * (D / (n + 2)) ^ 2 ≤ D ^ 2 := by
      refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_div_le D (n + 2)) 2)
      rw [mul_pow, sq (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n + 1 by omega)
    nlinarith only [Nat.mul_le_mul_left (n+2) ih, term]

theorem coprimeGrid_lower (D : ℕ) : D ^ 2 ≤ 4 * #(coprimeGrid D) := by
  have bad := cover_bad D
  have count := card_filter_add_card_filter_not (s := grid D) (fun z => z.1.Coprime z.2)
  rw [grid_card] at count
  unfold coprimeGrid
  by_cases small : D ≤ 1
  · rw [show D - 1 = 0 by omega, range_zero, sum_empty] at bad
    omega
  have tail := tail_estimate D (D - 1) (by omega)
  have h : 4 * (∑ j ∈ range (D - 1), (D / (j + 2)) ^ 2) ≤ 3 * D ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D - 1 + 1 by omega)
    nlinarith only [tail, Nat.zero_le (D ^ 2)]
  omega

end TruthMines.Results.PermutationArrays
