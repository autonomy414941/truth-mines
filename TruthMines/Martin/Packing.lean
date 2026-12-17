module

public import TruthMines.Martin.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Packing four disjoint families of frequencies -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


def weight (a d : Twin n) := (sign (inner d a) - 1)^2
def nz (n : ℕ) := Finset.univ.erase (0 : Twin n)

theorem weight_le (d a : Twin n) : weight a d ≤ 4 := by
  rcases bit_cases (inner d a) with h | h <;> simp [weight, h]; norm_num

theorem weighted_sum_le (M : Twin n → ℝ) (hp : ∀ d, 0 ≤ M d) (a : Twin n) :
    ∑ d, weight a d * M d ≤ 4 * ∑ d ∈ nz n, M d := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Twin n)), Finset.mul_sum]
  have h : weight a 0 = 0 := by simp [weight,inner]
  rw [h,zero_mul,zero_add]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (weight_le d a) (hp d)

theorem sum_eight_le (f : Bool → Fin 4 → Twin n → ℝ) {B : ℝ}
    (h : ∀ i j, ∑ d, f i j d ≤ B) :
    ∑ d, ∑ i, ∑ j, f i j d ≤ 8*B := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : Fin 4, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

theorem le_eight {f : Bool → Fin 4 → ℝ} (hf : ∀ i j, 0 ≤ f i j) (i : Bool) (j : Fin 4) :
    f i j ≤ ∑ a, ∑ b, f a b :=
  le_trans (Finset.single_le_sum (f:=f i) (fun k _ => hf i k) (Finset.mem_univ j))
    (Finset.single_le_sum (f:=fun a => ∑ b, f a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hf a b) (Finset.mem_univ i))

theorem early_mass (M : Twin n → ℝ) (hp : ∀ d, 0 ≤ M d) {B : ℝ}
    (h : ∀ i (j : Fin 4), ∑ d, weight (unitTwin n i j.val) d * M d ≤ B) :
    ∑ d ∈ nz n, M d ≤ (∑ d ∈ regular n, M d) + 8*B := by
  let f (i : Bool) (j : Fin 4) (d : Twin n) := weight (unitTwin n i j) d * M d
  have hf (i j d) : 0 ≤ f i j d := mul_nonneg (sq_nonneg _) (hp d)
  apply le_trans _ (add_le_add_right (sum_eight_le f h) _)
  rw [regular, Finset.sum_filter, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ d, if d ≠ 0 then M d else 0 := by rw [← Finset.sum_filter, Finset.filter_ne']; exact le_rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      have hd : 0 ≤ ∑ i, ∑ j, f i j d :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf i j d
      by_cases hn : d = 0
      · simp [hn] at hd ⊢
        exact hd
      simp only [hn, ne_eq, not_false_eq_true, true_and, ite_true]
      split
      · exact le_add_of_nonneg_right hd
      next h4 =>
        let j : Fin 4 := ⟨_,lt_of_not_ge h4⟩
        rw [zero_add]
        apply le_trans _ (le_eight (f:=fun i j => f i j d) (fun i j => hf i j d) (pivot d) j)
        have hw : weight (unitTwin n (pivot d) j.val) d = 4 := by
          unfold weight
          rw [inner_unit d _ ⟨_,pivot_lt d hn⟩,at_order (d (pivot d)),sign_one]
          norm_num
        unfold f
        rw [hw]
        linarith [hp d]

theorem packed_mass (M : Twin n → ℝ) (hp : ∀ d, 0 ≤ M d) :
    ∑ d ∈ regular n, ∑ j : Fin 4, M (move (d,j)) ≤ ∑ d ∈ nz n, M d := by
  rw [← Finset.sum_product (f:=fun p => M (move p)), ← Finset.sum_image move_inj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hp d)
  intro x hx
  obtain ⟨⟨d,j⟩,hm,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_erase.mpr ⟨move_ne (Finset.mem_product.mp hm).1 j,Finset.mem_univ _⟩

theorem total_mass (M : Twin n → ℝ) (hp : ∀ d, 0 ≤ M d) {B : ℝ}
    (h : ∀ i (j : Fin 4), ∑ d, weight (unitTwin n i j.val) d * M d ≤ B)
    (E : Bool → Fin 4 → Twin n → ℝ) (he : ∀ i j d, 0 ≤ E i j d)
    (hs : ∀ i j, ∑ d, E i j d ≤ B)
    (hm : ∀ i (j : Fin 4) d, M d ≤ 2*M (dual i (j.val+1) d) + 2*E i j d) :
    ∑ d ∈ nz n, M d ≤ 24*B := by
  have hE : ∑ d ∈ regular n, ∑ j, E (pivot d) j d ≤ 8*B := by
    refine le_trans ?_ (sum_eight_le E hs)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (regular n))
      (fun d _ _ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => he i j d))))
    apply Finset.sum_le_sum
    intro d _
    exact Finset.single_le_sum (f:=fun i => ∑ j, E i j d)
      (fun i _ => Finset.sum_nonneg fun j _ => he i j d) (Finset.mem_univ _)
  have hu : 4 * ∑ d ∈ regular n, M d ≤
      2 * (∑ d ∈ regular n, ∑ j, M (move (d,j))) +
      2 * ∑ d ∈ regular n, ∑ j, E (pivot d) j d := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    have ht := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hm (pivot d) j d
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      move] using ht
  linarith [early_mass M hp h, packed_mass M hp]

end TruthMines.Martin
