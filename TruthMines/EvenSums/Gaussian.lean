module

public import TruthMines.EvenSums.Variance
public import TruthMines.Core.InformationTheory.SubsetSumPacking

/-!
# Packing the suffix differences with a product of discrete Gaussian weights
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b s : ℕ} {t : ℝ}

def weight (t : ℝ) (i : Grid s) : ℝ :=
  exp (t * ((s:ℝ)/2 - (i.val - (s:ℝ))^2))

def mass (s : ℕ) (t : ℝ) := ∑ i : Grid s, weight t i

theorem mass_pos (s : ℕ) (t : ℝ) : 0 < mass s t :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

def line (t : ℝ) (z : Fin b → Grid s) := 1 + t * ((b:ℝ)*s/2 - cost z)

def loss (s b : ℕ) (t : ℝ) : ℝ := 1 + t * ((b:ℝ)*s/2)

theorem line_le (t : ℝ) (z : Fin b → Grid s) :
    line t z ≤ ∏ i, weight t (z i) := by
  unfold weight line cost
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_div_assoc, add_comm]
  exact add_one_le_exp _

theorem pack (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word a} {g : A → Word b}
    (hc : Blocks s f g) :
    energy s f ≤ labels s * mass s t ^ b + loss s b t * (bad s f).card := by
  let r (u : Tuple s A) := line t (delta g u)
  have he : energy s f ≤ ∑ u ∈ hits s f, r u := by
    have hh := mul_le_mul_of_nonneg_left (cost_bound hs f g) ht
    simp only [r, line, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold energy at *
    linarith
  have hh : ∑ u ∈ simple s f, r u ≤ labels s * mass s t ^ b := by
    refine (sum_le_sum (fun u _ ↦ line_le t (delta g u))).trans ?_
    have hw := multiplicity (by omega) hc (fun z ↦ ∏ i, weight t (z i))
      (fun z ↦ prod_nonneg (fun _ _ ↦ (exp_pos _).le))
    rw [← Fintype.prod_sum (fun _ : Fin b ↦ @weight s t), prod_const, card_univ,
      Fintype.card_fin] at hw
    exact hw
  have hb : ∑ u ∈ bad s f, r u ≤ loss s b t * (bad s f).card := by
    have hl (u : Tuple s A) : r u ≤ loss s b t := by
      unfold r line loss
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ (sum_nonneg fun _ _ ↦ sq_nonneg _)) ht) _
    exact (sum_le_sum (fun u _ ↦ hl u)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
  refine he.trans ?_
  have hi := add_le_add hh hb
  rw [simple, bad, sum_filter_add_sum_filter_not] at hi
  exact hi

theorem energy_bound (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word a} {g : A → Word b}
    (hc : Blocks s f g) :
    energy s f ≤ 2 * labels s * mass s t ^ b +
      (2 * loss s b t * ((2*s:ℕ):ℝ)^2 * Fintype.card A)^s := by
  have hh := absorb_bad (by omega : 1 ≤ s) f
    (by unfold loss; positivity : 0 ≤ 2 * loss s b t)
  linarith [pack hs ht hc]

end TruthMines.EvenSums
