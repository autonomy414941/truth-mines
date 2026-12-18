module

public import TruthMines.OddSums.Average

/-!
# The Gaussian weight on the half-integer lattice
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b s : ℕ} {t : ℝ}

def edge (t : ℝ) (i : Count s) := exp (t * (meanCost s - square i))

def budget (s : ℕ) (t : ℝ) := ∑ i : Count s, edge t i

theorem budget_ge (hs : 2 ≤ s) (ht : 0 ≤ t) : 1 ≤ budget s t := by
  let i : Count s := ⟨s,by omega⟩
  refine le_trans ?_ (single_le_sum (f := @edge s t)
    (fun j _ ↦ (exp_pos _).le) (mem_univ i))
  rw [edge,one_le_exp_iff]
  apply mul_nonneg ht
  simp only [i, meanCost, square, centered, Nat.cast_sub (by omega : 1 ≤ 2*s)]
  push_cast
  have hh : (2:ℝ) ≤ s := by exact_mod_cast hs
  linarith

def affine (t : ℝ) (z : Fin b → Count s) := 1 + t * (b * meanCost s - score z)

theorem affine_le (t : ℝ) (z : Fin b → Count s) :
    affine t z ≤ ∏ i, edge t (z i) := by
  unfold edge affine score
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_comm]
  exact add_one_le_exp _

theorem affine_loss (ht : 0 ≤ t) (z : Fin b → Count s) : affine t z ≤ loss s b t := by
  have hm : meanCost s ≤ (s:ℝ)/2 := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le (2*s) 1)
    push_cast at hh
    unfold meanCost
    linarith
  have hz : 0 ≤ score z := sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold affine loss
  gcongr
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) b)]

theorem odd_pack (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word a} {g : A → Word b}
    (hc : Shared s f g) :
    energy s f ≤ labels s * Fintype.card A * budget s t ^ b + loss s b t * (bad s f).card := by
  obtain ⟨j,hj⟩ := some_slot hs f g
  let r (u : Tuple s A) := affine t (digit j g u)
  have he : energy s f ≤ ∑ u ∈ hits s f, r u := by
    have hh := mul_le_mul_of_nonneg_left hj ht
    simp only [r, affine, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold energy at *
    linarith
  have hh : ∑ u ∈ simple s f, r u ≤ labels s * Fintype.card A * budget s t ^ b := by
    refine (sum_le_sum (fun u _ ↦ affine_le t (digit j g u))).trans ?_
    have hw := packing j hc (fun z ↦ ∏ i, edge t (z i))
      (fun z ↦ prod_nonneg (fun _ _ ↦ (exp_pos _).le))
    rw [← Fintype.prod_sum (fun _ : Fin b ↦ @edge s t), prod_const, card_univ,
      Fintype.card_fin] at hw
    exact hw
  have hb : ∑ u ∈ bad s f, r u ≤ loss s b t * (bad s f).card :=
    (sum_le_sum (fun u _ ↦ affine_loss ht (digit j g u))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm])
  have hi := add_le_add hh hb
  rw [simple, bad, sum_filter_add_sum_filter_not] at hi
  exact he.trans hi

theorem odd_energy (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word a} {g : A → Word b}
    (hc : Shared s f g) :
    energy s f ≤ 2 * labels s * Fintype.card A * budget s t ^ b +
      (coeff s b t * Fintype.card A)^s := by
  have hh := absorb_bad (by omega : 1 ≤ s) f
    (by unfold loss; positivity : 0 ≤ 2 * loss s b t)
  unfold coeff
  linarith [odd_pack hs ht hc]

end TruthMines.OddSums
