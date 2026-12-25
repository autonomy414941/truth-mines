module

public import TruthMines.Results.Green25.Volume
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating very short lattice differences

A Gaussian weight bounds the number of grid points in any ball of
radius √d about a grid point by less than 16^d, independently of the
digit alphabet. A greedy coloring then separates such pairs. This
keeps the number of remaining dyadic scales independent of d.
-/

@[expose] public section

open Finset Real

namespace TruthMines.Results.Green25
noncomputable section

abbrev Box (L d : ℕ) := Fin d → Fin (2^L)

variable {L d : ℕ}

def point (x : Box L d) : Space d := WithLp.toLp 2 fun i => ((x i).val : ℝ)

private theorem digit_sum {B : ℕ} (x : Fin B) :
    ∑ y : Fin B, exp (-(dist (x.val:ℝ) (y.val:ℝ))^2) ≤ 4 := by
  let m := fun y : Fin B => (x.val - y.val) + (y.val - x.val)
  let e (y : Fin B) := (decide (x.val ≤ y.val), m y)
  have he : Set.InjOn e ↑(univ : Finset (Fin B)) := by
    intro a _ b _ hab
    simp only [e, m, Prod.mk.injEq, decide_eq_decide] at hab
    omega
  have ht : univ.image e ⊆ (univ : Finset Bool) ×ˢ range B := by
    intro u hu
    obtain ⟨y, _, rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (show m y < B by unfold m; omega)⟩
  let g (u : Bool × ℕ) := (1/2:ℝ)^u.2
  apply (sum_le_sum_of_injOn (g := g) e he ht ?_ (fun _ _ _ => by unfold g; positivity)).trans
  · have hh := geom_sum_mul (1/2:ℝ) B
    simp only [sum_product, g, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) B]
  intro y _
  have hm : dist (x.val:ℝ) (y.val:ℝ) = (m y : ℝ) := by
    rw [Real.dist_eq]
    unfold m
    cases le_total x.val y.val with
    | inl h => rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
    | inr h => rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  change _ ≤ (1/2:ℝ)^(m y)
  have hsq : (m y:ℝ) ≤ (m y:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (m y)
  have h1 : exp (-1) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  rw [hm]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h1 (m y))
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

private theorem few_nearby (hd : 0 < d) (x : Box L d) (S : Finset (Box L d)) :
    (S.filter fun y => dist (point x) (point y) < √d).card < 2^(4*d) := by
  let g (i : Fin d) (a : Fin (2^L)) := exp (-(dist ((x i).val:ℝ) (a.val:ℝ))^2)
  have htot : ∑ y : Box L d, exp (-(dist (point x) (point y))^2) ≤ 4^d := by
    have he (y : Box L d) : exp (-(dist (point x) (point y))^2) = ∏ i, g i (y i) := by
      rw [EuclideanSpace.dist_sq_eq, ← sum_neg_distrib, exp_sum]
      rfl
    simp_rw [he]
    rw [← Fintype.prod_sum g]
    apply le_trans (Finset.prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le))
      (fun i _ => digit_sum (x i)))
    simp
  let T := S.filter fun y => dist (point x) (point y) < √d
  have hu : ∑ _y ∈ T, exp (-(d:ℝ)) ≤ 4^d := by
    refine le_trans (sum_le_sum ?_) (le_trans (sum_le_univ_sum_of_nonneg
      (fun y => (exp_pos (-(dist (point x) (point y))^2)).le)) htot)
    intro y hy
    exact exp_le_exp.mpr (neg_le_neg ((Real.lt_sqrt dist_nonneg).mp (mem_filter.mp hy).2).le)
  rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hu
  have he : exp (d:ℝ) = (exp 1)^d := by rw [← exp_nat_mul, mul_one]
  rw [he, ← mul_pow] at hu
  have hv := hu.trans_lt (pow_lt_pow_left₀ (show 4 * exp 1 < 2^4 by linarith [exp_one_lt_three])
    (by positivity) hd.ne')
  rw [← pow_mul] at hv
  exact_mod_cast hv

theorem separate_short (L d : ℕ) (hd : 0 < d) :
    ∃ b : Box L d → Fin (2^(4*d)), ∀ x y, b x = b y → x ≠ y →
      √d ≤ dist (point x) (point y) := by
  classical
  suffices ∀ S : Finset (Box L d), ∃ b : Box L d → Fin (2^(4*d)),
      ∀ x ∈ S, ∀ y ∈ S, b x = b y → x ≠ y → √d ≤ dist (point x) (point y) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, by positivity⟩, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨b, hb⟩ := ih
    let B := S.filter fun y => dist (point a) (point y) < √d
    have hu : (B.image b).card < (univ : Finset (Fin (2^(4*d)))).card := by
      rw [card_univ, Fintype.card_fin]
      exact card_image_le.trans_lt (few_nearby hd a S)
    obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card hu
    have sep (y) (hy : y ∈ S) (he : u = b y) : √d ≤ dist (point a) (point y) :=
      le_of_not_gt fun h => hu (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, h⟩, he.symm⟩)
    refine ⟨Function.update b a u, ?_⟩
    intro x hx y hy he hn
    rcases mem_insert.mp hx with rfl | hx₀ <;> rcases mem_insert.mp hy with rfl | hy₀
    · contradiction
    · rw [Function.update_self, Function.update_of_ne hn.symm] at he
      exact sep y hy₀ he
    · rw [Function.update_of_ne hn, Function.update_self] at he
      rw [dist_comm]
      exact sep x hx₀ he.symm
    · rw [Function.update_of_ne (show x ≠ a by rintro rfl; contradiction),
        Function.update_of_ne (show y ≠ a by rintro rfl; contradiction)] at he
      exact hb x hx₀ y hy₀ he hn

end
end TruthMines.Results.Green25
