module

public import TruthMines.Results.FractionalDP.Locality

/-!
# A quadratic loss for simultaneous lower bounds
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

variable {t d : ℕ} {S : Scheme V t d} {A : Rates t d}
    {w : V → ℝ} {P I : Finset V} {x y : V}

namespace State

variable {U : State V}

def total (U : State V) (A : Rates t d) (S : Scheme V t d) (F : Finset V) :=
  ∑ y ∈ F, U.value A S y

theorem Valid.total_avg (h : U.Valid A S) (first : S.First U.past x) (F : Finset V) :
    U.total A S F ≤
      A.prob (U.w x) * (U.next A S x true).total A S F +
      (1-A.prob (U.w x)) * (U.next A S x false).total A S F := by
  unfold total
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun y _ => h.value_avg first y

theorem Valid.change [Fintype V] (h : U.Valid A S) (F : Finset V) (b : Bool) :
    |(U.next A S x b).total A S F - U.total A S F| ≤ (#(S.zone x) : ℝ) := by
  let diff (y : V) := (U.next A S x b).value A S y - U.value A S y
  have he : ∑ y ∈ F ∩ S.zone x, diff y = ∑ y ∈ F, diff y := by
    refine sum_subset inter_subset_left ?_
    intro y hy out
    have far : y ∉ S.zone x := fun e => out (mem_inter.mpr ⟨hy,e⟩)
    exact sub_eq_zero.mpr (U.fixed b far)
  unfold total
  rw [← sum_sub_distrib, ← he]
  calc
    _ ≤ ∑ y ∈ F ∩ S.zone x, |diff y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ F ∩ S.zone x, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      obtain ⟨l, r⟩ := bounds h.good S y
      obtain ⟨l', r'⟩ := bounds (U := U.next A S x b) (A := A) (h.good.play b) S y
      unfold diff
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (show F ∩ S.zone x ⊆ S.zone x from inter_subset_right)

/-- The square of the positive shortfall from the initial guarantee. -/
def loss (goal u : ℝ) := (max 0 (goal-u))^2

private theorem tangent (goal u v D : ℝ) (hd : |v-u| ≤ D) :
    loss goal v ≤ loss goal u - 2*max 0 (goal-u)*(v-u) + D^2 := by
  have hs : (v-u)^2 ≤ D^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  unfold loss
  rcases le_total 0 (goal-u) with h | h <;> rcases le_total 0 (goal-v) with g | g
  · rw [max_eq_right h, max_eq_right g]
    linarith
  · rw [max_eq_right h, max_eq_left g]
    linarith [sq_nonneg (goal-v)]
  · rw [max_eq_left h, max_eq_right g]
    nlinarith
  · rw [max_eq_left h, max_eq_left g]
    nlinarith

theorem Valid.loss_avg [Fintype V] {D : ℝ} (h : U.Valid A S)
    (first : S.First U.past x) (F : Finset V) (goal : ℝ) (limit : (#(S.zone x) : ℝ) ≤ D) :
    A.prob (U.w x) * loss goal ((U.next A S x true).total A S F) +
    (1-A.prob (U.w x)) * loss goal ((U.next A S x false).total A S F) ≤
    loss goal (U.total A S F) + D^2 := by
  have drift := mul_le_mul_of_nonneg_left (h.total_avg first F)
    (le_max_left 0 (goal-U.total A S F))
  have a (b) := tangent goal (U.total A S F) ((U.next A S x b).total A S F)
    D ((h.change F b).trans limit)
  apply (add_le_add (mul_le_mul_of_nonneg_left (a true) (A.prob_nn (h.good.nn x)))
    (mul_le_mul_of_nonneg_left (a false) (A.rest_pos (A.prob_cap _)).le)).trans
  linarith

end State

end TruthMines.Results.FractionalDP
