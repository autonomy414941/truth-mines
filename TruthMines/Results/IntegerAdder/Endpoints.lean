module

public import TruthMines.Results.IntegerAdder.Alphabet

/-!
# Endpoint pairs under independent weights

The product of the two extreme masses equals the product of the
two oriented opposite-endpoint masses. Hence the square of the
center mass is at least four times the product of the extremes.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

variable {m : ℕ} {A B : Type}

def pick (b : Bool) (x : Letter m) : ℝ :=
  if x.val = (if b then 0 else m+1) then 1 else 0

def oriented (b : Bool) (x y : Letter m) : ℝ := pick b x * pick (!b) y

theorem pick_nonneg (b : Bool) (x : Letter m) : 0 ≤ pick b x := by
  unfold pick
  split_ifs <;> norm_num

theorem oriented_nonneg (b : Bool) (x y : Letter m) : 0 ≤ oriented b x y :=
  mul_nonneg (pick_nonneg ..) (pick_nonneg ..)

theorem low_eq (x y : Letter m) :
    point (lo m) (addLetter x y) = pick true x * pick true y := by
  simp only [point,lo,Fin.ext_iff,addLetter,pick,ite_true]
  split_ifs <;> first | omega | norm_num

theorem high_eq (x y : Letter m) :
    point (hi m) (addLetter x y) = pick false x * pick false y := by
  simp only [point,hi,Fin.ext_iff,addLetter,pick,Bool.false_eq_true,ite_false]
  split_ifs <;> first | omega | norm_num

theorem opposite_eq (x y : Letter m) : edge (addLetter x (flipLetter y)) =
    oriented true x y + oriented false x y := by
  simp only [edge,low_eq,high_eq,oriented,pick,flipLetter,Bool.false_eq_true,ite_true,ite_false,
    Bool.not_true,Bool.not_false]
  split_ifs <;> first | omega | norm_num

theorem oriented_cases (b : Bool) (x y : Letter m) : oriented b x y = 0 ∨
    (oriented b x y = 1 ∧ addLetter x y = mid m) := by
  cases b <;> simp only [oriented,pick,Fin.ext_iff,addLetter,mid,Bool.false_eq_true,
    ite_true,ite_false,Bool.not_true,Bool.not_false] <;> split_ifs <;> norm_num <;> omega

variable [Fintype A] [Fintype B] (X : A → Letter m) (Y : B → Letter m)
  (p : A × B → ℝ)

def Independent : Prop := ∃ f : A → ℝ, ∃ g : B → ℝ, ∀ z, p z = f z.1 * g z.2

private theorem factor (f : A → ℝ) (g : B → ℝ) (hp : ∀ z, p z = f z.1 * g z.2)
    (b c : Bool) :
    ∑ z, p z * (pick b (X z.1) * pick c (Y z.2)) =
      (∑ a, f a * pick b (X a)) * (∑ a, g a * pick c (Y a)) := by
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ ↦ by rw [hp]; dsimp; ring

theorem center_square (hp : ∀ z, 0 ≤ p z) (hind : Independent p) :
    4 * (∑ z, p z * point (lo m) (addLetter (X z.1) (Y z.2))) *
      (∑ z, p z * point (hi m) (addLetter (X z.1) (Y z.2))) ≤
      (∑ z, p z * center (addLetter (X z.1) (Y z.2)))^2 := by
  let t (b : Bool) := ∑ z, p z * oriented b (X z.1) (Y z.2)
  have he : (∑ z, p z * point (lo m) (addLetter (X z.1) (Y z.2))) *
      (∑ z, p z * point (hi m) (addLetter (X z.1) (Y z.2))) =
      t true * t false := by
    obtain ⟨f,g,hfg⟩ := hind
    simp only [t,oriented,low_eq,high_eq,Bool.not_true,Bool.not_false,factor X Y p f g hfg]
    ring
  have ht (b : Bool) : 0 ≤ t b :=
    sum_nonneg fun z _ ↦ mul_nonneg (hp z) (oriented_nonneg ..)
  have hh : t true + t false ≤ ∑ z, p z * center (addLetter (X z.1) (Y z.2)) := by
    unfold t
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [← mul_add,← opposite_eq]
    exact mul_le_mul_of_nonneg_left (edge_flip_le ..) (hp z)
  rw [mul_assoc,he]
  refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg (ht _) (ht _)) hh 2)
  nlinarith [sq_nonneg (t true - t false)]

end TruthMines.Results.IntegerAdder
