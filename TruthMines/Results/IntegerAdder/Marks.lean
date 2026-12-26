module

public import TruthMines.Results.IntegerAdder.Endpoints
public import TruthMines.Core.InformationTheory.ExponentialPacking

/-!
# Expanding the exponential tilt into rectangles

Each coordinate is unmarked or marked with an orientation. A mark can
only occur at opposite endpoints and then forces both input symbols.
The mark weight is 3/40, giving tilt factor 43/40 per such coordinate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

export Core.InformationTheory.ExponentialPacking (Mark marked moment)

def bump : ℝ := 3/40
def t := log (1 + bump)
def s := bump / (1 + bump)

theorem bump_pos : 0 < bump := by norm_num [bump]

variable {m : ℕ} {I A B : Type}

def factor (x y : Letter m) : Mark → ℝ
  | none => 1
  | some b => bump * oriented b x y

theorem factor_nonneg (x y : Letter m) (l : Mark) : 0 ≤ factor x y l := by
  cases l
  · exact zero_le_one
  · exact mul_nonneg bump_pos.le (oriented_nonneg ..)

theorem factor_sum (x y : Letter m) :
    ∑ l, factor x y l = 1 + bump * edge (addLetter x (flipLetter y)) := by
  rw [Fintype.sum_option,Fintype.sum_bool,opposite_eq,mul_add]
  rfl

theorem edge_binary (c : Output m) : edge c = 0 ∨ edge c = 1 := by
  have hn := ends_ne m
  unfold edge point
  split_ifs <;> norm_num
  grind

theorem factor_exp (x y : Letter m) :
    ∑ l, factor x y l = exp (t * edge (addLetter x (flipLetter y))) := by
  rw [factor_sum]
  rcases edge_binary (addLetter x (flipLetter y)) with h|h
  · simp [h]
  · simp [h,t,exp_log (add_pos zero_lt_one bump_pos)]

theorem factor_first (x y : Letter m) :
    ∑ l, factor x y l * marked l =
      (∑ l, factor x y l) * (s * edge (addLetter x (flipLetter y))) := by
  rw [factor_sum,Fintype.sum_option,Fintype.sum_bool]
  simp only [factor,marked,mul_zero,mul_one,zero_add,← mul_add,← opposite_eq]
  rcases edge_binary (addLetter x (flipLetter y)) with h|h <;> norm_num [h,s,bump]

variable [Fintype I] (X : A → I → Letter m) (Y : B → I → Letter m)

def raw (w : I → Mark) (z : A × B) : ℝ := ∏ i, factor (X z.1 i) (Y z.2 i) (w i)

abbrev count (w : I → Mark) : ℝ := Core.InformationTheory.ExponentialPacking.markCount w

def tilt (z : A × B) := exp (t * edges X (reflect Y) z)

theorem raw_nonneg (w : I → Mark) (z : A × B) : 0 ≤ raw X Y w z :=
  prod_nonneg fun _ _ ↦ factor_nonneg ..

theorem raw_independent (w : I → Mark) : Independent (raw X Y w) := by
  let f (x : Letter m) (l : Mark) := match l with
    | none => (1 : ℝ)
    | some b => bump * pick b x
  let g (y : Letter m) (l : Mark) := match l with
    | none => (1 : ℝ)
    | some b => pick (!b) y
  refine ⟨fun a ↦ ∏ i, f (X a i) (w i), fun b ↦ ∏ i, g (Y b i) (w i), ?_⟩
  intro z
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases w i <;> simp [factor,f,g,oriented,mul_assoc]

theorem raw_total (z : A × B) : ∑ w, raw X Y w z = tilt X Y z := by
  unfold raw tilt edges
  rw [← Fintype.prod_sum (fun i ↦ factor (X z.1 i) (Y z.2 i)),mul_sum,exp_sum]
  exact prod_congr rfl fun _ _ ↦ factor_exp ..

theorem raw_count (z : A × B) :
    ∑ w, raw X Y w z * count w = tilt X Y z * (s * edges X (reflect Y) z) := by
  rw [← raw_total]
  unfold count Core.InformationTheory.ExponentialPacking.markCount edges
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact moment (fun j ↦ factor (X z.1 j) (Y z.2 j)) marked
    (fun j ↦ s * edge (output X (reflect Y) z j)) (fun _ ↦ factor_first ..) i

end TruthMines.Results.IntegerAdder
