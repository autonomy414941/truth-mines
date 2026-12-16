module

public import TruthMines.IntegerAdder.Endpoints

/-!
# Expanding the exponential tilt into rectangles

Each coordinate is unmarked or marked with an orientation. A mark can
only occur at opposite endpoints and then forces both input symbols.
The mark weight is 3/40, giving tilt factor 43/40 per such coordinate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.IntegerAdder

open Finset Function Real
open scoped Classical

abbrev Mark := Option Bool

def bump : ℝ := 3/40
def t := log (1 + bump)
def s := bump / (1 + bump)

theorem bump_pos : 0 < bump := by norm_num [bump]

variable {m : ℕ} {I A B : Type}

def marked : Mark → ℝ
  | none => 0
  | some _ => 1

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

def count (w : I → Mark) : ℝ := ∑ i, marked (w i)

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

private theorem moment {J : Type} [Fintype J] (f : I → J → ℝ) (g : J → ℝ) (h : I → ℝ)
    (e : ∀ i, ∑ j, f i j * g j = (∑ j, f i j) * h i) (i : I) :
    ∑ w : I → J, (∏ k, f k (w k)) * g (w i) = (∑ w : I → J, ∏ k, f k (w k)) * h i := by
  let f' (k : I) (j : J) := f k j * (if k = i then g j else 1)
  have he (w : I → J) : (∏ k, f k (w k)) * g (w i) = ∏ k, f' k (w k) := by
    simp only [f',prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  have hs (k : I) : ∑ j, f' k j = (∑ j, f k j) * (if k = i then h k else 1) := by
    by_cases hk : k = i
    · simpa [f',hk] using e i
    · simp [f',hk]
  rw [sum_congr rfl (fun w _ ↦ he w),← Fintype.prod_sum f',← Fintype.prod_sum f]
  simp only [hs,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

theorem raw_count (z : A × B) :
    ∑ w, raw X Y w z * count w = tilt X Y z * (s * edges X (reflect Y) z) := by
  rw [← raw_total]
  unfold count edges
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact moment (fun j ↦ factor (X z.1 j) (Y z.2 j)) marked
    (fun j ↦ s * edge (output X (reflect Y) z j)) (fun _ ↦ factor_first ..) i

end TruthMines.IntegerAdder
